#!/usr/bin/env python3
"""judge.py — compare a campaign run's raw observations against `expected.json`, by capability.

Trusted code: runs in the separate `judge` job of `.github/workflows/campaign.yml` from `competemath/tengoku-sandbox`
`main` and never executes any code from the candidate `competemath/tengoku` commit under test.
"""

from __future__ import annotations

import argparse
import json
import os
import sys
import tempfile
from pathlib import Path


def checked_path(arg: Path) -> Path:
    """Resolve `arg` and ensure it lies under cwd, tempdir, or RUNNER_TEMP."""
    p = arg.resolve()
    roots = [Path.cwd(), Path.cwd().parent, Path(tempfile.gettempdir())]
    if os.environ.get("RUNNER_TEMP"):
        roots.append(Path(os.environ["RUNNER_TEMP"]))
    if not any(p == r.resolve() or p.is_relative_to(r.resolve()) for r in roots):
        raise SystemExit(f"sandbox-judge: {arg} is outside allowed workspace/temp roots")
    return p


def judge(observation: dict, expected: dict, files: set[str]) -> dict:
    failures: list[str] = []
    enforced: list[str] = []
    skipped: list[str] = []
    caps = expected.get("capabilities")
    if not isinstance(caps, dict):
        return {"ok": False, "failures": ["expected.json: missing capabilities object"], "enforced": [], "skipped": []}
    required = set(expected.get("required_capabilities") or [])
    for name in sorted(required - set(caps)):
        failures.append(f"{name}: required capability is not defined in expected.json")

    for name, cap in sorted(caps.items()):
        if not isinstance(cap, dict):
            failures.append(f"{name}: malformed capability definition")
            continue
        needed = cap.get("requires_file")
        if needed and needed not in files:
            if name in required:
                failures.append(f"{name}: required capability removed ({needed} missing from commit)")
            else:
                skipped.append(name)
            continue
        enforced.append(name)
        exp_map = cap.get("expect") or {}
        for group_key, want in sorted(exp_map.items()):
            got = observation.get(group_key)
            if isinstance(want, dict):
                got_dict = got if isinstance(got, dict) else {}
                for case_name, want_val in sorted(want.items()):
                    have_val = got_dict.get(case_name)
                    if have_val != want_val:
                        failures.append(f"{name}.{group_key}.{case_name}: observed {have_val!r}, expected {want_val!r}")
                extra_keys = sorted(set(got_dict) - set(want))
                if extra_keys:
                    failures.append(f"{name}.{group_key}: unexpected extra cases {extra_keys}")
            elif isinstance(want, list):
                got_list = got if isinstance(got, list) else []
                if sorted(got_list) != sorted(want):
                    failures.append(f"{name}.{group_key}: observed {sorted(got_list)}, expected {sorted(want)}")
            elif got != want:
                failures.append(f"{name}.{group_key}: observed {got!r}, expected {want!r}")

    return {"ok": not failures, "failures": failures, "enforced": enforced, "skipped": skipped}


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--observation", type=Path, required=True)
    ap.add_argument("--expected", type=Path, required=True)
    ap.add_argument("--files", type=Path, required=True, help="JSON list of repository paths present in the commit")
    ap.add_argument("--out", type=Path, required=True)
    a = ap.parse_args(argv)

    obs_path = checked_path(a.observation)
    exp_path = checked_path(a.expected)
    files_path = checked_path(a.files)
    out_path = checked_path(a.out)

    obs = json.loads(obs_path.read_text(encoding="utf-8")) if obs_path.is_file() else {}
    exp = json.loads(exp_path.read_text(encoding="utf-8"))
    file_set = set(json.loads(files_path.read_text(encoding="utf-8")))
    verdict = judge(obs, exp, file_set)
    out_path.write_text(json.dumps(verdict, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(verdict, indent=2, sort_keys=True))
    return 0 if verdict["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
