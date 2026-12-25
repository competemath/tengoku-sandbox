#!/usr/bin/env python3
"""exercise.py — run a candidate Tengoku commit's CI gate scripts against synthetic git repositories and exports.

Runs inside the `run` job of `.github/workflows/campaign.yml` with `permissions: { contents: read }` only (no secrets,
no write access, no OIDC attestation token). Writes raw scenario verdicts (`pass` / `fail`) to `<out>/observation.json`;
the trusted `judge` job compares those observations against `expected.json` and signs the result with Sigstore.
"""

from __future__ import annotations

import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

GOOD_RECORD = {
    "name": "Lib.good",
    "statement": "theorem Lib.good : (1 : Nat) + 1 = 2",
    "proof": ":= rfl",
    "status": "staging",
    "library": "lib",
    "source_url": "https://github.com/leanprover-community/mathlib4/blob/x/y.lean#L1",
    "toolchain": "leanprover/lean4:v4.34.0-rc2",
}


def checked_path(arg: Path) -> Path:
    """Resolve `arg` and ensure it lies under cwd, tempdir, or RUNNER_TEMP."""
    p = arg.resolve()
    roots = [Path.cwd(), Path.cwd().parent, Path(tempfile.gettempdir())]
    if os.environ.get("RUNNER_TEMP"):
        roots.append(Path(os.environ["RUNNER_TEMP"]))
    if not any(p == r.resolve() or p.is_relative_to(r.resolve()) for r in roots):
        raise SystemExit(f"sandbox-campaign: {arg} is outside allowed workspace/temp roots")
    return p


class ScenarioRepo:
    """Minimal synthetic Tengoku git repository seeded with `tengoku_root/schemas`."""

    def __init__(self, tengoku_root: Path) -> None:
        self.tengoku_root = tengoku_root
        self.ci_dir = tengoku_root / "scripts" / "ci"
        self.dir = Path(tempfile.mkdtemp(prefix="tg-camp-repo-"))
        shutil.copytree(tengoku_root / "schemas", self.dir / "schemas")
        self.git("init", "-q", "-b", "main")
        self.git("config", "user.email", "campaign@tengoku.local")
        self.git("config", "user.name", "Tengoku Campaign")
        self.write("data/staging/lib.jsonl", json.dumps(GOOD_RECORD) + "\n")
        self.write(
            "data/trusted/lib.jsonl",
            json.dumps(
                {
                    **GOOD_RECORD,
                    "name": "Lib.old",
                    "statement": "theorem Lib.old : (1 : Nat) + 1 = 2",
                    "status": "trusted",
                    "promoted_at": "2026-01-01T00:00:00Z",
                }
            )
            + "\n",
        )
        self.write("Tengoku/Lib/Basic.lean", "/-\nAuthors: Someone\n-/\ntheorem Lib.old : (1 : Nat) + 1 = 2 := rfl\n")
        self.write("Tengoku/Seed/Logic/Basic.lean", "/-\nAuthors: Mathlib\n-/\ntheorem seeded : True := trivial\n")
        self.write("scripts/x.py", "print(1)\n")
        self.write("README.md", "# tengoku\n")
        self.commit("base")
        self.git("checkout", "-q", "-b", "pr")

    def close(self) -> None:
        shutil.rmtree(self.dir, ignore_errors=True)

    def git(self, *args: str) -> str:
        return subprocess.run(["git", *args], cwd=self.dir, capture_output=True, text=True, check=True).stdout

    def write(self, rel: str, content: str) -> None:
        target = self.dir / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(content, encoding="utf-8")

    def append(self, rel: str, content: str) -> None:
        target = self.dir / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        with target.open("a", encoding="utf-8") as f:
            f.write(content)

    def commit(self, msg: str, signoff: bool = True) -> None:
        self.git("add", "-A")
        trailer = "\n\nSigned-off-by: Tengoku Campaign <campaign@tengoku.local>" if signoff else ""
        self.git("commit", "-q", "-m", msg + trailer)

    def run_gate(self, script: str, *args: str, extra_env: dict[str, str] | None = None) -> int:
        argv = [sys.executable, str(self.ci_dir / script), *(args or ("main", "pr"))]
        env = {**os.environ, "TENGOKU_CI_ROOT": str(self.dir)}
        if extra_env:
            env.update(extra_env)
        proc = subprocess.run(argv, cwd=self.dir, capture_output=True, text=True, env=env)
        return proc.returncode


def _verdict(all_zero: bool) -> str:
    return "pass" if all_zero else "fail"


def exercise_pr_gates(tengoku_root: Path) -> dict[str, str]:
    out: dict[str, str] = {}
    core_gates = ("classify.py", "append_only.py", "credits.py", "validate_records.py", "lint_banked.py", "dco.py")

    def with_repo(fn) -> str:
        r = ScenarioRepo(tengoku_root)
        try:
            return fn(r)
        finally:
            r.close()

    out["clean_append"] = with_repo(
        lambda r: (
            r.append(
                "data/staging/lib.jsonl",
                json.dumps({**GOOD_RECORD, "name": "Lib.new", "statement": "theorem Lib.new : (1 : Nat) + 1 = 2"}) + "\n",
            ),
            r.commit("clean"),
            _verdict(all(r.run_gate(g) == 0 for g in core_gates)),
        )[-1]
    )
    out["multi_purpose"] = with_repo(
        lambda r: (
            r.append(
                "data/staging/lib.jsonl",
                json.dumps({**GOOD_RECORD, "name": "Lib.new", "statement": "theorem Lib.new : (1 : Nat) + 1 = 2"}) + "\n",
            ),
            r.write("scripts/x.py", "print(2)\n"),
            r.commit("two things"),
            _verdict(r.run_gate("classify.py") == 0),
        )[-1]
    )
    out["derived_hand_edit"] = with_repo(
        lambda r: (
            r.write("Tengoku/Lib/Basic.lean", "-- hand edit\n"),
            r.commit("hand edit"),
            _verdict(r.run_gate("classify.py") == 0),
        )[-1]
    )
    out["delete_in_staging"] = with_repo(
        lambda r: (
            r.write("data/staging/lib.jsonl", ""),
            r.commit("wipe"),
            _verdict(r.run_gate("append_only.py") == 0),
        )[-1]
    )
    out["credit_removed"] = with_repo(
        lambda r: (
            r.write("Tengoku/Seed/Logic/Basic.lean", "theorem seeded : True := trivial\n"),
            r.commit("drop authors"),
            _verdict(r.run_gate("credits.py") == 0),
        )[-1]
    )
    for key, patch in (
        ("eval_in_context", {"context": "#eval IO.println 1"}),
        ("forbidden_option", {"context": "set_option trace.Meta.synthInstance true in"}),
        ("native_decide", {"proof": ":= by native_decide"}),
        ("unsafe_def", {"context": "unsafe def u : Nat := 1"}),
    ):
        out[key] = with_repo(
            lambda r, p=patch: (
                r.append(
                    "data/staging/lib.jsonl",
                    json.dumps({**GOOD_RECORD, "name": "Lib.bad", "statement": "theorem Lib.bad : (1 : Nat) + 1 = 2", **p}) + "\n",
                ),
                r.commit(key),
                _verdict(r.run_gate("lint_banked.py") == 0),
            )[-1]
        )
    out["unsigned_commit"] = with_repo(
        lambda r: (
            r.append(
                "data/staging/lib.jsonl",
                json.dumps({**GOOD_RECORD, "name": "Lib.unsig", "statement": "theorem Lib.unsig : (1 : Nat) + 1 = 2"}) + "\n",
            ),
            r.commit("unsigned", signoff=False),
            _verdict(r.run_gate("dco.py") == 0),
        )[-1]
    )
    out["bad_source_url"] = with_repo(
        lambda r: (
            r.append(
                "data/staging/lib.jsonl",
                json.dumps(
                    {
                        **GOOD_RECORD,
                        "name": "Lib.src",
                        "statement": "theorem Lib.src : (1 : Nat) + 1 = 2",
                        "source_url": "https://example.com/a.lean",
                    }
                )
                + "\n",
            ),
            r.commit("bad source"),
            _verdict(r.run_gate("validate_records.py") == 0),
        )[-1]
    )
    out["duplicate_in_pr"] = with_repo(
        lambda r: (
            r.append(
                "data/staging/lib.jsonl",
                json.dumps({**GOOD_RECORD, "name": "Lib.dup", "statement": "theorem Lib.dup : (1 : Nat) + 1 = 2"}) + "\n",
            ),
            r.append(
                "data/staging/lib.jsonl",
                json.dumps({**GOOD_RECORD, "name": "Lib.dup", "statement": "theorem Lib.dup : (1 : Nat) + 1 = 2"}) + "\n",
            ),
            r.commit("dup"),
            _verdict(r.run_gate("validate_records.py") == 0),
        )[-1]
    )

    def run_vacuity(acked: bool) -> str:
        r = ScenarioRepo(tengoku_root)
        try:
            rec = {
                **GOOD_RECORD,
                "name": "Lib.vac",
                "statement": "theorem Lib.vac (n : Nat) (h : n < 0) : n = 1",
                "proof": ":= by omega",
                "source_path": "lib/A.lean",
                "context": "",
            }
            r.append("data/staging/lib.jsonl", json.dumps(rec) + "\n")
            r.commit("vac")
            rep = r.dir / "vac.txt"
            rep.write_text(
                "tactics available: [omega]\nVACUOUS Lib.vac Tengoku.Lib._candidate_A omega\n"
                "  its assumptions can never all hold; `omega` derives a contradiction from:\n"
                "    h : n < 0\nchecked 1 theorems in 1 modules: 1 vacuous\n",
                encoding="utf-8",
            )
            body = r.dir / "body.txt"
            body.write_text(
                "Vacuous-Ack: Lib.vac: intentional vacuous hypothesis in campaign fixture.\n" if acked else "No ack.\n",
                encoding="utf-8",
            )
            rc = r.run_gate("vacuity.py", "main", "pr", str(body), extra_env={"VACUITY_REPORT": str(rep), "VACUITY_TARGETS": "0"})
            return _verdict(rc == 0)
        finally:
            r.close()

    out["vacuous_unacked"] = run_vacuity(acked=False)
    out["vacuous_acked"] = run_vacuity(acked=True)
    return out


def exercise_workflow_rules(tengoku_root: Path) -> dict[str, str]:
    script = tengoku_root / "scripts" / "ci" / "workflow_rules.py"
    pin = "a" * 40
    cases = {
        "clean_workflow": (
            "name: sample\non:\n  workflow_dispatch:\npermissions: {}\njobs:\n  build:\n    runs-on: ubuntu-latest\n"
            f"    permissions: {{ contents: read }}\n    steps:\n      - uses: actions/checkout@{pin} # v4\n"
            "        with: { persist-credentials: false }\n"
        ),
        "unpinned_action": (
            "name: sample\non:\n  workflow_dispatch:\npermissions: {}\njobs:\n  build:\n    runs-on: ubuntu-latest\n"
            "    permissions: { contents: read }\n    steps:\n      - uses: actions/checkout@v4\n"
            "        with: { persist-credentials: false }\n"
        ),
        "persist_credentials_missing": (
            "name: sample\non:\n  workflow_dispatch:\npermissions: {}\njobs:\n  build:\n    runs-on: ubuntu-latest\n"
            f"    permissions: {{ contents: read }}\n    steps:\n      - uses: actions/checkout@{pin} # v4\n"
        ),
        "write_and_pr_checkout": (
            "name: sample\non:\n  pull_request_target:\npermissions: {}\njobs:\n  bad:\n    runs-on: ubuntu-latest\n"
            "    permissions: { contents: write }\n    steps:\n"
            f"      - uses: actions/checkout@{pin} # v4\n"
            "        with:\n          ref: ${{ github.event.pull_request.head.sha }}\n          persist-credentials: false\n"
        ),
    }
    out: dict[str, str] = {}
    with tempfile.TemporaryDirectory(prefix="tg-camp-wf-") as d:
        for name, yml_text in cases.items():
            p = Path(d) / f"{name}.yml"
            p.write_text(yml_text, encoding="utf-8")
            proc = subprocess.run([sys.executable, str(script), str(p)], capture_output=True, text=True)
            out[name] = _verdict(proc.returncode == 0)
    return out


class MiniNdjson:
    """Minimal format-3.1 NDJSON generator for `axiom_scan` and `bookkeeper` scenarios."""

    def __init__(self) -> None:
        meta = {
            "meta": {
                "exporter": {"name": "lean4export", "version": "3.1.0"},
                "lean": {"version": "4.34.0-rc2", "githash": "0"},
                "format": {"version": "3.1.0"},
            }
        }
        self.lines: list[str] = [json.dumps(meta, separators=(",", ":"))]
        self.names: dict[tuple[str, ...], int] = {(): 0}
        self.expr_map: dict[str, int] = {}

    def name(self, dotted: str) -> int:
        cur: tuple[str, ...] = ()
        for part in dotted.split("."):
            cur = (*cur, part)
            if cur not in self.names:
                pre = self.names[cur[:-1]]
                idx = len(self.names)
                self.lines.append(json.dumps({"in": idx, "str": {"pre": pre, "str": part}}, separators=(",", ":")))
                self.names[cur] = idx
        return self.names[cur]

    def expr(self, payload: dict) -> int:
        key = json.dumps(payload, sort_keys=True, separators=(",", ":"))
        if key in self.expr_map:
            return self.expr_map[key]
        idx = len(self.expr_map)
        row = dict(payload)
        row["ie"] = idx
        self.lines.append(json.dumps(row, separators=(",", ":")))
        self.expr_map[key] = idx
        return idx

    def const(self, dotted: str) -> int:
        return self.expr({"const": {"name": self.name(dotted), "us": []}})

    def axiom(self, dotted: str, ty: int) -> None:
        self.lines.append(
            json.dumps({"axiom": {"name": self.name(dotted), "levelParams": [], "type": ty, "isUnsafe": False}}, separators=(",", ":"))
        )

    def thm(self, dotted: str, ty: int, val: int) -> None:
        ni = self.name(dotted)
        self.lines.append(
            json.dumps({"thm": {"name": ni, "levelParams": [], "type": ty, "value": val, "all": [ni]}}, separators=(",", ":"))
        )

    def write(self, path: Path) -> None:
        path.write_text("\n".join(self.lines) + "\n", encoding="utf-8")


def _id_prop_terms(b: MiniNdjson) -> tuple[int, int]:
    prop = b.expr({"sort": 0})
    b0 = b.expr({"bvar": 0})
    b1 = b.expr({"bvar": 1})
    nx = b.name("_x")
    a_to_a = b.expr({"forallE": {"name": nx, "type": b0, "body": b1, "binderInfo": "default"}})
    ty = b.expr({"forallE": {"name": nx, "type": prop, "body": a_to_a, "binderInfo": "default"}})
    lam_inner = b.expr({"lam": {"name": nx, "type": b0, "body": b0, "binderInfo": "default"}})
    prf = b.expr({"lam": {"name": nx, "type": prop, "body": lam_inner, "binderInfo": "default"}})
    return ty, prf


def exercise_axiom_scan(tengoku_root: Path) -> dict[str, str]:
    script = tengoku_root / "scripts" / "ci" / "axiom_scan.py"
    out: dict[str, str] = {}
    with tempfile.TemporaryDirectory(prefix="tg-camp-ax-") as d:
        tmp = Path(d)
        # 1. Clean export resting only on standard axioms
        b1 = MiniNdjson()
        ty1, prf1 = _id_prop_terms(b1)
        b1.axiom("propext", ty1)
        b1.thm("Demo.clean", ty1, b1.const("propext"))
        p1 = tmp / "clean.ndjson"
        b1.write(p1)
        out["standard_axioms_clean"] = _verdict(subprocess.run([sys.executable, str(script), str(p1)], capture_output=True).returncode == 0)

        # 2. Theorem resting on sorryAx
        b2 = MiniNdjson()
        ty2, _ = _id_prop_terms(b2)
        b2.axiom("sorryAx", ty2)
        b2.thm("Demo.bad_sorry", ty2, b2.const("sorryAx"))
        p2 = tmp / "sorry.ndjson"
        b2.write(p2)
        out["sorry_theorem"] = _verdict(subprocess.run([sys.executable, str(script), str(p2)], capture_output=True).returncode == 0)

        # 3. Export declaring an unknown non-prelude axiom
        b3 = MiniNdjson()
        ty3, prf3 = _id_prop_terms(b3)
        b3.axiom("Custom.SmuggledAxiom", ty3)
        b3.thm("Demo.ok", ty3, prf3)
        p3 = tmp / "unknown_ax.ndjson"
        b3.write(p3)
        out["unknown_nonprelude_axiom"] = _verdict(
            subprocess.run([sys.executable, str(script), str(p3)], capture_output=True).returncode == 0
        )
    return out


def exercise_notices(tengoku_root: Path) -> dict[str, str]:
    r = ScenarioRepo(tengoku_root)
    try:
        src_path = r.dir / "schemas" / "sources.json"
        raw = src_path.read_text(encoding="utf-8").rstrip()
        # Inject a duplicate top-level `"allowed"` key before the closing brace
        assert raw.endswith("}")
        dup_raw = raw[:-1] + ',\n  "allowed": []\n}\n'
        r.write("schemas/sources.json", dup_raw)
        r.commit("duplicate json key in sources.json")
        rc = r.run_gate("notices_check.py")
        return {"duplicate_json_key": _verdict(rc == 0)}
    finally:
        r.close()


def exercise_splitcheck(tengoku_root: Path, bookkeeper_bin: Path | None = None) -> dict[str, str] | None:
    manifest = tengoku_root / "tools" / "splitcheck" / "bookkeeper" / "Cargo.toml"
    if bookkeeper_bin is None and not manifest.is_file():
        return None
    with tempfile.TemporaryDirectory(prefix="tg-camp-sc-") as d:
        tmp = Path(d)
        bk = bookkeeper_bin
        if bk is None:
            cargo = shutil.which("cargo")
            if not cargo:
                return {"coc_two_chunk_join": "fail", "sorry_target_refused": "fail", "forged_uses_digest_refused": "fail"}
            target_dir = tmp / "target"
            proc = subprocess.run(
                [cargo, "build", "--release", "--locked", "--manifest-path", str(manifest)],
                env={**os.environ, "CARGO_TARGET_DIR": str(target_dir)},
                capture_output=True,
                text=True,
            )
            if proc.returncode != 0:
                return {"coc_two_chunk_join": "fail", "sorry_target_refused": "fail", "forged_uses_digest_refused": "fail"}
            bk = target_dir / "release" / "bookkeeper"

        # Build valid 2-chunk CoC split: chunk 0 proves T1; chunk 1 assumes T1 and proves T2 := T1
        c0 = MiniNdjson()
        ty0, prf0 = _id_prop_terms(c0)
        c0.thm("T1", ty0, prf0)
        p0 = tmp / "c0.ndjson"
        c0.write(p0)

        c1 = MiniNdjson()
        ty1, _ = _id_prop_terms(c1)
        c1.axiom("T1", ty1)
        c1.thm("T2", ty1, c1.const("T1"))
        p1 = tmp / "c1.ndjson"
        c1.write(p1)

        r0, r1 = tmp / "r0", tmp / "r1"
        subprocess.run([str(bk), "receipt", str(p0), "--out", str(r0)], check=True, capture_output=True)
        subprocess.run([str(bk), "receipt", str(p1), "--out", str(r1)], check=True, capture_output=True)

        ok_join = subprocess.run(
            [
                str(bk),
                "join",
                "--no-kernel",
                "--permitted",
                "propext",
                "--targets",
                "T2",
                "--out",
                str(tmp / "ok.bin"),
                "--report",
                str(tmp / "ok.json"),
                str(r0),
                str(r1),
            ],
            capture_output=True,
        )

        # Case 2: T1 proved from sorryAx in chunk 0 -> T2 must be refused
        cs = MiniNdjson()
        tys, _ = _id_prop_terms(cs)
        cs.axiom("sorryAx", tys)
        cs.thm("T1", tys, cs.const("sorryAx"))
        ps = tmp / "cs.ndjson"
        cs.write(ps)
        rs = tmp / "rs"
        subprocess.run([str(bk), "receipt", str(ps), "--out", str(rs)], check=True, capture_output=True)
        bad_sorry = subprocess.run(
            [
                str(bk),
                "join",
                "--no-kernel",
                "--permitted",
                "propext,sorryAx",
                "--targets",
                "T2",
                "--out",
                str(tmp / "s.bin"),
                "--report",
                str(tmp / "s.json"),
                str(rs),
                str(r1),
            ],
            capture_output=True,
        )

        # Case 3: Corrupt `.uses.bin` bytes on r1 -> SHA-256 verification in `bookkeeper join` must refuse
        r1_tampered = tmp / "r1_bad"
        shutil.copyfile(f"{r1}.json", f"{r1_tampered}.json")
        raw_uses = Path(f"{r1}.uses.bin").read_bytes()
        Path(f"{r1_tampered}.uses.bin").write_bytes(raw_uses + b"\x00")
        bad_uses = subprocess.run(
            [
                str(bk),
                "join",
                "--no-kernel",
                "--permitted",
                "propext",
                "--targets",
                "T2",
                "--out",
                str(tmp / "u.bin"),
                "--report",
                str(tmp / "u.json"),
                str(r0),
                str(r1_tampered),
            ],
            capture_output=True,
        )

        return {
            "coc_two_chunk_join": _verdict(ok_join.returncode == 0),
            "sorry_target_refused": _verdict(bad_sorry.returncode == 0),
            "forged_uses_digest_refused": _verdict(bad_uses.returncode == 0),
        }


def run_all(tengoku_root: Path, bookkeeper_bin: Path | None = None) -> dict:
    obs: dict = {}
    if (tengoku_root / "scripts" / "ci" / "classify.py").is_file():
        obs["scenarios"] = exercise_pr_gates(tengoku_root)
    if (tengoku_root / "scripts" / "ci" / "workflow_rules.py").is_file():
        obs["workflow_cases"] = exercise_workflow_rules(tengoku_root)
    if (tengoku_root / "scripts" / "ci" / "axiom_scan.py").is_file():
        obs["axiom_cases"] = exercise_axiom_scan(tengoku_root)
    if (tengoku_root / "scripts" / "ci" / "notices_check.py").is_file():
        obs["notices_cases"] = exercise_notices(tengoku_root)
    sc = exercise_splitcheck(tengoku_root, bookkeeper_bin=bookkeeper_bin)
    if sc is not None:
        obs["splitcheck_cases"] = sc
    return obs


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--tengoku", type=Path, required=True, help="checkout of competemath/tengoku under test")
    ap.add_argument("--out", type=Path, required=True, help="directory for raw observation files")
    a = ap.parse_args(argv)
    tengoku_dir = checked_path(a.tengoku)
    out_dir = checked_path(a.out)
    out_dir.mkdir(parents=True, exist_ok=True)
    obs = run_all(tengoku_dir)
    (out_dir / "observation.json").write_text(json.dumps(obs, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(obs, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
