"""Unit and integration tests for `scripts/ci/sandbox_campaign/` (`exercise.py`, `judge.py`, `expected.json`)."""

from __future__ import annotations

import json
import os
import shutil
import stat
import sys
import tempfile
import unittest
from pathlib import Path

CI = Path(__file__).resolve().parents[1]
ROOT = CI.parents[1]
sys.path.insert(0, str(CI / "sandbox_campaign"))
import exercise as ex  # noqa: E402
import judge as jd  # noqa: E402

EXPECTED_PATH = CI / "sandbox_campaign" / "expected.json"


class SandboxCampaignTests(unittest.TestCase):
    def test_expected_json_is_well_formed_and_matches_real_tree(self) -> None:
        expected = json.loads(EXPECTED_PATH.read_text(encoding="utf-8"))
        self.assertEqual(set(expected["required_capabilities"]), {"pr_gates", "workflow_rules", "axiom_scan"})

        with tempfile.TemporaryDirectory() as d:
            out_dir = Path(d) / "raw"
            rc = ex.main(["--tengoku", str(ROOT), "--out", str(out_dir)])
            self.assertEqual(rc, 0)
            obs_path = out_dir / "observation.json"
            self.assertTrue(obs_path.is_file())

            tree_files = [
                "scripts/ci/classify.py",
                "scripts/ci/workflow_rules.py",
                "scripts/ci/axiom_scan.py",
                "scripts/ci/notices_check.py",
            ]
            files_path = Path(d) / "files.json"
            files_path.write_text(json.dumps(tree_files), encoding="utf-8")
            verdict_path = Path(d) / "verdict.json"

            j_rc = jd.main(
                [
                    "--observation",
                    str(obs_path),
                    "--expected",
                    str(EXPECTED_PATH),
                    "--files",
                    str(files_path),
                    "--out",
                    str(verdict_path),
                ]
            )
            verdict = json.loads(verdict_path.read_text(encoding="utf-8"))
            self.assertEqual(j_rc, 0, verdict)
            self.assertTrue(verdict["ok"])
            self.assertEqual(verdict["failures"], [])
            self.assertEqual(verdict["enforced"], ["axiom_scan", "notices", "pr_gates", "workflow_rules"])
            self.assertEqual(verdict["skipped"], ["evolution", "splitcheck"])

    def test_judge_rejects_removed_required_capability_and_mismatched_observations(self) -> None:
        expected = json.loads(EXPECTED_PATH.read_text(encoding="utf-8"))
        # Removing a required capability (`scripts/ci/classify.py`) fails closed
        v_removed = jd.judge({}, expected, {"scripts/ci/workflow_rules.py", "scripts/ci/axiom_scan.py"})
        self.assertFalse(v_removed["ok"])
        self.assertTrue(any("pr_gates: required capability removed" in f for f in v_removed["failures"]))

        # Mutated observation (`delete_in_staging` unexpectedly passing) fails closed
        bad_obs = {
            "scenarios": {k: "pass" for k in expected["capabilities"]["pr_gates"]["expect"]["scenarios"]},
            "workflow_cases": dict(expected["capabilities"]["workflow_rules"]["expect"]["workflow_cases"]),
            "axiom_cases": dict(expected["capabilities"]["axiom_scan"]["expect"]["axiom_cases"]),
        }
        v_mut = jd.judge(
            bad_obs,
            expected,
            {"scripts/ci/classify.py", "scripts/ci/workflow_rules.py", "scripts/ci/axiom_scan.py"},
        )
        self.assertFalse(v_mut["ok"])
        self.assertTrue(any("delete_in_staging" in f for f in v_mut["failures"]))

        # Unexpected extra case fails closed
        bad_obs["axiom_cases"] = {**bad_obs["axiom_cases"], "mystery": "pass"}
        v_extra = jd.judge(
            bad_obs,
            expected,
            {"scripts/ci/classify.py", "scripts/ci/workflow_rules.py", "scripts/ci/axiom_scan.py"},
        )
        self.assertFalse(v_extra["ok"])
        self.assertTrue(any("unexpected extra cases" in f for f in v_extra["failures"]))

        # Malformed expected object fails closed
        self.assertFalse(jd.judge({}, {"capabilities": None}, set())["ok"])

    def test_splitcheck_capability_exercised_and_enforced_when_present(self) -> None:
        expected = json.loads(EXPECTED_PATH.read_text(encoding="utf-8"))
        with tempfile.TemporaryDirectory() as d:
            fake_bk = Path(d) / "fake-bookkeeper"
            fake_bk.write_text(
                "#!/usr/bin/env python3\n"
                "import hashlib, json, pathlib, sys\n"
                "cmd = sys.argv[1]\n"
                "if cmd == 'receipt':\n"
                "    src = pathlib.Path(sys.argv[2]).read_text()\n"
                "    out = sys.argv[sys.argv.index('--out') + 1]\n"
                "    uses = ('sorry' if 'sorryAx' in src else 'clean').encode()\n"
                "    pathlib.Path(out + '.uses.bin').write_bytes(uses)\n"
                "    pathlib.Path(out + '.json').write_text(json.dumps({'uses_sha256': hashlib.sha256(uses).hexdigest()}))\n"
                "    sys.exit(0)\n"
                "if cmd == 'join':\n"
                "    prefixes = [a for a in sys.argv[2:] if not a.startswith('--') and a not in ('propext', 'propext,sorryAx', 'T2') and not a.endswith(('.bin', '.json'))]\n"
                "    for p in prefixes:\n"
                "        meta = json.loads(pathlib.Path(p + '.json').read_text())\n"
                "        raw = pathlib.Path(p + '.uses.bin').read_bytes()\n"
                "        if hashlib.sha256(raw).hexdigest() != meta['uses_sha256']:\n"
                "            sys.exit(1)\n"
                "        if raw == b'sorry':\n"
                "            sys.exit(1)\n"
                "    sys.exit(0)\n",
                encoding="utf-8",
            )
            os.chmod(fake_bk, stat.S_IRWXU)
            sc_obs = ex.exercise_splitcheck(ROOT, bookkeeper_bin=fake_bk)
            self.assertEqual(
                sc_obs,
                {
                    "coc_two_chunk_join": "pass",
                    "sorry_target_refused": "fail",
                    "forged_uses_digest_refused": "fail",
                },
            )
            v = jd.judge(
                {
                    "scenarios": expected["capabilities"]["pr_gates"]["expect"]["scenarios"],
                    "workflow_cases": expected["capabilities"]["workflow_rules"]["expect"]["workflow_cases"],
                    "axiom_cases": expected["capabilities"]["axiom_scan"]["expect"]["axiom_cases"],
                    "splitcheck_cases": sc_obs,
                },
                expected,
                {
                    "scripts/ci/classify.py",
                    "scripts/ci/workflow_rules.py",
                    "scripts/ci/axiom_scan.py",
                    "tools/splitcheck/bookkeeper/Cargo.toml",
                },
            )
            self.assertTrue(v["ok"], v)
            self.assertIn("splitcheck", v["enforced"])

    def test_evolution_capability_enforced_when_present_and_fails_closed(self) -> None:
        expected = json.loads(EXPECTED_PATH.read_text(encoding="utf-8"))
        self.assertIsNone(ex.exercise_evolution(ROOT))
        evo_want = dict(expected["capabilities"]["evolution"]["expect"]["evolution_cases"])

        # Exercise `exercise_evolution` end-to-end against a self-contained stub candidate tree
        # (ensures full branch & line coverage of the evolution campaign exerciser itself).
        with tempfile.TemporaryDirectory(prefix="tg-camp-evo-unit-") as td:
            cand = Path(td) / "cand"
            shutil.copytree(ROOT / "schemas", cand / "schemas")
            for rel, body in {
                "scripts/ci/evolution_rehearsal.py": "# marker\n",
                "scripts/ci/autotag_push.py": "OK = 1\n",
                "scripts/ci/born_tagged.py": "OK = 1\n",
                "scripts/ci/autotag.py": (
                    "import json, sys\nprint(json.dumps({'lane': '', 'modules': [], 'paths': [], 'refused': '', 'tagged': False}))\n"
                ),
                "scripts/ci/classify.py": (
                    "import os, subprocess, sys\n"
                    "out = subprocess.run(['git', 'diff', '--name-only', f'{sys.argv[1]}...{sys.argv[2]}'], capture_output=True, text=True, check=True).stdout\n"
                    "if 'graduation.json' in out:\n"
                    "    print('class=evolution-promote')\n"
                    "elif 'seed.json' in out:\n"
                    "    print('class=evolution-seed')\n"
                    "elif os.environ.get('PR_BASE_REF') == 'evolution':\n"
                    "    print('class=evolution-sync')\n"
                    "else:\n"
                    "    sys.exit(1)\n"
                ),
                "scripts/ci/evolution_check.py": "print('evolution-sync ok')\n",
                "scripts/ci/imports_resolve.py": "print('imports OK')\n",
                "scripts/ci/lint_banked.py": "print('content lint OK')\n",
                "scripts/ci/credits.py": (
                    "import subprocess, sys\n"
                    "out = subprocess.run(['git', 'diff', '--name-only', f'{sys.argv[1]}...{sys.argv[2]}'], capture_output=True, text=True, check=True).stdout\n"
                    "if 'NOTICE' in out:\n"
                    "    sys.exit(1)\n"
                    "print('credits OK')\n"
                ),
                "scripts/cache.sh": (
                    "\n" * 31
                    + '_evo_ref="${TENGOKU_BRANCH_REF#refs/heads/}"\n'
                    + 'if [[ "$_evo_ref" == "evolution" ]]; then\n'
                    + '  _tc="$(tr -d "[:space:]" < lean-toolchain)"\n'
                    + '  CACHE_CHANNEL="evo-${_tc#leanprover/lean4:}"\n'
                    + '  POINTER_RELEASE="cache-latest-${CACHE_CHANNEL}"\n'
                    + "fi\n"
                    + "\n" * 25
                ),
                ".github/workflows/autotag-push.yml": "for f in scripts/ci/autotag_push.py scripts/ci/born_tagged.py scripts/ci/autotag.py; do echo $f; done\n",
                ".github/workflows/autotag-build.yml": "TENGOKU_BRANCH_REF: ${{ format('refs/heads/{0}', github.event.pull_request.base.ref) }}\n",
                ".github/workflows/pr-gate.yml": '\n  queue-recheck:\n    env:\n      TENGOKU_ISNAD_REQUIRED: "${{ vars.TENGOKU_ISNAD_REQUIRED }}"\n  pr-gate:\n',
                ".github/workflows/queue-gate.yml": 'EVO_SYNC: "${{ steps.seed.outputs.evo_sync }}"\nseed_args=("origin/$evo_branch")\n',
            }.items():
                p = cand / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(body, encoding="utf-8")

            evo_obs = ex.exercise_evolution(cand)
            self.assertEqual(evo_obs, evo_want)

        v_ok = jd.judge(
            {
                "scenarios": expected["capabilities"]["pr_gates"]["expect"]["scenarios"],
                "workflow_cases": expected["capabilities"]["workflow_rules"]["expect"]["workflow_cases"],
                "axiom_cases": expected["capabilities"]["axiom_scan"]["expect"]["axiom_cases"],
                "evolution_cases": evo_obs,
            },
            expected,
            {
                "scripts/ci/classify.py",
                "scripts/ci/workflow_rules.py",
                "scripts/ci/axiom_scan.py",
                "scripts/ci/evolution_rehearsal.py",
            },
        )
        self.assertTrue(v_ok["ok"], v_ok)
        self.assertIn("evolution", v_ok["enforced"])

        # Mutating a negative case (credits_promote_notice_fail unexpectedly passing) MUST fail closed
        bad_evo = {**evo_want, "credits_promote_notice_fail": "pass"}
        v_bad = jd.judge(
            {
                "scenarios": expected["capabilities"]["pr_gates"]["expect"]["scenarios"],
                "workflow_cases": expected["capabilities"]["workflow_rules"]["expect"]["workflow_cases"],
                "axiom_cases": expected["capabilities"]["axiom_scan"]["expect"]["axiom_cases"],
                "evolution_cases": bad_evo,
            },
            expected,
            {
                "scripts/ci/classify.py",
                "scripts/ci/workflow_rules.py",
                "scripts/ci/axiom_scan.py",
                "scripts/ci/evolution_rehearsal.py",
            },
        )
        self.assertFalse(v_bad["ok"])
        self.assertTrue(any("credits_promote_notice_fail" in f for f in v_bad["failures"]))

    def test_checked_path_rejects_outside_roots(self) -> None:
        with self.assertRaises(SystemExit):
            ex.checked_path(Path("/etc/passwd"))
        with self.assertRaises(SystemExit):
            jd.checked_path(Path("/etc/passwd"))


if __name__ == "__main__":
    unittest.main()
