"""The licence notices are in step with the source registry (scripts/check_notices.py).

Regression (2026-12-05): 46 MIT libraries were registered with no copyright line in LICENSE-THIRD-PARTY.md, 19
registered repositories' NOTICE files were not reproduced in NOTICE, and 3 intake libraries shipped with no licence in
schemas/sources.json, because nothing compared the three with what Tengoku ships.
"""

import contextlib
import importlib.util
import io
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

SPEC = importlib.util.spec_from_file_location("check_notices", Path(__file__).resolve().parents[1] / "check_notices.py")
cn = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(cn)

ROOT = Path(__file__).resolve().parents[2]
THIRD_PARTY = """# Third-party licences

## 2. Records

| Licence | Library | Registry keys | Upstream copyright | Files |
|---|---|---|---|---|
| MIT | [Owner/Listed](https://github.com/Owner/Listed) | `listed` | Copyright (c) 2026 A | none yet |

## 5. Notices

### MIT

Permission is hereby granted ...
"""
REGISTRY = {
    "licences": {
        "https://github.com/owner/listed": "MIT",
        "https://github.com/owner/unlisted": "MIT",
        "https://github.com/owner/apache": "Apache-2.0",
        "https://github.com/owner/bsd": "BSD-3-Clause",
        "https://competemath.com/practice/problems": "MIT",
    },
    "corpora": {"apache": {"repo": "https://github.com/owner/apache.git", "commit": "c" * 40, "roots": ["A"]}},
}


class Rows(unittest.TestCase):
    def test_a_library_without_a_row_is_reported_and_a_listed_one_is_not(self):
        out = cn.missing_rows(REGISTRY, THIRD_PARTY)
        self.assertTrue(any("owner/unlisted" in line and "section 2" in line for line in out))
        self.assertFalse(any("owner/listed " in line for line in out))

    def test_a_licence_without_its_text_is_reported(self):
        out = cn.missing_rows(REGISTRY, THIRD_PARTY)
        self.assertTrue(any("BSD-3-Clause" in line and "section 5" in line for line in out))

    def test_apache_and_non_repository_sources_need_no_row(self):
        out = "\n".join(cn.missing_rows(REGISTRY, THIRD_PARTY))
        self.assertNotIn("owner/apache", out)
        self.assertNotIn("competemath.com", out)

    def test_a_row_in_another_section_does_not_count(self):
        moved = THIRD_PARTY.replace("## 5. Notices", "## 4. Removed\n\n[owner/unlisted](x)\n\n## 5. Notices")
        self.assertTrue(any("owner/unlisted" in line for line in cn.missing_rows(REGISTRY, moved)))

    def test_the_repository_itself_is_in_step(self):
        registry = json.loads((ROOT / "schemas/sources.json").read_text(encoding="utf-8"))
        self.assertEqual(cn.missing_rows(registry, (ROOT / "LICENSE-THIRD-PARTY.md").read_text(encoding="utf-8")), [])


class Licences(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.intake = Path(self.tmp.name)

    def tearDown(self):
        self.tmp.cleanup()

    def ship(self, lib, repo):
        (self.intake / lib).mkdir()
        record = {"source_url": f"https://github.com/{repo}/blob/" + "d" * 40 + "/A.lean"}
        (self.intake / lib / "manifest.jsonl").write_text(json.dumps(record) + "\n", encoding="utf-8")

    def test_a_shipped_library_with_no_licence_is_reported(self):
        self.ship("new", "Owner/New")
        self.assertEqual(
            cn.unlicensed(REGISTRY, cn.first_lines(self.intake)),
            ["owner/new is shipped but has no licence in schemas/sources.json `licences`"],
        )

    def test_shipped_libraries_with_a_licence_are_not(self):
        self.ship("listed", "Owner/Listed")  # an intake library, case aside the same repository
        self.assertEqual(cn.unlicensed(REGISTRY, cn.first_lines(self.intake)), [])  # owner/apache, a corpus, has one too

    def test_the_repository_itself_is_in_step(self):
        registry = json.loads((ROOT / "schemas/sources.json").read_text(encoding="utf-8"))
        self.assertEqual(cn.unlicensed(registry), [])


class Notices(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.intake = Path(self.tmp.name)

    def tearDown(self):
        self.tmp.cleanup()

    def test_an_intake_library_is_read_at_the_commit_its_manifest_names(self):
        (self.intake / "lib").mkdir()
        record = {"source_url": "https://github.com/Owner/Unlisted/blob/" + "d" * 40 + "/A/B.lean#L3"}
        (self.intake / "lib" / "manifest.jsonl").write_text(json.dumps(record) + "\n", encoding="utf-8")
        got = dict(cn.targets(REGISTRY, cn.first_lines(self.intake)))
        self.assertEqual(got["owner/unlisted"], "d" * 40)
        self.assertEqual(got["owner/apache"], "c" * 40)
        self.assertIsNone(got["owner/listed"])

    def test_the_pinned_commit_is_asked_for_and_an_unreadable_repository_is_a_warning(self):
        asked = {}

        def list_root(s, commit):
            asked[s] = commit
            return None if s == "owner/bsd" else (["NOTICE", "LICENSE"] if s == "owner/apache" else ["LICENSE"])

        found, unreadable = cn.upstream(REGISTRY, list_root, cn.first_lines(self.intake))
        self.assertEqual(asked["owner/apache"], "c" * 40)
        self.assertIsNone(asked["owner/listed"])
        self.assertEqual(found, {"owner/apache": ["NOTICE"]})
        self.assertEqual(len(unreadable), 1)

    def test_a_notice_is_found_only_by_its_reproduction_header(self):
        found = {"owner/apache": ["NOTICE"], "owner/other": ["NOTICE.md"]}
        notice = "NOTICE of apache (registry key apache)\nhttps://github.com/Owner/Apache, file NOTICE at commit " + "c" * 40
        self.assertEqual(cn.missing_notices(found, notice), ["owner/other: NOTICE.md is not reproduced in NOTICE"])

    def test_only_notice_files_count(self):
        found, _ = cn.upstream(
            {"licences": {"https://github.com/o/r": "MIT"}, "corpora": {}},
            lambda s, c: ["NOTICE.md", "NOTICES", "notice", "NOTICEBOARD.lean", "NOTICE.extra.yml", "LICENSE"],
            [],
        )
        self.assertEqual(found, {"o/r": ["NOTICE.md", "notice"]})

    def test_a_manifest_that_is_not_a_pin_is_ignored(self):
        good = json.dumps({"source_url": "https://github.com/O/R/blob/" + "a" * 40 + "/X.lean"})
        self.assertEqual(cn.pin(good), ("o/r", "a" * 40))
        for bad in (
            "",
            "[1]",
            "{",
            json.dumps({"source_url": 5}),
            json.dumps({"source_url": "https://github.com/o/r?x/blob/" + "a" * 40 + "/X"}),
        ):
            self.assertIsNone(cn.pin(bad), bad)

    def test_a_corpus_without_a_full_commit_is_not_a_pin(self):
        registry = {"licences": {}, "corpora": {"x": {"repo": "https://github.com/o/r", "commit": "main", "roots": ["X"]}}}
        self.assertEqual(cn.pinned(registry, []), set())


class Command(unittest.TestCase):
    """main(): what `python3 scripts/check_notices.py [--upstream]` prints and returns."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        (self.root / "schemas").mkdir()
        (self.root / "LICENSE-THIRD-PARTY.md").write_text(THIRD_PARTY, encoding="utf-8")
        (self.root / "NOTICE").write_text("Tengoku\n", encoding="utf-8")
        self.addCleanup(self.tmp.cleanup)

    def run_main(self, registry, argv, upstream=None):
        (self.root / "schemas/sources.json").write_text(json.dumps(registry), encoding="utf-8")
        with mock.patch.object(cn, "ROOT", self.root), mock.patch.object(cn, "first_lines", lambda *a, **k: []):
            with mock.patch.object(cn, "upstream", upstream or (lambda registry: ({}, []))):
                with contextlib.redirect_stdout(io.StringIO()) as out:
                    rc = cn.main(argv)
        return rc, out.getvalue()

    def test_a_tree_in_step_passes(self):
        listed = {"licences": {"https://github.com/owner/listed": "MIT"}, "corpora": {}}
        rc, out = self.run_main(listed, [])
        self.assertEqual(rc, 0, out)
        self.assertIn("in step with the registry", out)

    def test_what_is_missing_is_listed_and_fails(self):
        rc, out = self.run_main(REGISTRY, [])
        self.assertEqual(rc, 1, out)
        self.assertIn("owner/unlisted", out)
        self.assertIn("missing", out)

    def test_upstream_adds_the_notice_files_and_the_unreadable_repositories(self):
        listed = {"licences": {"https://github.com/owner/listed": "MIT"}, "corpora": {}}
        rc, out = self.run_main(listed, ["--upstream"], lambda registry: ({"owner/listed": ["NOTICE"]}, ["owner/gone: not readable"]))
        self.assertEqual(rc, 1, out)
        self.assertIn("warning: owner/gone: not readable", out)
        self.assertIn("owner/listed: NOTICE is not reproduced in NOTICE", out)

    def test_the_command_passes_on_the_repository(self):
        done = subprocess.run([sys.executable, str(ROOT / "scripts/check_notices.py")], capture_output=True, text=True, check=False)
        self.assertEqual(done.returncode, 0, done.stdout + done.stderr)


if __name__ == "__main__":
    unittest.main()
