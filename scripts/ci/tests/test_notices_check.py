"""notices_check.py: a PR keeps the licence notices in step with what Tengoku ships, and fails only on what it introduces.

Regression (2026-12-05): 46 MIT libraries were registered with no copyright line, 19 registered repositories' NOTICE files
were not reproduced, and 3 intake libraries shipped with no licence recorded, because no check of the gate compared them.
"""

from __future__ import annotations

import contextlib
import io
import json
import os
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from test_gates import Repo  # noqa: E402

C = "c" * 40
D = "d" * 40
REGISTRY = {
    "allowed": [],
    "licences": {"https://github.com/Owner/Listed": "MIT", "https://github.com/Owner/Apache": "Apache-2.0"},
    "corpora": {"apache": {"repo": "https://github.com/Owner/Apache.git", "commit": C, "roots": ["A"]}},
}
THIRD_PARTY = """# Third-party licences

## 2. Records

| Licence | Library | Registry keys | Upstream copyright | Files |
|---|---|---|---|---|
| MIT | [Owner/Listed](https://github.com/Owner/Listed) | `listed` | Copyright (c) 2026 A | none yet |

## 5. Notices

### MIT

Permission is hereby granted ...
"""
NOTICE = f"""Tengoku

NOTICE of Apache (registry key apache)
https://github.com/Owner/Apache, file NOTICE at commit {C}
Reproduced unchanged.

Apache, by its authors.
"""
ROW = "| MIT | [Owner/New](https://github.com/Owner/New) | `new` | Copyright (c) 2026 B | none yet |\n"


def manifest(repo: str, commit: str = D) -> str:
    return json.dumps({"name": "X.y", "source_url": f"https://github.com/{repo}/blob/{commit}/X.lean"}) + "\n"


class NoticesCheck(unittest.TestCase):
    def setUp(self):
        self.r = Repo()
        self.r.git("checkout", "-q", "main")
        self.r.write("schemas/sources.json", json.dumps(REGISTRY, indent=2) + "\n")
        self.r.write("LICENSE-THIRD-PARTY.md", THIRD_PARTY)
        self.r.write("NOTICE", NOTICE)
        self.r.write("data/intake/listed/manifest.jsonl", manifest("Owner/Listed"))
        self.r.commit("notices")
        self.r.git("checkout", "-q", "-B", "pr")
        # a `gh` that answers `gh api repos/<s>/contents/?ref=<commit>` from FAKE_GH: {"<s>@<commit>": [root file names]}
        self.bin = tempfile.TemporaryDirectory()
        gh = Path(self.bin.name) / "gh"
        gh.write_text(
            "#!/usr/bin/env python3\nimport json, os, re, sys\n"
            "m = re.fullmatch(r'repos/(.+)/contents/\\?ref=(.+)', sys.argv[2])\n"
            "names = json.loads(os.environ.get('FAKE_GH', '{}')).get(f'{m.group(1)}@{m.group(2)}') if m else None\n"
            "sys.exit(1) if names is None else print('\\n'.join(names))\n"
        )
        gh.chmod(0o755)

    def tearDown(self):
        self.bin.cleanup()

    def registry(self, **licences_and_corpora):
        reg = json.loads((self.r.dir / "schemas/sources.json").read_text())
        reg["licences"].update(licences_and_corpora.get("licences", {}))
        reg["corpora"].update(licences_and_corpora.get("corpora", {}))
        self.r.write("schemas/sources.json", json.dumps(reg, indent=2) + "\n")

    def gate(self, roots=None):
        self.r.commit("pr")
        env = {"PATH": f"{self.bin.name}{os.pathsep}{os.environ['PATH']}", "FAKE_GH": json.dumps(roots or {})}
        return self.r.gate("notices_check.py", env=env)

    def test_a_pr_that_touches_no_notice_or_registry_is_not_read(self):
        self.r.write("README.md", "# changed\n")
        rc, out = self.gate()
        self.assertEqual(rc, 0, out)

    def test_an_mit_library_registered_without_its_copyright_row_fails(self):
        self.registry(licences={"https://github.com/Owner/New": "MIT"})
        rc, out = self.gate()
        self.assertEqual(rc, 1, out)
        self.assertIn("https://github.com/Owner/New has no row in LICENSE-THIRD-PARTY.md section 2", out)

    def test_an_mit_library_registered_with_its_row_passes(self):
        self.registry(licences={"https://github.com/Owner/New": "MIT"})
        self.r.write("LICENSE-THIRD-PARTY.md", THIRD_PARTY.replace("\n\n## 5.", "\n" + ROW + "\n## 5."))
        rc, out = self.gate()
        self.assertEqual(rc, 0, out)

    def test_an_intake_library_shipped_with_no_licence_fails(self):
        self.r.write("data/intake/new/manifest.jsonl", manifest("Owner/New"))
        rc, out = self.gate({f"owner/new@{D}": ["LICENSE"]})
        self.assertEqual(rc, 1, out)
        self.assertIn("owner/new is shipped but has no licence", out)

    def test_a_new_pin_with_a_notice_file_must_reproduce_it(self):
        self.registry(
            licences={"https://github.com/Owner/Other": "Apache-2.0"},
            corpora={"other": {"repo": "https://github.com/Owner/Other", "commit": D, "roots": ["O"]}},
        )
        roots = {f"owner/other@{D}": ["LICENSE", "NOTICE"]}
        rc, out = self.gate(roots)
        self.assertEqual(rc, 1, out)
        self.assertIn("owner/other: NOTICE is not reproduced in NOTICE", out)
        self.r.write(
            "NOTICE", NOTICE + f"\nNOTICE of Other (registry key other)\nhttps://github.com/Owner/Other, file NOTICE at commit {D}\n"
        )
        rc, out = self.gate(roots)
        self.assertEqual(rc, 0, out)

    def test_a_new_pin_that_cannot_be_read_fails(self):
        self.registry(
            licences={"https://github.com/Owner/Gone": "Apache-2.0"},
            corpora={"gone": {"repo": "https://github.com/Owner/Gone", "commit": D, "roots": ["G"]}},
        )
        rc, out = self.gate({})
        self.assertEqual(rc, 1, out)
        self.assertIn("owner/gone cannot be read on GitHub", out)

    def test_a_gap_already_on_the_base_is_reported_not_failed(self):
        self.r.git("checkout", "-q", "main")
        self.registry(licences={"https://github.com/Owner/Old": "MIT"})
        self.r.commit("an old gap")
        self.r.git("checkout", "-q", "-B", "pr")
        self.r.write("NOTICE", NOTICE + "\nmore\n")
        rc, out = self.gate()
        self.assertEqual(rc, 0, out)
        self.assertIn("already on the base", out)

    def test_taking_a_reproduction_out_of_notice_fails_while_its_repository_is_registered(self):
        self.r.write("NOTICE", "Tengoku\n")
        rc, out = self.gate()
        self.assertEqual(rc, 1, out)
        self.assertIn("NOTICE no longer reproduces Owner/Apache's NOTICE", out)

    def test_taking_a_licence_away_from_a_library_that_still_ships_fails(self):
        reg = json.loads((self.r.dir / "schemas/sources.json").read_text())
        del reg["licences"]["https://github.com/Owner/Listed"]
        self.r.write("schemas/sources.json", json.dumps(reg, indent=2) + "\n")
        rc, out = self.gate()
        self.assertEqual(rc, 1, out)
        self.assertIn("owner/listed is shipped but has no licence", out)  # its manifest is not part of the PR

    def test_a_base_whose_registry_is_broken_has_the_head_judged_afresh(self):
        self.r.git("checkout", "-q", "main")
        self.r.write("schemas/sources.json", "{")
        self.r.commit("a broken registry")
        self.r.git("checkout", "-q", "-B", "pr")
        self.r.write("schemas/sources.json", json.dumps(REGISTRY, indent=2) + "\n")
        rc, out = self.gate({f"owner/apache@{C}": ["LICENSE", "NOTICE"]})  # every pin is new against an empty base
        self.assertEqual(rc, 0, out)
        self.assertNotIn("already on the base", out)
        self.r.write("NOTICE", "Tengoku\n")
        rc, out = self.gate({f"owner/apache@{C}": ["LICENSE", "NOTICE"]})
        self.assertEqual(rc, 1, out)
        self.assertIn("owner/apache: NOTICE is not reproduced in NOTICE", out)

    def test_a_broken_registry_fails_with_a_message_not_a_traceback(self):
        for broken in ("{", "[]", '{"licences": {"https://github.com/o/r": 5}, "corpora": {}}', '{"licences": {}, "corpora": {"x": 1}}'):
            with self.subTest(broken):
                self.r.write("schemas/sources.json", broken)
                rc, out = self.gate()
                self.assertEqual(rc, 1, out)
                self.assertIn("cannot be read at the PR's head", out)
                self.assertNotIn("Traceback", out)


class Usage(unittest.TestCase):
    def test_without_two_revisions_it_prints_its_usage(self):
        sys.path.insert(0, str(HERE.parent))
        import notices_check

        with contextlib.redirect_stdout(io.StringIO()) as out:
            self.assertEqual(notices_check.main([]), 2)
        self.assertIn("notices_check.py <base> <head>", out.getvalue())


if __name__ == "__main__":
    unittest.main()
