"""notices_check.py: a PR keeps the licence notices in step with what Tengoku ships, and fails only on what it introduces.

Regression (2026-12-05): 46 MIT libraries were registered with no copyright line, 19 registered repositories' NOTICE files
were not reproduced, and 3 intake libraries shipped with no licence recorded, because no check of the gate compared them.
Review of the first version (2026-12-07): a bumped pin passed with the reproduction taken at the old commit, and a corpus
pinned to anything but a full commit id was skipped without a word.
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
SEP = "=" * 80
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


def reproduction(name: str, key: str, repo: str, commit: str, body: str, file: str = "NOTICE") -> str:
    """A block of NOTICE as NOTICE lays one out: the heading between separator lines, then the file's text."""
    return f"\n{SEP}\nNOTICE of {name} (registry key {key})\nhttps://github.com/{repo}, file {file} at commit {commit}\nReproduced unchanged.\n{SEP}\n\n{body}"


NOTICE = "Tengoku\n" + reproduction("Apache", "apache", "Owner/Apache", C, "Apache, by its authors.\n")
ROW = "| MIT | [Owner/New](https://github.com/Owner/New) | `new` | Copyright (c) 2026 B | none yet |\n"
# what the fake `gh` serves: the root file names of a repository at a commit, and a file's text there
OTHER_ROOT = {f"owner/other@{D}": ["LICENSE", "NOTICE"]}
OTHER_FILE = {f"owner/other@{D}/NOTICE": "Other, by its authors.\n"}
FAKE_GH = r"""#!/usr/bin/env python3
import json, os, re, sys
path = next((a for a in sys.argv[1:] if a.startswith("repos/")), "")
m = re.fullmatch(r"repos/(.+)/contents/\?ref=(.+)", path)
if m:
    names = json.loads(os.environ.get("FAKE_GH", "{}")).get(f"{m.group(1)}@{m.group(2)}")
    sys.exit(1) if names is None else print("\n".join(names))
else:
    m = re.fullmatch(r"repos/(.+)/contents/(.+)\?ref=(.+)", path)
    text = json.loads(os.environ.get("FAKE_FILES", "{}")).get(f"{m.group(1)}@{m.group(3)}/{m.group(2)}") if m else None
    sys.exit(1) if text is None else sys.stdout.write(text)
"""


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
        # a `gh` that answers `gh api repos/<s>/contents/?ref=<commit>` from FAKE_GH ({"<s>@<commit>": [root file names]})
        # and `gh api -H ... repos/<s>/contents/<file>?ref=<commit>` from FAKE_FILES ({"<s>@<commit>/<file>": text})
        self.bin = tempfile.TemporaryDirectory()
        gh = Path(self.bin.name) / "gh"
        gh.write_text(FAKE_GH)
        gh.chmod(0o755)

    def tearDown(self):
        self.bin.cleanup()

    def registry(self, **licences_and_corpora):
        reg = json.loads((self.r.dir / "schemas/sources.json").read_text())
        reg["licences"].update(licences_and_corpora.get("licences", {}))
        reg["corpora"].update(licences_and_corpora.get("corpora", {}))
        self.r.write("schemas/sources.json", json.dumps(reg, indent=2) + "\n")

    def gate(self, roots=None, files=None):
        self.r.commit("pr")
        env = {
            "PATH": f"{self.bin.name}{os.pathsep}{os.environ['PATH']}",
            "FAKE_GH": json.dumps(roots or {}),
            "FAKE_FILES": json.dumps(files or {}),
        }
        return self.r.gate("notices_check.py", env=env)

    def register_other(self, commit=D):
        self.registry(
            licences={"https://github.com/Owner/Other": "Apache-2.0"},
            corpora={"other": {"repo": "https://github.com/Owner/Other", "commit": commit, "roots": ["O"]}},
        )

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

    def test_a_new_pin_with_a_notice_file_must_reproduce_it_at_that_commit(self):
        self.register_other()
        rc, out = self.gate(OTHER_ROOT, OTHER_FILE)
        self.assertEqual(rc, 1, out)
        self.assertIn(f"owner/other: NOTICE at {D} is not reproduced in NOTICE", out)
        self.r.write("NOTICE", NOTICE + reproduction("Other", "other", "Owner/Other", D, "Other, by its authors.\n"))
        rc, out = self.gate(OTHER_ROOT, OTHER_FILE)
        self.assertEqual(rc, 0, out)

    def test_a_bumped_pin_needs_the_reproduction_retaken_at_the_new_commit(self):
        # the review's case: a corpus moves to a new commit and NOTICE still carries the file as it was at the old one
        reg = json.loads((self.r.dir / "schemas/sources.json").read_text())
        reg["corpora"]["apache"]["commit"] = D
        self.r.write("schemas/sources.json", json.dumps(reg, indent=2) + "\n")
        roots = {f"owner/apache@{D}": ["LICENSE", "NOTICE"]}
        files = {f"owner/apache@{D}/NOTICE": "Apache, by its authors, now with more of them.\n"}
        rc, out = self.gate(roots, files)
        self.assertEqual(rc, 1, out)
        self.assertIn(f"owner/apache: NOTICE at {D} is not reproduced in NOTICE (NOTICE has it at {C}", out)
        # re-taking it at the new commit with the old text: the heading is right, the text is not
        self.r.write("NOTICE", NOTICE.replace(C, D))
        rc, out = self.gate(roots, files)
        self.assertEqual(rc, 1, out)
        self.assertIn(f"owner/apache: the reproduction of NOTICE in NOTICE is not the file as it is at {D}", out)
        # the file as it is at the new commit: passes, and replacing the old reproduction is not taking one out
        self.r.write("NOTICE", NOTICE.replace(C, D).replace("Apache, by its authors.", "Apache, by its authors, now with more of them."))
        rc, out = self.gate(roots, files)
        self.assertEqual(rc, 0, out)
        self.assertNotIn("no longer reproduces", out)

    def test_a_reproduction_is_compared_line_for_line_not_by_its_heading_alone(self):
        self.register_other()
        self.r.write("NOTICE", NOTICE + reproduction("Other", "other", "Owner/Other", D, "Other, by somebody else.\n"))
        rc, out = self.gate(OTHER_ROOT, OTHER_FILE)
        self.assertEqual(rc, 1, out)
        self.assertIn(f"owner/other: the reproduction of NOTICE in NOTICE is not the file as it is at {D}", out)

    def test_an_edited_reproduction_is_compared_even_with_no_new_pin(self):
        self.r.write("NOTICE", NOTICE.replace("Apache, by its authors.", "Apache, by its authors (shortened)."))
        rc, out = self.gate(files={f"owner/apache@{C}/NOTICE": "Apache, by its authors.\n"})
        self.assertEqual(rc, 1, out)
        self.assertIn(f"owner/apache: the reproduction of NOTICE in NOTICE is not the file as it is at {C}", out)

    def test_an_edited_reproduction_followed_by_an_untouched_copy_fails(self):
        # the review's case: the last block under a heading matched the base, and was the only one read
        edited = NOTICE.replace("Apache, by its authors.", "Apache, by its authors (shortened).")
        self.r.write("NOTICE", edited + reproduction("Apache", "apache", "Owner/Apache", C, "Apache, by its authors.\n"))
        rc, out = self.gate(files={f"owner/apache@{C}/NOTICE": "Apache, by its authors.\n"})
        self.assertEqual(rc, 1, out)
        self.assertIn(f"owner/apache: the reproduction of NOTICE in NOTICE is not the file as it is at {C}", out)
        self.assertIn(f"owner/apache: NOTICE at {C} is reproduced 2 times in NOTICE; keep one copy", out)

    def test_an_untouched_reproduction_copied_under_its_own_heading_fails(self):
        self.r.write("NOTICE", NOTICE + reproduction("Apache", "apache", "Owner/Apache", C, "Apache, by its authors.\n"))
        rc, out = self.gate()  # both blocks are the base's text: nothing is read, and the copy alone fails
        self.assertEqual(rc, 1, out)
        self.assertIn(f"owner/apache: NOTICE at {C} is reproduced 2 times in NOTICE; keep one copy", out)

    def test_a_copy_already_on_the_base_is_reported_not_failed(self):
        self.r.git("checkout", "-q", "main")
        self.r.write("NOTICE", NOTICE + reproduction("Apache", "apache", "Owner/Apache", C, "Apache, by its authors.\n"))
        self.r.commit("an old copy")
        self.r.git("checkout", "-q", "-B", "pr")
        self.r.write(
            "NOTICE",
            NOTICE.replace("Tengoku\n", "Tengoku\nmore\n", 1)
            + reproduction("Apache", "apache", "Owner/Apache", C, "Apache, by its authors.\n"),
        )
        rc, out = self.gate()
        self.assertEqual(rc, 0, out)
        self.assertIn("already on the base, not this PR's: owner/apache: NOTICE at", out)

    def test_a_key_named_twice_in_the_registry_fails(self):
        text = json.dumps(REGISTRY, indent=2).replace(
            '"licences": {', '"licences": {\n    "https://github.com/Owner/Listed": "Apache-2.0",', 1
        )
        self.r.write("schemas/sources.json", text + "\n")
        rc, out = self.gate()
        self.assertEqual(rc, 1, out)
        self.assertIn(
            "schemas/sources.json cannot be read at the PR's head: the key 'https://github.com/Owner/Listed' appears more than once", out
        )

    def test_a_changed_reproduction_that_cannot_be_read_fails(self):
        self.r.write("NOTICE", NOTICE.replace("Apache, by its authors.", "Apache, by its authors (shortened)."))
        rc, out = self.gate()
        self.assertEqual(rc, 1, out)
        self.assertIn(f"owner/apache: NOTICE cannot be read on GitHub at {C}", out)

    def test_an_untouched_reproduction_is_not_read(self):
        self.r.write("NOTICE", NOTICE.replace("Tengoku\n", "Tengoku\nand its contributors\n", 1))
        rc, out = self.gate()  # the fake gh serves nothing: reading the reproduction would fail
        self.assertEqual(rc, 0, out)

    def test_a_new_pin_that_cannot_be_read_fails(self):
        self.registry(
            licences={"https://github.com/Owner/Gone": "Apache-2.0"},
            corpora={"gone": {"repo": "https://github.com/Owner/Gone", "commit": D, "roots": ["G"]}},
        )
        rc, out = self.gate({})
        self.assertEqual(rc, 1, out)
        self.assertIn("owner/gone cannot be read on GitHub", out)

    def test_a_corpus_not_pinned_to_a_full_commit_fails_instead_of_passing_unread(self):
        for commit in ("main", "v1.0", D[:12], ""):
            with self.subTest(commit=commit):
                self.r.git("checkout", "-q", "-B", "pr", "main")
                self.register_other(commit)
                rc, out = self.gate(OTHER_ROOT)
                self.assertEqual(rc, 1, out)
                self.assertIn(f"corpus other: commit {commit!r} is not a full 40-character commit id", out)

    def test_an_upper_case_commit_is_a_pin_and_is_read_in_lower_case(self):
        self.register_other(D.upper())
        rc, out = self.gate(OTHER_ROOT, OTHER_FILE)
        self.assertEqual(rc, 1, out)  # read at d...d: its NOTICE file is found, and is not reproduced
        self.assertIn(f"owner/other: NOTICE at {D} is not reproduced in NOTICE", out)
        self.assertNotIn("not a full 40-character commit id", out)

    def test_a_corpus_that_is_not_on_github_fails(self):
        self.registry(corpora={"elsewhere": {"repo": "https://gitlab.com/o/r", "commit": D, "roots": ["E"]}})
        rc, out = self.gate()
        self.assertEqual(rc, 1, out)
        self.assertIn("corpus elsewhere: 'https://gitlab.com/o/r' is not a GitHub repository URL", out)

    def test_an_intake_manifest_that_pins_no_commit_fails(self):
        self.r.write("data/intake/loose/manifest.jsonl", json.dumps({"source_url": "https://example.com/X.lean"}) + "\n")
        rc, out = self.gate()
        self.assertEqual(rc, 1, out)
        self.assertIn("data/intake/loose/manifest.jsonl: its first record's source_url does not name one GitHub file at a full commit", out)

    def test_deleting_a_manifest_is_not_a_manifest_that_pins_nothing(self):
        self.r.git("rm", "-q", "data/intake/listed/manifest.jsonl")
        rc, out = self.gate()
        self.assertEqual(rc, 0, out)

    def test_a_gap_already_on_the_base_is_reported_not_failed(self):
        self.r.git("checkout", "-q", "main")
        self.registry(licences={"https://github.com/Owner/Old": "MIT"})
        self.r.commit("an old gap")
        self.r.git("checkout", "-q", "-B", "pr")
        self.r.write("NOTICE", NOTICE.replace("Tengoku\n", "Tengoku\nmore\n", 1))
        rc, out = self.gate()
        self.assertEqual(rc, 0, out)
        self.assertIn("already on the base", out)

    def test_taking_a_reproduction_out_of_notice_fails_while_its_repository_is_registered(self):
        self.r.write("NOTICE", "Tengoku\n")
        rc, out = self.gate()
        self.assertEqual(rc, 1, out)
        self.assertIn("NOTICE no longer reproduces owner/apache's NOTICE", out)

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
        self.assertIn(f"owner/apache: NOTICE at {C} is not reproduced in NOTICE", out)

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
