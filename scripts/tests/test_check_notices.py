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


class StrictJson(unittest.TestCase):
    """strict_json: json.loads keeps the last of two equal keys without a word; this refuses them, at any depth."""

    def test_a_key_named_twice_is_refused_at_any_depth(self):
        for text in ('{"a": 1, "a": 2}', '{"x": {"a": 1, "a": 1}}', '[{"a": 1}, {"b": 1, "b": 2}]'):
            with self.subTest(text):
                with self.assertRaises(cn.DuplicateKey):
                    cn.strict_json(text)
        self.assertTrue(issubclass(cn.DuplicateKey, ValueError))  # every caller that handles bad JSON handles this too

    def test_anything_else_reads_as_json_loads_reads_it(self):
        for text in ('{"a": 1, "b": {"a": 2}}', "[1, 2]", '"s"', '[{"a": 1}, {"a": 2}]', b'{"a": [1]}'):
            self.assertEqual(cn.strict_json(text), json.loads(text))

    def test_the_repository_registry_names_each_key_once(self):
        cn.strict_json((ROOT / "schemas/sources.json").read_text(encoding="utf-8"))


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
        self.assertEqual(found, {("owner/apache", "c" * 40): ["NOTICE"]})
        self.assertEqual(len(unreadable), 1)

    def test_a_notice_is_found_only_by_its_reproduction_header(self):
        found = {("owner/apache", "c" * 40): ["NOTICE"], ("owner/other", None): ["NOTICE.md"]}
        notice = "NOTICE of apache (registry key apache)\nhttps://github.com/Owner/Apache, file NOTICE at commit " + "c" * 40
        self.assertEqual(cn.missing_notices(found, notice), ["owner/other: NOTICE.md is not reproduced in NOTICE"])

    def test_a_pinned_repository_needs_its_reproduction_at_the_pinned_commit(self):
        # review of the first version: the heading was matched up to "at commit", so a reproduction at an old commit passed
        notice = "https://github.com/Owner/Apache, file notice at commit " + "c" * 40
        self.assertEqual(cn.missing_notices({("owner/apache", "c" * 40): ["NOTICE"]}, notice), [])  # the file name in any case
        self.assertEqual(
            cn.missing_notices({("owner/apache", "d" * 40): ["NOTICE"]}, notice),
            [
                f"owner/apache: NOTICE at {'d' * 40} is not reproduced in NOTICE (NOTICE has it at {'c' * 40}: reproduce it as it is at {'d' * 40})"
            ],
        )
        self.assertEqual(
            cn.missing_notices({("owner/apache", "d" * 40): ["NOTICE"]}, "Tengoku\n"),
            [f"owner/apache: NOTICE at {'d' * 40} is not reproduced in NOTICE"],
        )

    def test_only_notice_files_count(self):
        found, _ = cn.upstream(
            {"licences": {"https://github.com/o/r": "MIT"}, "corpora": {}},
            lambda s, c: ["NOTICE.md", "NOTICES", "notice", "NOTICEBOARD.lean", "NOTICE.extra.yml", "LICENSE"],
            [],
        )
        self.assertEqual(found, {("o/r", None): ["NOTICE.md", "notice"]})

    def test_a_manifest_that_is_not_a_pin_is_ignored(self):
        good = json.dumps({"source_url": "https://github.com/O/R/blob/" + "a" * 40 + "/X.lean"})
        self.assertEqual(cn.pin(good), ("o/r", "a" * 40))
        for bad in (
            "",
            "[1]",
            "{",
            json.dumps({"source_url": 5}),
            json.dumps({"source_url": "https://github.com/o/r?x/blob/" + "a" * 40 + "/X"}),
            good[:-1] + ', "source_url": "https://github.com/o/other/blob/' + "b" * 40 + '/X.lean"}',  # two source_urls: which one?
        ):
            self.assertIsNone(cn.pin(bad), bad)

    def test_a_corpus_without_a_full_commit_is_not_a_pin(self):
        registry = {"licences": {}, "corpora": {"x": {"repo": "https://github.com/o/r", "commit": "main", "roots": ["X"]}}}
        self.assertEqual(cn.pinned(registry, []), set())

    def test_an_upper_case_commit_is_a_pin_in_lower_case(self):
        registry = {"licences": {}, "corpora": {"x": {"repo": "https://github.com/o/r", "commit": "C" * 40, "roots": ["X"]}}}
        self.assertEqual(cn.pinned(registry, []), {("o/r", "c" * 40)})


SEP = "=" * 80


def block(repo: str, commit: str, body: str, file: str = "NOTICE") -> str:
    return f"{SEP}\nNOTICE of x (registry key x)\nhttps://github.com/{repo}, file {file} at commit {commit}\nReproduced unchanged.\n{SEP}\n\n{body}\n"


class Reproductions(unittest.TestCase):
    """NOTICE's reproductions, read back: the heading's (repository, file, commit) and the text under it."""

    NOTICE = (
        "Tengoku\n\nintro\n\n"
        + block("O/A", "a" * 40, "A\n=\n\nby A, with a heading of its own")
        + block("o/b", "b" * 40, "B", "NOTICE.md")
    )

    def test_each_reproduction_is_read_with_its_text(self):
        got = cn.reproductions(self.NOTICE)
        self.assertEqual(set(got), {("o/a", "NOTICE", "a" * 40), ("o/b", "NOTICE.md", "b" * 40)})
        self.assertEqual(got[("o/a", "NOTICE", "a" * 40)].strip(), "A\n=\n\nby A, with a heading of its own")  # its own "=" line stays
        self.assertEqual(got[("o/b", "NOTICE.md", "b" * 40)].strip(), "B")  # the last one runs to the end of the file

    def test_a_heading_with_no_text_under_it_reads_as_empty(self):
        self.assertEqual(cn.reproductions("https://github.com/o/a, file NOTICE at commit " + "a" * 40), {("o/a", "NOTICE", "a" * 40): ""})

    def test_line_endings_trailing_spaces_and_blank_edges_do_not_count(self):
        self.assertTrue(cn.same_text("\n\nA  \r\nB\n\n", "A\nB"))
        self.assertFalse(cn.same_text("A\nB", "A\n\nB"))
        self.assertFalse(cn.same_text("A", "a"))

    def test_only_new_or_changed_reproductions_are_read_and_each_is_compared(self):
        read = []

        def fetch(s, commit, name):
            read.append((s, commit, name))
            return {"o/a": "A\n=\n\nby A, with a heading of its own\n", "o/b": "B, as upstream has it"}.get(s)

        self.assertEqual(cn.altered(self.NOTICE, self.NOTICE, fetch), [])
        self.assertEqual(read, [])  # nothing changed, nothing read
        self.assertEqual(
            cn.altered("", self.NOTICE, fetch), [f"o/b: the reproduction of NOTICE.md in NOTICE is not the file as it is at {'b' * 40}"]
        )
        self.assertEqual(sorted(read), [("o/a", "a" * 40, "NOTICE"), ("o/b", "b" * 40, "NOTICE.md")])  # the name as written

    def test_an_edited_block_is_compared_even_when_an_untouched_copy_follows_under_its_heading(self):
        # the review's case: edit a reproduction, then append the original under the same heading; the last block used to
        # be the only one read, and it matched the base, so the edited one reached NOTICE unread
        before = "Tengoku\n\n" + block("o/a", "a" * 40, "A, by its authors")
        after = "Tengoku\n\n" + block("o/a", "a" * 40, "A, by its authors\nand one line more") + block("o/a", "a" * 40, "A, by its authors")
        read = []

        def fetch(s, commit, name):
            read.append(s)
            return "A, by its authors\n"

        self.assertEqual(
            cn.altered(before, after, fetch), [f"o/a: the reproduction of NOTICE in NOTICE is not the file as it is at {'a' * 40}"]
        )
        self.assertEqual(read, ["o/a"])  # read once, though two blocks name it
        self.assertEqual(cn.duplicated(after), [f"o/a: NOTICE at {'a' * 40} is reproduced 2 times in NOTICE; keep one copy"])
        self.assertEqual(len(cn.reproduction_blocks(after)), 2)
        two_edits = block("o/a", "a" * 40, "A, edited") + block("o/a", "a" * 40, "A, edited again")
        read.clear()
        self.assertEqual(len(cn.altered("", two_edits, fetch)), 1)  # one finding per heading, not one per block
        self.assertEqual(read, ["o/a"])  # and one request to GitHub

    def test_one_block_per_heading_is_not_a_duplicate(self):
        self.assertEqual(cn.duplicated(self.NOTICE), [])
        self.assertEqual(cn.duplicated(block("o/a", "a" * 40, "A") + block("o/a", "b" * 40, "A")), [])  # two commits, two headings
        self.assertEqual(cn.duplicated((ROOT / "NOTICE").read_text(encoding="utf-8")), [])

    def test_a_reproduction_that_cannot_be_read_is_reported(self):
        self.assertEqual(
            cn.altered("", block("o/a", "a" * 40, "A"), lambda *a: None),
            [f"o/a: NOTICE cannot be read on GitHub at {'a' * 40}, so its reproduction in NOTICE cannot be compared"],
        )

    def test_every_reproduction_in_the_repository_is_headed_at_a_pinned_commit(self):
        registry = json.loads((ROOT / "schemas/sources.json").read_text(encoding="utf-8"))
        pins = cn.pinned(registry)
        for s, _name, commit in cn.reproductions((ROOT / "NOTICE").read_text(encoding="utf-8")):
            pinned_at = {c for r, c in pins if r == s}
            if pinned_at:  # a repository registered at no commit yet may be reproduced at any
                self.assertIn(commit, pinned_at, s)


class Unchecked(unittest.TestCase):
    """What the rules cannot check is reported, never passed over: the review of the first version found a corpus pinned
    to anything but a full commit id left out of the licence and NOTICE checks without a word."""

    def corpus(self, repo, commit):
        return {"licences": {}, "corpora": {"x": {"repo": repo, "commit": commit, "roots": ["X"]}}}

    def test_a_corpus_not_pinned_to_a_full_commit_is_reported(self):
        for commit in ("main", "v1.0", "c" * 12, "", "g" * 40):
            with self.subTest(commit=commit):
                self.assertEqual(
                    cn.unchecked(self.corpus("https://github.com/o/r", commit), {}),
                    [f"corpus x: commit {commit!r} is not a full 40-character commit id, so its licence and NOTICE cannot be checked"],
                )

    def test_a_full_commit_in_either_case_is_not(self):
        for commit in ("c" * 40, "C" * 40):
            self.assertEqual(cn.unchecked(self.corpus("https://github.com/o/r", commit), {}), [])

    def test_a_corpus_that_is_not_a_github_repository_is_reported(self):
        self.assertEqual(
            cn.unchecked(self.corpus("https://gitlab.com/o/r", "c" * 40), {}),
            ["corpus x: 'https://gitlab.com/o/r' is not a GitHub repository URL, so its licence and NOTICE cannot be checked"],
        )

    def test_an_intake_manifest_that_pins_nothing_is_reported_by_its_path(self):
        good = json.dumps({"source_url": "https://github.com/O/R/blob/" + "a" * 40 + "/X.lean"})
        manifests = {"data/intake/good/manifest.jsonl": good, "data/intake/bad/manifest.jsonl": "", "data/intake/odd/manifest.jsonl": "{"}
        self.assertEqual(
            cn.unchecked({"licences": {}, "corpora": {}}, manifests),
            [
                f"data/intake/{lib}/manifest.jsonl: its first record's source_url does not name one GitHub file at a full commit, so the library's licence and NOTICE cannot be checked"
                for lib in ("bad", "odd")
            ],
        )

    def test_manifests_are_found_by_their_path(self):
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / "lib").mkdir()
            (Path(tmp) / "lib/manifest.jsonl").write_text("first\nsecond\n", encoding="utf-8")
            self.assertEqual(cn.manifest_firsts(Path(tmp)), {"data/intake/lib/manifest.jsonl": "first\n"})
            self.assertEqual(cn.first_lines(Path(tmp)), ["first\n"])

    def test_the_repository_itself_has_nothing_unchecked(self):
        registry = json.loads((ROOT / "schemas/sources.json").read_text(encoding="utf-8"))
        self.assertEqual(cn.unchecked(registry), [])


class GitHub(unittest.TestCase):
    """gh_root and gh_file: what they ask `gh` for, and None when it cannot answer."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.log = Path(tmp.name) / "asked"
        gh = Path(tmp.name) / "gh"
        # answers for o/r only; records every call
        gh.write_text(
            "#!/bin/sh\n"
            f'echo "$*" >> "{self.log}"\n'
            'case "$*" in *repos/o/r/contents/NOTICE*) printf "the text\\n";; *repos/o/r/contents/*) printf "LICENSE\\nNOTICE\\n";; *) exit 1;; esac\n'
        )
        gh.chmod(0o755)
        path = mock.patch.dict("os.environ", {"PATH": f"{tmp.name}:{__import__('os').environ['PATH']}"})
        path.start()
        self.addCleanup(path.stop)

    def test_the_root_is_listed_at_the_commit_and_a_missing_repository_is_none(self):
        self.assertEqual(cn.gh_root("o/r", "c" * 40), ["LICENSE", "NOTICE"])
        self.assertEqual(cn.gh_root("o/r", None), ["LICENSE", "NOTICE"])
        self.assertIsNone(cn.gh_root("o/gone", "c" * 40))
        asked = self.log.read_text().splitlines()
        self.assertIn("api repos/o/r/contents/?ref=" + "c" * 40 + " --jq .[].name", asked)
        self.assertIn("api repos/o/r/contents/ --jq .[].name", asked)

    def test_a_file_is_read_raw_at_the_commit_and_a_missing_one_is_none(self):
        self.assertEqual(cn.gh_file("o/r", "c" * 40, "NOTICE"), "the text\n")
        self.assertIsNone(cn.gh_file("o/gone", "c" * 40, "NOTICE"))
        self.assertIn(
            "api -H Accept: application/vnd.github.raw repos/o/r/contents/NOTICE?ref=" + "c" * 40, self.log.read_text().splitlines()
        )


class Command(unittest.TestCase):
    """main(): what `python3 scripts/check_notices.py [--upstream]` prints and returns."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        (self.root / "schemas").mkdir()
        (self.root / "LICENSE-THIRD-PARTY.md").write_text(THIRD_PARTY, encoding="utf-8")
        (self.root / "NOTICE").write_text("Tengoku\n", encoding="utf-8")
        self.addCleanup(self.tmp.cleanup)

    def run_main(self, registry, argv, upstream=None, files=None):
        (self.root / "schemas/sources.json").write_text(json.dumps(registry), encoding="utf-8")
        with mock.patch.object(cn, "ROOT", self.root), mock.patch.object(cn, "manifest_firsts", lambda *a, **k: {}):
            with mock.patch.object(cn, "upstream", upstream or (lambda registry: ({}, []))):
                with mock.patch.object(cn, "gh_file", lambda s, commit, name: (files or {}).get((s, commit, name))):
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
        rc, out = self.run_main(
            listed, ["--upstream"], lambda registry: ({("owner/listed", None): ["NOTICE"]}, ["owner/gone: not readable"])
        )
        self.assertEqual(rc, 1, out)
        self.assertIn("warning: owner/gone: not readable", out)
        self.assertIn("owner/listed: NOTICE is not reproduced in NOTICE", out)

    def test_upstream_compares_every_reproduction_with_the_file_at_its_commit(self):
        listed = {"licences": {"https://github.com/owner/listed": "MIT"}, "corpora": {}}
        (self.root / "NOTICE").write_text("Tengoku\n\n" + block("Owner/Listed", "c" * 40, "Listed, by A"), encoding="utf-8")
        found = {("owner/listed", None): ["NOTICE"]}
        rc, out = self.run_main(
            listed, ["--upstream"], lambda registry: (found, []), {("owner/listed", "c" * 40, "NOTICE"): "Listed, by A\n"}
        )
        self.assertEqual(rc, 0, out)
        rc, out = self.run_main(
            listed, ["--upstream"], lambda registry: (found, []), {("owner/listed", "c" * 40, "NOTICE"): "Listed, by B\n"}
        )
        self.assertEqual(rc, 1, out)
        self.assertIn(f"owner/listed: the reproduction of NOTICE in NOTICE is not the file as it is at {'c' * 40}", out)

    def test_what_cannot_be_checked_fails_the_command(self):
        loose = {"licences": {}, "corpora": {"x": {"repo": "https://github.com/o/r", "commit": "main", "roots": ["X"]}}}
        rc, out = self.run_main(loose, [])
        self.assertEqual(rc, 1, out)
        self.assertIn("corpus x: commit 'main' is not a full 40-character commit id", out)

    def test_a_key_named_twice_in_the_registry_fails_the_command(self):
        (self.root / "schemas/sources.json").write_text(
            '{"licences": {"https://github.com/owner/listed": "MIT", "https://github.com/owner/listed": "Apache-2.0"}, "corpora": {}}',
            encoding="utf-8",
        )
        with mock.patch.object(cn, "ROOT", self.root), contextlib.redirect_stdout(io.StringIO()) as out:
            rc = cn.main([])
        self.assertEqual(rc, 1, out.getvalue())
        self.assertIn(
            "schemas/sources.json cannot be read: the key 'https://github.com/owner/listed' appears more than once", out.getvalue()
        )

    def test_a_heading_reproduced_twice_fails_the_command_without_the_network(self):
        listed = {"licences": {"https://github.com/owner/listed": "MIT"}, "corpora": {}}
        twice = block("Owner/Listed", "c" * 40, "Listed, by A")
        (self.root / "NOTICE").write_text("Tengoku\n\n" + twice + twice, encoding="utf-8")
        rc, out = self.run_main(listed, [])
        self.assertEqual(rc, 1, out)
        self.assertIn(f"owner/listed: NOTICE at {'c' * 40} is reproduced 2 times in NOTICE; keep one copy", out)

    def test_the_command_passes_on_the_repository(self):
        done = subprocess.run([sys.executable, str(ROOT / "scripts/check_notices.py")], capture_output=True, text=True, check=False)
        self.assertEqual(done.returncode, 0, done.stdout + done.stderr)


if __name__ == "__main__":
    unittest.main()
