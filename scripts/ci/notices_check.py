#!/usr/bin/env python3
"""notices_check.py <base> <head> — a PR keeps the licence notices in step with what Tengoku ships.

The rules are scripts/check_notices.py's (the same check, run by hand over the whole tree), applied to the PR's head as data:
- every repository a corpus or an intake manifest pins has its licence in schemas/sources.json `licences`;
- every library under a licence other than Apache-2.0 has its copyright row in LICENSE-THIRD-PARTY.md section 2, and its
  licence text in section 5;
- every repository the PR newly pins (a new corpus, a corpus moved to another commit, a new intake library) that has a
  NOTICE file at that commit has it reproduced in NOTICE under a heading that names that commit (asked of GitHub;
  GH_TOKEN), and no reproduction is taken out of NOTICE while its repository is still registered;
- every reproduction the PR adds or changes is the upstream file's text at the commit its heading names, each block judged
  on its own, and NOTICE reproduces each file once (one heading, one block);
- schemas/sources.json names each key once (a JSON reader keeps the last of two and drops the first unseen);
- what these rules cannot check (a corpus that is not a GitHub repository or not pinned to a full commit id, an intake
  manifest that pins no GitHub commit) fails instead of passing unread.
Only what the PR introduces fails: a gap already on the base is printed, not failed (it is not this PR's to fix). A PR
that changes none of schemas/sources.json, LICENSE-THIRD-PARTY.md, NOTICE and data/intake/*/manifest.jsonl is not read.

Regression (2026-12-05): registrations had added 46 MIT libraries with no copyright line and 19 repositories whose NOTICE
files were not reproduced, and 3 intake libraries shipped with no licence recorded, because no check compared them.
Review of the first version (2026-12-07): a bumped pin passed with a reproduction taken at the old commit, and a corpus
pinned to anything but a full commit id was skipped without a word. Review of those fixes: an edited reproduction followed
by an untouched copy under the same heading passed, because only the last block under a heading was read."""

from __future__ import annotations

import re
import sys
from pathlib import Path

from _git import blob, changed_files, fail, plain, run

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))  # scripts/, from the checkout the gate runs (main's)
import check_notices as cn  # noqa: E402

WATCHED = {"schemas/sources.json", "LICENSE-THIRD-PARTY.md", "NOTICE"}
MANIFEST = re.compile(r"data/intake/[^/]+/manifest\.jsonl")


def text(rev: str, path: str) -> str:
    b = blob(rev, path)
    return b.decode("utf-8", "replace") if b is not None else ""


def registry(rev: str) -> dict:
    """schemas/sources.json at `rev`: its `licences` and `corpora`, each checked for the shape the rules read."""
    raw = blob(rev, "schemas/sources.json")
    r = cn.strict_json(raw) if raw is not None else {}
    if not isinstance(r, dict):
        raise ValueError("not a JSON object")
    licences, corpora = r.get("licences", {}), r.get("corpora", {})
    if not isinstance(licences, dict) or not all(isinstance(v, str) for v in licences.values()):
        raise ValueError("`licences` is not an object of URL to licence")
    if not isinstance(corpora, dict) or not all(isinstance(v, dict) for v in corpora.values()):
        raise ValueError("`corpora` is not an object of objects")
    return {"licences": licences, "corpora": corpora}


def first_line(rev: str, path: str) -> str | None:
    """The first line of a file at `rev`; None when the file is not there."""
    b = blob(rev, path)
    return None if b is None else b.split(b"\n", 1)[0].decode("utf-8", "replace")


def check(base: str, head: str, list_root=cn.gh_root, read_file=cn.gh_file) -> tuple[list[str], list[str]]:
    """(the gaps this PR introduces, the gaps already on the base)."""
    changed = {p for _, p in changed_files(base, head)}
    manifests = sorted(p for p in changed if MANIFEST.fullmatch(p))
    if not manifests and not changed & WATCHED:
        return [], []
    try:
        old = registry(base)
    except ValueError:
        old = {"licences": {}, "corpora": {}}  # the base's own problem; everything at the head is judged afresh
    try:
        new = registry(head)
    except ValueError as e:
        return [f"schemas/sources.json cannot be read at the PR's head: {e}"], []
    # A PR that takes a licence away may leave a library shipping under none: then every manifest is read, not only the PR's.
    if {cn.slug(u) for u in old["licences"]} - {cn.slug(u) for u in new["licences"]} - {None}:
        listed = run("ls-tree", "-r", "--name-only", head, "--", "data/intake/").splitlines()
        manifests = sorted({*manifests, *(p for p in listed if MANIFEST.fullmatch(p))})
    # path -> first line, for the manifests that exist at each side (a manifest the PR deletes is not there at the head)
    lines = {rev: {p: line for p in manifests if (line := first_line(rev, p)) is not None} for rev in (base, head)}
    firsts = {rev: list(lines[rev].values()) for rev in (base, head)}
    third = {rev: text(rev, "LICENSE-THIRD-PARTY.md") for rev in (base, head)}
    notice = {rev: text(rev, "NOTICE") for rev in (base, head)}

    before = (
        cn.unchecked(old, lines[base]) + cn.unlicensed(old, firsts[base]) + cn.missing_rows(old, third[base]) + cn.duplicated(notice[base])
    )
    after = (
        cn.unchecked(new, lines[head]) + cn.unlicensed(new, firsts[head]) + cn.missing_rows(new, third[head]) + cn.duplicated(notice[head])
    )
    problems = [p for p in after if p not in before]
    known = [p for p in before if p in after]

    # The NOTICE files of what the PR newly pins, at the pinned commit; each must be reproduced under that commit.
    found: dict[tuple[str, str | None], list[str]] = {}
    for s, commit in sorted(cn.pinned(new, firsts[head]) - cn.pinned(old, firsts[base])):
        names = list_root(s, commit)
        if names is None:
            problems.append(f"{s} cannot be read on GitHub at {commit}, so whether it has a NOTICE file cannot be checked")
            continue
        hits = [n for n in names if cn.is_notice(n)]
        if hits:
            found[(s, commit)] = hits
    problems += cn.missing_notices(found, notice[head])
    # Every reproduction the PR adds or changes is the upstream file as it is at the commit its heading names.
    problems += cn.altered(notice[base], notice[head], read_file)

    # A reproduction taken out of NOTICE while its repository is still registered (re-taking it at another commit is not).
    registered = {cn.slug(u) for u in new["licences"]}
    kept = {(r, f.lower()) for r, f, _ in cn.reproductions(notice[head])}
    for r, f, _ in sorted(cn.reproductions(notice[base])):
        if (r, f.lower()) not in kept and r in registered:
            problems.append(f"NOTICE no longer reproduces {r}'s {f}, and {r} is still registered")
    return problems, known


def main(argv: list[str]) -> int:
    if len(argv) != 2:
        print(__doc__.split("\n", 1)[0])
        return 2
    problems, known = check(*argv)
    for line in known:
        print(plain(f"already on the base, not this PR's: {line}"))
    if problems:
        fail(
            "the licence notices are not in step with what this PR ships:\n"
            + "\n".join(f"- {p}" for p in problems)
            + "\nAdd what is missing in this PR: the licence in schemas/sources.json, the copyright row in LICENSE-THIRD-PARTY.md"
            " section 2, the upstream NOTICE file in NOTICE (docs/openchain/licence-compliance.md). By hand: python3 scripts/check_notices.py"
        )
    print("the licence notices are in step with what this PR ships")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
