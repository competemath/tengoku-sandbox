#!/usr/bin/env python3
"""notices_check.py <base> <head> — a PR keeps the licence notices in step with what Tengoku ships.

The rules are scripts/check_notices.py's (the same check, run by hand over the whole tree), applied to the PR's head as data:
- every repository a corpus or an intake manifest pins has its licence in schemas/sources.json `licences`;
- every library under a licence other than Apache-2.0 has its copyright row in LICENSE-THIRD-PARTY.md section 2, and its
  licence text in section 5;
- every repository the PR newly pins (a new corpus, a corpus moved to another commit, a new intake library) that has a
  NOTICE file at that commit has it reproduced in NOTICE (asked of GitHub; GH_TOKEN), and no reproduction is taken out
  of NOTICE while its repository is still registered.
Only what the PR introduces fails: a gap already on the base is printed, not failed (it is not this PR's to fix). A PR
that changes none of schemas/sources.json, LICENSE-THIRD-PARTY.md, NOTICE and data/intake/*/manifest.jsonl is not read.

Regression (2026-12-05): registrations had added 46 MIT libraries with no copyright line and 19 repositories whose NOTICE
files were not reproduced, and 3 intake libraries shipped with no licence recorded, because no check compared them."""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

from _git import blob, changed_files, fail, plain, run

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))  # scripts/, from the checkout the gate runs (main's)
import check_notices as cn  # noqa: E402

WATCHED = {"schemas/sources.json", "LICENSE-THIRD-PARTY.md", "NOTICE"}
MANIFEST = re.compile(r"data/intake/[^/]+/manifest\.jsonl")
# The line NOTICE heads each reproduced upstream NOTICE file with (see NOTICE)
REPRODUCED = re.compile(r"^https://github\.com/([\w.-]+/[\w.-]+), file (\S+) at commit ([0-9a-f]{40})$", re.M | re.I)


def text(rev: str, path: str) -> str:
    b = blob(rev, path)
    return b.decode("utf-8", "replace") if b is not None else ""


def registry(rev: str) -> dict:
    """schemas/sources.json at `rev`: its `licences` and `corpora`, each checked for the shape the rules read."""
    raw = blob(rev, "schemas/sources.json")
    r = json.loads(raw) if raw is not None else {}
    if not isinstance(r, dict):
        raise ValueError("not a JSON object")
    licences, corpora = r.get("licences", {}), r.get("corpora", {})
    if not isinstance(licences, dict) or not all(isinstance(v, str) for v in licences.values()):
        raise ValueError("`licences` is not an object of URL to licence")
    if not isinstance(corpora, dict) or not all(isinstance(v, dict) for v in corpora.values()):
        raise ValueError("`corpora` is not an object of objects")
    return {"licences": licences, "corpora": corpora}


def first_line(rev: str, path: str) -> str:
    b = blob(rev, path)
    return b.split(b"\n", 1)[0].decode("utf-8", "replace") if b else ""


def check(base: str, head: str, list_root=cn.gh_root) -> tuple[list[str], list[str]]:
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
    firsts = {rev: [first_line(rev, p) for p in manifests] for rev in (base, head)}
    third = {rev: text(rev, "LICENSE-THIRD-PARTY.md") for rev in (base, head)}
    notice = {rev: text(rev, "NOTICE") for rev in (base, head)}

    before = cn.unlicensed(old, firsts[base]) + cn.missing_rows(old, third[base])
    after = cn.unlicensed(new, firsts[head]) + cn.missing_rows(new, third[head])
    problems = [p for p in after if p not in before]
    known = [p for p in before if p in after]

    # The NOTICE files of what the PR newly pins, at the pinned commit.
    found: dict[str, list[str]] = {}
    for s, commit in sorted(cn.pinned(new, firsts[head]) - cn.pinned(old, firsts[base])):
        names = list_root(s, commit)
        if names is None:
            problems.append(f"{s} cannot be read on GitHub at {commit}, so whether it has a NOTICE file cannot be checked")
            continue
        hits = [n for n in names if cn.is_notice(n)]
        if hits:
            found[s] = hits
    problems += cn.missing_notices(found, notice[head])

    # A reproduction taken out of NOTICE while its repository is still registered.
    registered = {cn.slug(u) for u in new["licences"]}
    kept = {m.group(0).lower() for m in REPRODUCED.finditer(notice[head])}
    for m in REPRODUCED.finditer(notice[base]):
        if m.group(0).lower() not in kept and m.group(1).lower() in registered:
            problems.append(f"NOTICE no longer reproduces {m.group(1)}'s {m.group(2)}, and {m.group(1).lower()} is still registered")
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
