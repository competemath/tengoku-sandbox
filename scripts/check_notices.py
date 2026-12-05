#!/usr/bin/env python3
"""The licence notices are in step with the source registry.

Every repository Tengoku ships from (a corpus, or an intake library) needs its licence in schemas/sources.json
`licences`. Every library registered there under a licence other than Apache-2.0 needs a row in LICENSE-THIRD-PARTY.md
section 2 (its copyright line) and its licence text in section 5. Every registered repository that ships a NOTICE file
needs that file reproduced in NOTICE (Apache-2.0 section 4(d)). Nothing else kept these in step: on 2026-12-05, 46 MIT
copyright lines and 19 upstream NOTICE files were found missing, because registrations had added libraries under a
licence that was already listed, and 3 intake libraries had shipped with no licence recorded at all.

    python3 scripts/check_notices.py              # data/intake and the registry against LICENSE-THIRD-PARTY.md; no network
    python3 scripts/check_notices.py --upstream   # also asks GitHub (`gh`) which registered repositories have a NOTICE
                                                  # file, at the corpus's pinned commit where there is one

Exit status 1, with what is missing, when anything is.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path
from typing import Callable

ROOT = Path(__file__).resolve().parent.parent
# The heading in LICENSE-THIRD-PARTY.md section 5 that holds each licence's text.
TEXTS = {"MIT": "### MIT", "BSD-3-Clause": "### BSD 3-Clause"}
GITHUB = re.compile(r"^https://github\.com/([\w.-]+/[\w.-]+?)(?:\.git)?/?$", re.I)


def slug(url: str) -> str | None:
    """`owner/repo`, lower case, for a repository URL; None for anything else (a file or a site)."""
    m = GITHUB.match(url.strip())
    return m.group(1).lower() if m else None


def section(text: str, number: int) -> str:
    """Section `number` of LICENSE-THIRD-PARTY.md: from its `## <number>.` heading to the next `## ` heading."""
    m = re.search(rf"^## {number}\..*?(?=^## |\Z)", text, re.M | re.S)
    return m.group(0) if m else ""


def missing_rows(registry: dict, third_party: str) -> list[str]:
    """Libraries under a licence other than Apache-2.0 with no row in section 2, or whose licence has no text in section 5."""
    rows, texts = section(third_party, 2).lower(), section(third_party, 5)
    out = []
    for url, licence in sorted(registry["licences"].items()):
        s = slug(url)
        if licence == "Apache-2.0" or s is None:
            continue
        if f"[{s}](" not in rows:
            out.append(f"{licence} library {url} has no row in LICENSE-THIRD-PARTY.md section 2")
        if TEXTS.get(licence, "\0") not in texts:
            out.append(f"{licence} ({url}) has no licence text in LICENSE-THIRD-PARTY.md section 5")
    return out


BLOB = re.compile(r"^https://github\.com/([\w.-]+/[\w.-]+)/blob/([0-9a-f]{40})/", re.I)
INTAKE = ROOT / "data/intake"


def pin(first_line: str) -> tuple[str, str] | None:
    """The (repository, commit) an intake manifest pins: its first record's `source_url`. None for anything else."""
    try:
        url = json.loads(first_line).get("source_url") if first_line.strip() else None
    except (ValueError, AttributeError):
        return None
    m = BLOB.match(url) if isinstance(url, str) else None
    return (m.group(1).lower(), m.group(2).lower()) if m else None


def first_lines(intake: Path = INTAKE) -> list[str]:
    """The first line of every intake manifest under `intake` (data/intake/<library>/manifest.jsonl)."""
    out = []
    for manifest in sorted(intake.glob("*/manifest.jsonl")):
        with manifest.open(encoding="utf-8") as f:
            out.append(f.readline())
    return out


def pinned(registry: dict, firsts: list[str] | None = None) -> set[tuple[str, str]]:
    """Every (repository, commit) Tengoku ships from: each corpus at its pinned commit, and each intake library at the
    commit its manifest pins (`firsts`: the manifests' first lines; every manifest under data/intake by default)."""
    out: set[tuple[str, str]] = set()
    for corpus in registry["corpora"].values():
        s = slug(str(corpus.get("repo", "")))
        if s and re.fullmatch(r"[0-9a-f]{40}", str(corpus.get("commit", ""))):
            out.add((s, corpus["commit"]))
    out |= {p for p in map(pin, first_lines() if firsts is None else firsts) if p}
    return out


def targets(registry: dict, firsts: list[str] | None = None) -> list[tuple[str, str | None]]:
    """What to read upstream: every pinned (repository, commit), and any other registered repository at its default
    branch (commit None)."""
    pins = pinned(registry, firsts)
    seen = {s for s, _ in pins}
    rest = {s for s in map(slug, registry["licences"]) if s and s not in seen}
    return sorted(pins) + [(s, None) for s in sorted(rest)]


def unlicensed(registry: dict, firsts: list[str] | None = None) -> list[str]:
    """Repositories Tengoku ships from, at a pinned commit, that have no licence in schemas/sources.json."""
    known = {slug(url) for url in registry["licences"]}
    shipped = sorted({s for s, _ in pinned(registry, firsts) if s not in known})
    return [f"{s} is shipped but has no licence in schemas/sources.json `licences`" for s in shipped]


def missing_notices(found: dict[str, list[str]], notice: str) -> list[str]:
    """Upstream NOTICE files (`found`: repository -> its NOTICE file names) that NOTICE does not reproduce."""
    have = notice.lower()
    return [
        f"{s}: {name} is not reproduced in NOTICE"
        for s, names in sorted(found.items())
        for name in names
        if f"https://github.com/{s}, file {name.lower()} at commit" not in have
    ]


def gh_root(s: str, commit: str | None) -> list[str] | None:
    """The file names at the root of a repository (at `commit` when given); None when GitHub has no such repository."""
    path = f"repos/{s}/contents/" + (f"?ref={commit}" if commit else "")
    r = subprocess.run(["gh", "api", path, "--jq", ".[].name"], capture_output=True, text=True)
    return r.stdout.split() if r.returncode == 0 else None


def is_notice(name: str) -> bool:
    """A NOTICE file, as Apache-2.0 section 4(d) means it: NOTICE, or NOTICE.md/.txt/.rst (NOTICES or NOTICE.extra.yml are not)."""
    return re.fullmatch(r"(?i)notice(\.(md|txt|rst))?", name) is not None


def upstream(
    registry: dict, list_root: Callable[[str, str | None], list[str] | None] = gh_root, firsts: list[str] | None = None
) -> tuple[dict[str, list[str]], list[str]]:
    """The NOTICE files of every version Tengoku takes from, by repository, and the versions that could not be read."""
    found: dict[str, list[str]] = {}
    unreadable = []
    for s, commit in targets(registry, firsts):
        names = list_root(s, commit)
        if names is None:
            unreadable.append(f"{s}: not readable on GitHub{' at ' + commit if commit else ''}; its notices cannot be checked")
            continue
        for n in names:
            if is_notice(n) and n not in found.setdefault(s, []):
                found[s].append(n)
    return {s: names for s, names in found.items() if names}, unreadable


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--upstream", action="store_true", help="also check the registered repositories' NOTICE files (needs gh)")
    args = ap.parse_args(argv)
    registry = json.loads((ROOT / "schemas/sources.json").read_text(encoding="utf-8"))
    problems = unlicensed(registry) + missing_rows(registry, (ROOT / "LICENSE-THIRD-PARTY.md").read_text(encoding="utf-8"))
    warnings: list[str] = []
    if args.upstream:
        found, warnings = upstream(registry)
        problems += missing_notices(found, (ROOT / "NOTICE").read_text(encoding="utf-8"))
    for line in warnings:
        print(f"warning: {line}")
    for line in problems:
        print(line)
    print(f"{len(problems)} missing" if problems else "the notices are in step with the registry")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
