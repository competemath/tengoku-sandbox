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
                                                  # file, at the commit Tengoku pins where there is one, and compares
                                                  # every reproduction in NOTICE with the file at the commit it names

A NOTICE file is reproduced "as it was at the commit Tengoku took": for a pinned repository the reproduction must name
that commit, and its text must be the file's text there. A repository these rules cannot check (a corpus that is not a
GitHub repository or not pinned to a full commit id, an intake manifest that pins no GitHub commit) is reported, not
passed over in silence.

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
SHA = re.compile(r"[0-9a-f]{40}", re.I)
INTAKE = ROOT / "data/intake"


def pin(first_line: str) -> tuple[str, str] | None:
    """The (repository, commit) an intake manifest pins: its first record's `source_url`. None for anything else."""
    try:
        url = json.loads(first_line).get("source_url") if first_line.strip() else None
    except (ValueError, AttributeError):
        return None
    m = BLOB.match(url) if isinstance(url, str) else None
    return (m.group(1).lower(), m.group(2).lower()) if m else None


def manifest_firsts(intake: Path = INTAKE) -> dict[str, str]:
    """The first line of every intake manifest under `intake`, by its path (data/intake/<library>/manifest.jsonl)."""
    out = {}
    for manifest in sorted(intake.glob("*/manifest.jsonl")):
        with manifest.open(encoding="utf-8") as f:
            out[f"data/intake/{manifest.parent.name}/manifest.jsonl"] = f.readline()
    return out


def first_lines(intake: Path = INTAKE) -> list[str]:
    """The first line of every intake manifest under `intake` (data/intake/<library>/manifest.jsonl)."""
    return list(manifest_firsts(intake).values())


def pinned(registry: dict, firsts: list[str] | None = None) -> set[tuple[str, str]]:
    """Every (repository, commit) Tengoku ships from: each corpus at its pinned commit, and each intake library at the
    commit its manifest pins (`firsts`: the manifests' first lines; every manifest under data/intake by default).
    Commits are lower case. What cannot be pinned is left out here and reported by `unchecked`."""
    out: set[tuple[str, str]] = set()
    for corpus in registry["corpora"].values():
        s, commit = slug(str(corpus.get("repo", ""))), str(corpus.get("commit", ""))
        if s and SHA.fullmatch(commit):
            out.add((s, commit.lower()))
    out |= {p for p in map(pin, first_lines() if firsts is None else firsts) if p}
    return out


def unchecked(registry: dict, manifests: dict[str, str] | None = None) -> list[str]:
    """What Tengoku ships that these rules cannot check, so that it is never passed over in silence: a corpus whose
    repository is not a GitHub repository URL or whose commit is not a full commit id, and an intake manifest whose
    first record does not name a GitHub file at a full commit (`manifests`: path -> first line; every manifest under
    data/intake by default)."""
    out = []
    for key, corpus in sorted(registry["corpora"].items()):
        repo, commit = str(corpus.get("repo", "")), str(corpus.get("commit", ""))
        if slug(repo) is None:
            out.append(f"corpus {key}: {repo!r} is not a GitHub repository URL, so its licence and NOTICE cannot be checked")
        elif not SHA.fullmatch(commit):
            out.append(f"corpus {key}: commit {commit!r} is not a full 40-character commit id, so its licence and NOTICE cannot be checked")
    for path, line in sorted((manifest_firsts() if manifests is None else manifests).items()):
        if pin(line) is None:
            out.append(
                f"{path}: its first record's source_url names no GitHub file at a full commit, so the library's licence and NOTICE cannot be checked"
            )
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


# NOTICE heads each reproduced upstream NOTICE file with this line, inside a block of separator lines (see NOTICE)
REPRODUCED = re.compile(r"https://github\.com/([\w.-]+/[\w.-]+), file (\S+) at commit ([0-9a-f]{40})", re.I)
SEPARATOR = re.compile(r"={20,}")


def reproductions(notice: str) -> dict[tuple[str, str, str], str]:
    """Each upstream NOTICE file NOTICE reproduces, keyed (repository, file name, commit) with the repository and commit in
    lower case and the file name as written (GitHub paths are case-sensitive), with its text: from the separator line
    that closes its heading block to the separator line that opens the next `NOTICE of` block."""
    lines = notice.splitlines()
    out = {}
    for i, line in enumerate(lines):
        m = REPRODUCED.fullmatch(line.strip())
        if not m:
            continue
        start = next((k for k in range(i + 1, len(lines)) if SEPARATOR.fullmatch(lines[k])), len(lines))
        end = next(
            (
                k
                for k in range(start + 1, len(lines))
                if SEPARATOR.fullmatch(lines[k]) and lines[k + 1 : k + 2] and lines[k + 1].startswith("NOTICE of ")
            ),
            len(lines),
        )
        out[(m.group(1).lower(), m.group(2), m.group(3).lower())] = "\n".join(lines[start + 1 : end])
    return out


def same_text(a: str, b: str) -> bool:
    """The same text, line for line, apart from line endings, trailing spaces and blank lines at either end."""

    def norm(t: str) -> str:
        return "\n".join(line.rstrip() for line in t.replace("\r\n", "\n").split("\n")).strip("\n")

    return norm(a) == norm(b)


def missing_notices(found: dict[tuple[str, str | None], list[str]], notice: str) -> list[str]:
    """Upstream NOTICE files (`found`: (repository, commit) -> its NOTICE file names) that NOTICE does not reproduce.
    For a pinned repository the reproduction must name the pinned commit; for one registered at no commit, any will do."""
    have = set(reproductions(notice))
    out = []
    for (s, commit), names in sorted(found.items(), key=lambda kv: (kv[0][0], kv[0][1] or "")):
        for name in names:
            at = sorted(c for r, f, c in have if r == s and f.lower() == name.lower())
            if commit is None and not at:
                out.append(f"{s}: {name} is not reproduced in NOTICE")
            elif commit is not None and commit not in at:
                elsewhere = f" (NOTICE has it at {', '.join(at)}: reproduce it as it is at {commit})" if at else ""
                out.append(f"{s}: {name} at {commit} is not reproduced in NOTICE{elsewhere}")
    return out


def altered(before: str, after: str, read: Callable[[str, str, str], str | None]) -> list[str]:
    """Each reproduction in NOTICE `after` that is new or changed since `before`, whose text is not the file's text at
    the commit it names (`read`: repository, commit, file name -> the text, None when it cannot be read)."""
    old = reproductions(before)
    out = []
    for (s, name, commit), text in sorted(reproductions(after).items()):
        if (s, name, commit) in old and same_text(old[(s, name, commit)], text):
            continue  # untouched (a block after it moves where it ends, not what it says)
        upstream_text = read(s, commit, name)
        if upstream_text is None:
            out.append(f"{s}: {name} cannot be read on GitHub at {commit}, so its reproduction in NOTICE cannot be compared")
        elif not same_text(upstream_text, text):
            out.append(f"{s}: the reproduction of {name} in NOTICE is not the file as it is at {commit}")
    return out


def gh_root(s: str, commit: str | None) -> list[str] | None:
    """The file names at the root of a repository (at `commit` when given); None when GitHub has no such repository."""
    path = f"repos/{s}/contents/" + (f"?ref={commit}" if commit else "")
    r = subprocess.run(["gh", "api", path, "--jq", ".[].name"], capture_output=True, text=True)
    return r.stdout.split() if r.returncode == 0 else None


def gh_file(s: str, commit: str, name: str) -> str | None:
    """A file at the root of a repository at `commit`, as text; None when GitHub cannot give it."""
    r = subprocess.run(
        ["gh", "api", "-H", "Accept: application/vnd.github.raw", f"repos/{s}/contents/{name}?ref={commit}"], capture_output=True, text=True
    )
    return r.stdout if r.returncode == 0 else None


def is_notice(name: str) -> bool:
    """A NOTICE file, as Apache-2.0 section 4(d) means it: NOTICE, or NOTICE.md/.txt/.rst (NOTICES or NOTICE.extra.yml are not)."""
    return re.fullmatch(r"(?i)notice(\.(md|txt|rst))?", name) is not None


def upstream(
    registry: dict, list_root: Callable[[str, str | None], list[str] | None] = gh_root, firsts: list[str] | None = None
) -> tuple[dict[tuple[str, str | None], list[str]], list[str]]:
    """The NOTICE files of every version Tengoku takes from, by (repository, commit), and the versions that could not
    be read."""
    found: dict[tuple[str, str | None], list[str]] = {}
    unreadable = []
    for s, commit in targets(registry, firsts):
        names = list_root(s, commit)
        if names is None:
            unreadable.append(f"{s}: not readable on GitHub{' at ' + commit if commit else ''}; its notices cannot be checked")
            continue
        hits = [n for n in names if is_notice(n)]
        if hits:
            found[(s, commit)] = hits
    return found, unreadable


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--upstream", action="store_true", help="also check the registered repositories' NOTICE files (needs gh)")
    args = ap.parse_args(argv)
    registry = json.loads((ROOT / "schemas/sources.json").read_text(encoding="utf-8"))
    problems = (
        unchecked(registry) + unlicensed(registry) + missing_rows(registry, (ROOT / "LICENSE-THIRD-PARTY.md").read_text(encoding="utf-8"))
    )
    warnings: list[str] = []
    if args.upstream:
        found, warnings = upstream(registry)
        notice = (ROOT / "NOTICE").read_text(encoding="utf-8")
        problems += missing_notices(found, notice) + altered("", notice, gh_file)
    for line in warnings:
        print(f"warning: {line}")
    for line in problems:
        print(line)
    print(f"{len(problems)} missing" if problems else "the notices are in step with the registry")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
