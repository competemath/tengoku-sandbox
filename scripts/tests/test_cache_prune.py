"""cache.sh prune: the nightly keeps the newest five caches, and never deletes a cache that a source release names.

release.yml points a source release's cache manifest (tengoku-<v>-cache.json) at one nightly cache release. With only the newest five
kept, that cache was deleted within five nights and the release's cache with it. release.yml now adds a line kept-for=<tag> to the
cache's notes; prune leaves such a cache and does not count it. `gh` is a shim: the releases come from a file, deletions are logged.
"""

import json
import os
import subprocess
import tempfile
import unittest
from pathlib import Path

CACHE = Path(__file__).resolve().parents[1] / "cache.sh"

GH_SHIM = """#!/usr/bin/env bash
case "$1 $2" in
  "auth status") exit 0 ;;
  "release delete") echo "$3 $5" >> "$SHIM_DIR/deleted"; exit 0 ;;
esac
if [ "$1" = api ]; then
  echo "$2" >> "$SHIM_DIR/read"
  case "$2" in *"page=1") cat "$SHIM_DIR/releases" ;; *) echo "[]" ;; esac
  exit 0
fi
exit 1
"""


def cache(n: int, notes: str = "") -> dict:
    """The nth nightly cache (higher is newer), as the releases API lists it."""
    return {
        "tag_name": f"cache-202612{n:02d}T0300Z",
        "published_at": f"2026-12-{n:02d}T03:00:00Z",
        "body": f"commit={n:040x}\ntoolchain=leanprover/lean4:v4.34.0-rc2\n\nCompiled .lake/build{notes}",
    }


class Prune(unittest.TestCase):
    def prune(self, releases: list[dict], env: dict | None = None) -> tuple[list[str], list[str]]:
        """(the tags deleted, as `<tag> <repo>`; the API paths read)."""
        with tempfile.TemporaryDirectory() as d:
            bin_ = Path(d) / "bin"
            bin_.mkdir()
            for name, body in (("gh", GH_SHIM), ("zstd", "#!/usr/bin/env bash\nexit 0\n")):
                (bin_ / name).write_text(body)
                (bin_ / name).chmod(0o755)
            (Path(d) / "releases").write_text(json.dumps(releases))
            run_env = {**os.environ, "PATH": os.pathsep.join([str(bin_), os.environ["PATH"]]), "SHIM_DIR": d, "TENGOKU_REPO": "me/lib"}
            run_env.pop("TENGOKU_CACHE_KEEP", None)
            run_env.update(env or {})
            r = subprocess.run(["bash", str(CACHE), "prune"], env=run_env, capture_output=True, text=True)
            self.assertEqual(r.returncode, 0, r.stderr)
            logs = [Path(d) / "deleted", Path(d) / "read"]
            return tuple(sorted(p.read_text().splitlines()) if p.exists() else [] for p in logs)

    def test_all_but_the_newest_five_go_with_their_delta_stores(self):
        deleted, _ = self.prune([cache(n) for n in range(1, 9)] + [{"tag_name": "cache-latest", "body": ""}])
        olds = [f"cache-202612{n:02d}T0300Z" for n in (1, 2, 3)]
        self.assertEqual(deleted, sorted([f"{t} me/lib" for t in olds] + [f"lake-deltas-{t} me/lib" for t in olds]))

    def test_a_cache_a_source_release_names_is_never_deleted_and_does_not_count(self):
        releases = [cache(n, "\nkept-for=source-v2.0.0" if n in (1, 4) else "") for n in range(1, 9)]
        deleted, _ = self.prune(releases)
        # kept: 1 and 4 (named by a release); the newest five of the others: 3, 5, 6, 7, 8; deleted: 2
        self.assertEqual(deleted, ["cache-20261202T0300Z me/lib", "lake-deltas-cache-20261202T0300Z me/lib"])

    def test_an_empty_kept_for_line_keeps_nothing(self):
        deleted, _ = self.prune([cache(n, "\nkept-for=" if n == 1 else "") for n in range(1, 7)])
        self.assertIn("cache-20261201T0300Z me/lib", deleted)

    def test_the_caches_pruned_are_the_publishing_repositorys_not_the_ones_it_seeds_from(self):
        deleted, read = self.prune([cache(n) for n in range(1, 7)], {"TENGOKU_CACHE_SOURCE": "other/lib"})
        self.assertTrue(read and all(p.startswith("repos/me/lib/releases") for p in read), read)
        self.assertEqual(deleted, ["cache-20261201T0300Z me/lib", "lake-deltas-cache-20261201T0300Z me/lib"])

    def test_fewer_than_five_caches_delete_nothing(self):
        deleted, _ = self.prune([cache(n) for n in range(1, 4)])
        self.assertEqual(deleted, [])


if __name__ == "__main__":
    unittest.main()
