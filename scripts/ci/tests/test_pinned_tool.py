"""scripts/ci/pinned_tool.sh and pinned_tools.txt: the tools CI fetches, each at one version checked against its digest (2026-12-07: a ShellCheck
release reached the floating image of the actionlint action and failed pr-tests on every tooling PR at once). Against a fake `curl` that serves a
local archive."""

from __future__ import annotations

import hashlib
import io
import os
import re
import stat
import subprocess
import tarfile
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
SCRIPT = ROOT / "scripts" / "ci" / "pinned_tool.sh"
TABLE = ROOT / "scripts" / "ci" / "pinned_tools.txt"


def pins(text: str) -> list[list[str]]:
    return [ln.split() for ln in text.splitlines() if ln.strip() and not ln.lstrip().startswith("#")]


class Fetch(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.d = Path(self.tmp.name)
        # the archive: tool-1.0/tool, a program that says its version
        prog = b"#!/bin/sh\necho 'tool version 1.0'\n"
        buf = io.BytesIO()
        with tarfile.open(fileobj=buf, mode="w:gz") as tar:
            info = tarfile.TarInfo("tool-1.0/tool")
            info.size, info.mode = len(prog), 0o644
            tar.addfile(info, io.BytesIO(prog))
        self.archive = self.d / "served.tar.gz"
        self.archive.write_bytes(buf.getvalue())
        self.sum = hashlib.sha256(buf.getvalue()).hexdigest()
        # a fake curl: writes the served archive to the path after -o, and records the address it was asked for
        bin_ = self.d / "bin"
        bin_.mkdir()
        curl = bin_ / "curl"
        curl.write_text(
            '#!/bin/sh\nout=""; prev=""\nfor a in "$@"; do [ "$prev" = "-o" ] && out="$a"; prev="$a"; done\n'
            f'echo "$prev" >> "{self.d}/asked"\ncp "{self.archive}" "$out"\n'
        )
        curl.chmod(curl.stat().st_mode | stat.S_IEXEC)
        self.env = {**os.environ, "PATH": f"{bin_}:{os.environ['PATH']}"}
        self.out = self.d / "tools"

    def tearDown(self):
        self.tmp.cleanup()

    def run_with(self, table: str, *tools: str) -> subprocess.CompletedProcess:
        t = self.d / "table.txt"
        t.write_text(table)
        return subprocess.run(
            ["bash", str(SCRIPT), str(self.out), *tools],
            env={**self.env, "PINNED_TOOLS": str(t)},
            capture_output=True,
            text=True,
            timeout=60,
        )

    def line(self, sum_: str | None = None, url: str = "https://example.invalid/tool-1.0.tar.gz") -> str:
        return f"# a comment\ntool  1.0  {url}  {sum_ or self.sum}  tool-1.0/tool\n"

    def test_the_pinned_archive_gives_the_binary(self):
        r = self.run_with(self.line(), "tool")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(r.stdout.strip(), "tool 1.0: tool version 1.0")
        self.assertTrue(os.access(self.out / "tool", os.X_OK))
        self.assertEqual((self.d / "asked").read_text().strip(), "https://example.invalid/tool-1.0.tar.gz")

    def test_an_archive_with_another_digest_is_refused_and_nothing_is_installed(self):
        r = self.run_with(self.line(sum_="0" * 64), "tool")
        self.assertEqual(r.returncode, 1)
        self.assertIn("is not the archive pinned here", r.stderr)
        self.assertIn(self.sum, r.stderr)  # what it got, so a deliberate bump can be checked by hand
        self.assertFalse((self.out / "tool").exists())

    def test_a_binary_that_is_not_the_version_its_pin_says_is_refused(self):
        r = self.run_with(self.line().replace("tool  1.0", "tool  2.0"), "tool")
        self.assertEqual(r.returncode, 1)
        self.assertIn("the pin says 2.0, the binary says: tool version 1.0", r.stderr)
        self.assertFalse((self.out / "tool").exists())

    def test_a_tool_without_a_single_pin_is_refused(self):
        self.assertEqual(self.run_with(self.line(), "other").returncode, 2)
        self.assertEqual(self.run_with(self.line() + self.line(), "tool").returncode, 2)  # two lines for one tool: which one?
        self.assertEqual(self.run_with(self.line()).returncode, 2)  # no tool named

    def test_the_pin_is_the_line_that_starts_with_the_tool_name(self):
        # a comment that names the tool, and another tool whose name starts with this one's: neither is its pin
        table = "# tool: the one wanted\n" + self.line() + self.line().replace("tool  1.0", "tool-extra  2.0")
        r = self.run_with(table, "tool")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(r.stdout.strip(), "tool 1.0: tool version 1.0")
        # a name is a name, not a pattern: `to.l` would match tool's line
        r = self.run_with(self.line(), "to.l")
        self.assertEqual(r.returncode, 2)
        self.assertIn("not a tool name", r.stderr)

    def test_only_https(self):
        r = self.run_with(self.line(url="http://example.invalid/tool.tar.gz"), "tool")
        self.assertEqual(r.returncode, 2)
        self.assertIn("not https", r.stderr)


class Table(unittest.TestCase):
    def test_every_pin_is_one_release_of_its_project_with_its_digest(self):
        rows = pins(TABLE.read_text(encoding="utf-8"))
        self.assertEqual(sorted(r[0] for r in rows), ["actionlint", "shellcheck"])
        for row in rows:
            self.assertEqual(len(row), 5, row)
            name, version, url, sum_, member = row
            self.assertRegex(url, rf"^https://github\.com/[\w.-]+/[\w.-]+/releases/download/v{re.escape(version)}/", name)
            self.assertRegex(sum_, r"^[0-9a-f]{64}$", name)
            self.assertTrue(member.endswith(name), name)

    def test_pr_tests_lints_the_workflows_only_with_the_pinned_tools(self):
        import yaml

        wf = yaml.safe_load((ROOT / ".github" / "workflows" / "pr-tests.yml").read_text(encoding="utf-8"))
        steps = wf["jobs"]["tooling-tests"]["steps"]
        self.assertFalse([s for s in steps if "actionlint" in str(s.get("uses", ""))], "an action that builds its image when the job runs")
        run = next(s["run"] for s in steps if "actionlint" in s.get("run", ""))
        self.assertIn("pinned_tool.sh", run)
        fetch, lint = run.index("pinned_tool.sh"), run.index('tools/actionlint"')
        self.assertLess(fetch, lint)
        self.assertIn('-shellcheck="$RUNNER_TEMP/tools/shellcheck"', run[lint:])  # never a ShellCheck found on the runner's PATH


if __name__ == "__main__":
    unittest.main()
