"""gate_summary.py is the one job that writes to a PR, and what it quotes is text a PR author influences: data, fenced, bounded."""

from __future__ import annotations

import os
import sys
import unittest
from pathlib import Path
from unittest import mock

CI = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(CI))
os.environ.update({"GITHUB_REPOSITORY": "o/r", "GITHUB_RUN_ID": "1", "PR_NUMBER": "7", "HEAD_SHA": "abcdef012345", "PR_CLASS": "content"})
import gate_summary as gs  # noqa: E402

FAILED = [{"name": "credits", "conclusion": "failure", "databaseId": 5, "steps": [{"name": "credits", "conclusion": "failure"}]}]


class Fence(unittest.TestCase):
    def test_a_quote_cannot_close_its_fence(self):
        self.assertNotIn("```", gs.fenced("a ``` b ````` c"))
        self.assertEqual(gs.fenced("plain text"), "plain text")

    def test_a_failed_jobs_excerpt_stays_inside_one_fence(self):
        with mock.patch.object(gs, "excerpt", return_value="evil ```\n@everyone [x](https://example.com)"):
            body, failed = gs.render(FAILED)
        self.assertTrue(failed)
        self.assertEqual(body.count("```"), 2)  # one block: its opening and its closing fence


class Advisory(unittest.TestCase):
    LOG = [
        "- before the heading: not a hit",
        "### sorry / admit in this PR (advisory: the merge queue's build decides)",
        "",
        "- data/staging/a.jsonl:3 — Lib.one",
        "not a bullet",
        "- " + "x" * 400,
    ]

    def test_only_the_bulleted_lines_under_the_heading_count_and_are_bounded(self):
        hits = gs.advisory_hits(self.LOG)
        self.assertEqual(hits[0], "- data/staging/a.jsonl:3 — Lib.one")
        self.assertEqual(len(hits), 2)
        self.assertEqual(len(hits[1]), 200)
        self.assertEqual(len(gs.advisory_hits(["### sorry / admit"] + [f"- {i}" for i in range(50)])), 20)
        self.assertEqual(gs.advisory_hits(["- no heading"]), [])

    def test_log_prefixes_timestamps_and_colours_are_stripped(self):
        self.assertEqual(gs.log_lines("job\tstep\t2026-10-04T10:00:00.1234567Z \x1b[36;1m- a\x1b[0m"), ["- a"])

    def test_the_advisory_reaches_the_comment_for_both_verdicts(self):
        ok, _ = gs.render([{"name": "credits", "conclusion": "success", "databaseId": 1, "steps": []}], "### advisory text")
        self.assertTrue(ok.endswith("### advisory text"))
        with mock.patch.object(gs, "excerpt", return_value="x"):
            bad, _ = gs.render(FAILED, "### advisory text")
        self.assertTrue(bad.endswith("### advisory text"))

    def test_a_failing_advisory_job_is_not_a_failed_check(self):
        body, failed = gs.render([{"name": "sorry-advisory", "conclusion": "failure", "databaseId": 2, "steps": []}])
        self.assertFalse(failed)
        self.assertIn("all checks passed", body)

    def test_the_comment_quotes_the_hits_in_a_fence(self):
        jobs = [{"name": "sorry-advisory", "conclusion": "success", "databaseId": 3, "steps": []}]
        log = "job\tstep\t2026-10-04T10:00:00Z ### sorry / admit in this PR\njob\tstep\t2026-10-04T10:00:00Z - p.lean:1 ``` @user"
        with mock.patch.object(gs, "gh", return_value=log):
            text = gs.advisory(jobs)
        self.assertEqual(text.count("```"), 2)
        self.assertIn("p.lean:1", text)
        self.assertEqual(gs.advisory([]), "")


class FailedSteps(unittest.TestCase):
    """A job can run a check after an earlier one failed (credits, then notices): the comment names every failed step and
    gives each its own advice. Review of the first version: only the first failed step was described."""

    BOTH = [
        {
            "name": "credits",
            "conclusion": "failure",
            "databaseId": 6,
            "steps": [
                {"name": "The PR's commits, as data (the checks are main's)", "conclusion": "success"},
                {"name": "credits", "conclusion": "failure"},
                {"name": "notices", "conclusion": "failure"},
            ],
        }
    ]

    def test_every_failed_step_is_named_with_its_own_advice(self):
        with mock.patch.object(gs, "excerpt", return_value="credits said\nnotices said"):
            body, failed = gs.render(self.BOTH)
        self.assertTrue(failed)
        self.assertIn("**credits** → steps *credits*, *notices*", body)
        for step in ("credits", "notices"):
            self.assertIn(f"Checks (*{step}*): {gs.ADVICE[step][1]}.", body)
            self.assertIn(f"**What to do (*{step}*):** {gs.ADVICE[step][2]}.", body)
            self.assertIn(f"This check (*{step}*) reasons about", body)
        self.assertEqual(body.count("```"), 2)  # the job's excerpt, once

    def test_one_failed_step_reads_as_before(self):
        with mock.patch.object(gs, "excerpt", return_value="credits said"):
            body, _ = gs.render(FAILED)
        self.assertIn("**credits** → step *credits*", body)
        self.assertIn(f"Checks: {gs.ADVICE['credits'][1]}.", body)
        self.assertIn(f"**What to do:** {gs.ADVICE['credits'][2]}.", body)
        self.assertNotIn("(*credits*)", body)

    def test_a_failed_job_with_no_failed_step_is_still_described(self):
        with mock.patch.object(gs, "excerpt", return_value=""):
            body, _ = gs.render([{"name": "mystery", "conclusion": "failure", "databaseId": 7, "steps": []}])
        self.assertIn("**mystery** → step *?*", body)
        self.assertIn("Checks: see the job log.", body)


if __name__ == "__main__":
    unittest.main()
