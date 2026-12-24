#!/usr/bin/env python3
"""Offline controls for a versioned release's main CI prerequisite."""

import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import check_release_commit as gate

SHA = "1" * 40
REPO = "verum-lang/verum"
RUN = dict(head_sha=SHA, repository={"full_name": REPO}, head_branch="main",
           event="push", status="completed", conclusion="success", id=42, run_number=9)


class CommitTests(unittest.TestCase):
    def test_success_requires_workflow_for_the_exact_commit(self):
        reply = json.dumps(dict(total_count=1, workflow_runs=[RUN]))
        with patch.object(gate, "output", side_effect=[SHA, "", SHA, reply]) as invoke:
            gate.check(REPO, "v1.0.0")
            self.assertEqual(invoke.call_args_list[1].args[-1], "refs/tags/v1.0.0")
            self.assertEqual(invoke.call_args_list[2].args[-1], "FETCH_HEAD^{commit}")
            self.assertEqual(invoke.call_args.args, ("gh", "api",
                f"repos/{REPO}/actions/workflows/ci.yml/runs?event=push&branch=main&head_sha={SHA}&per_page=100"))

    def test_moved_tag_and_development_snapshot_fail_before_ci_lookup(self):
        with patch.object(gate, "output", side_effect=[SHA, "", "2" * 40]) as invoke:
            with self.assertRaises(ValueError):
                gate.check(REPO, "dev")
            invoke.assert_not_called()
            with self.assertRaisesRegex(ValueError, "no longer"):
                gate.check(REPO, "v1.0.0-rc.1")
            self.assertEqual(invoke.call_count, 3)

    def test_empty_or_incomplete_history_is_not_success(self):
        for runs in ([], [RUN]):
            with self.assertRaises(ValueError):
                gate.require_ci(dict(total_count=2, workflow_runs=runs), REPO, SHA)

    def test_an_older_success_cannot_mask_an_unqualified_run(self):
        for change in (dict(head_sha="2" * 40), dict(repository={"full_name": "other/project"}),
                       dict(head_branch="next"), dict(event="pull_request"), dict(conclusion="failure"),
                       dict(conclusion="cancelled"), dict(status="in_progress"), dict(conclusion=None)):
            newer = dict(RUN, id=43, run_number=10, **change)
            for runs in ([RUN, newer], [newer, RUN]):
                with self.subTest(change=change), self.assertRaises(ValueError):
                    gate.require_ci(dict(total_count=len(runs), workflow_runs=runs), REPO, SHA)


if __name__ == "__main__":
    unittest.main()
