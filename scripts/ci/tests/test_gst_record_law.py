"""Failure-path tests for record replay. Real judgments run through check_record_law.py."""

import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

with (
    patch.dict(sys.modules),
    patch.object(sys, "path", [str(Path(__file__).resolve().parents[2] / "gst"), *sys.path]),
):
    import check_record_law as gate


class RecordLawChecks(unittest.TestCase):
    def test_changed_export_fails_before_projection(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder)
            (path / "quick_iff_event.json").write_bytes(b"{}")
            with self.assertRaisesRegex(ValueError, "unreviewed export"):
                gate.inputs(path)

    def test_changed_public_goal_fails_before_packing(self):
        with (
            patch.object(gate, "compose", return_value=({}, {})),
            patch.object(gate, "share") as pack,
            self.assertRaisesRegex(ValueError, "full target changed"),
        ):
            list(gate.judgments({}, "record_law"))
        pack.assert_not_called()

    def test_mutation_must_change_the_statement(self):
        target = {"Universe": {"Concrete": 0}}
        with (
            patch.dict(gate.GOALS, record_read=gate.sha(gate.encode(target))),
            patch.object(gate, "compose", return_value=(target, {})),
            self.assertRaisesRegex(ValueError, "repeated target"),
        ):
            list(gate.judgments({}, "record_read"))

    def test_incomplete_or_inconclusive_external_result_does_not_qualify(self):
        payload = {"statement": {}, "certificate": {"term": {}}}
        judgments = [("original", payload), ("omit-guard", payload)]
        original = {"id": "original", "ok": True}
        mismatch = {"id": "omit-guard", "ok": False, "error": "TypeMismatch"}
        for verdicts in (
            [original],
            [original, dict(mismatch, error="ResourceExhausted")],
            [mismatch, original],
            [original, {"id": "omit-guard", "ok": True}],
        ):
            reply = gate.encode({"schema_version": 1, "verdicts": verdicts})
            with (
                self.subTest(verdicts=verdicts),
                patch.dict(gate.GOALS, {"record_read": ""}, clear=True),
                patch.object(gate, "inputs", return_value={}),
                patch.object(gate, "judgments", return_value=judgments),
                patch.object(gate, "replay", return_value={}),
                patch.object(gate.subprocess, "check_output", return_value=reply),
                self.assertRaisesRegex(ValueError, "Lean verdicts"),
            ):
                gate.verify(None, Path(__file__), Path(__file__))
