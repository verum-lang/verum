"""Offline tests for the binding between source and native Linux evidence."""

from copy import deepcopy
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[1] / "gst")]
import check_linux_pair as pair
from test_check_gst_replay import CHECKER, identity


def digest(value):
    return pair.sha(pair.encode(value))


class DisclosedEvidence(unittest.TestCase):
    def setUp(self):
        self.query, self.report = identity()
        self.proof = self.report["judgment"]
        self.native = dict(judgment_sha256=digest(self.proof),
                           statement_sha256=digest(self.proof["statement"]))
        self.worker = Path("/candidate/bin") / pair.SOURCE

    def run_control(self):
        expected = deepcopy(self.report)
        with patch.object(pair.gate, "invoke", return_value=(0, self.report, "a" * 64)), \
                patch.object(pair.gate, "replay", return_value=self.native) as replay:
            [row] = pair.check_legacy(self.worker, CHECKER, [(self.query, expected, True)])
            replay.assert_called_once_with(self.worker.with_name(pair.NATIVE), CHECKER, self.proof)
            return pair.gate.decode(pair.encode(row))

    def test_wire_preserves_the_actual_native_input_and_term(self):
        row = self.run_control()
        self.assertEqual(row["source"], self.report["source"])
        self.assertEqual(row["request_sha256"], digest(self.query))
        self.assertEqual(row["profile"], self.query["profile"])
        [role] = row["supervised_native"]
        self.assertEqual(role, "primary")
        job = row["supervised_native"][role]
        self.assertEqual(job["judgment"], self.proof)
        self.assertEqual(job["judgment_sha256"], digest(job["judgment"]))
        self.assertEqual(job["term_sha256"], digest(self.proof["certificate"]["term"]))

    def test_different_term_with_same_statement_does_not_match_replay(self):
        changed = deepcopy(self.proof)
        changed["certificate"]["term"] = {"Var": 0}
        self.native["judgment_sha256"] = digest(changed)
        with self.assertRaisesRegex(ValueError, "native judgment mismatch"):
            self.run_control()

    def test_distinct_goal_cannot_claim_the_same_replay(self):
        self.native["statement_sha256"] = digest({"Var": 0})
        with self.assertRaisesRegex(ValueError, "native statement mismatch"):
            self.run_control()

    def test_no_native_evidence_for_an_elaboration_failure(self):
        self.report.update(status="rejected", judgment=None, native=None,
                           diagnostic={"code": "ill_typed_source"})
        with patch.object(pair.gate, "invoke", return_value=(0, self.report, "a" * 64)), \
                patch.object(pair.gate, "replay") as replay:
            [row] = pair.check_legacy(self.worker, CHECKER, [(self.query, self.report, False)])
            replay.assert_not_called()
            self.assertEqual(row["supervised_native"], {})


if __name__ == "__main__":
    unittest.main()
