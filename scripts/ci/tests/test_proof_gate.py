"""Exercise the stdlib proof ratchet with both CLI summary formats."""
import contextlib
import importlib.util
import io
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

spec = importlib.util.spec_from_file_location("proof_gate", Path(__file__).parents[1] / "proof_gate.py")
gate = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gate)


def verify(text, code=0):
    return gate.parse_report(subprocess.CompletedProcess(["verum", "verify"], code, text, ""))


def current(proved=0, tactics=0, assumed=0, admitted=0, failed=0, timeout=0, skipped=0, without=0):
    return (f"Summary: {proved} proved, {tactics} tactic-checked, {assumed} assumed, "
            f"{admitted} admitted, {failed} failed, {timeout} timeout, "
            f"{skipped} skipped, {without} without obligations")


class ProofGateTests(unittest.TestCase):
    def test_legacy_floor_counts_only_completed_obligations(self):
        old = verify("Summary: 5 proved, 0 failed, 0 timeout, 3 skipped")
        self.assertEqual(old.status, "clean")
        checked = verify(current(tactics=5, without=2))
        self.assertEqual((checked.proved, checked.tactics, checked.without), (0, 5, 2))
        self.assertIsNone(gate.regression(old, checked))
        for verdict in (current(tactics=4, skipped=2), current(proved=4, without=2),
                        current(tactics=5, assumed=1), current(proved=5, admitted=1)):
            with self.subTest(verdict=verdict):
                self.assertTrue(gate.regression(old, verify(verdict)))

    def test_separate_floors_do_not_substitute_procedures_for_proofs_or_vice_versa(self):
        old = verify(current(proved=2, tactics=3))
        for verdict in (current(proved=1, tactics=4), current(proved=3, tactics=2),
                        "Summary: 6 proved, 0 failed, 0 timeout, 0 skipped"):
            self.assertTrue(gate.regression(old, verify(verdict)))
        self.assertIsNone(gate.regression(old, verify(current(proved=2, tactics=4))))

    def test_bad_reports_and_process_errors_are_never_clean(self):
        valid = current(tactics=5)
        for text, code in (("", 0), ("error: compilation failed", 105), (valid[:-3], 0),
                           (valid + "\n" + valid, 0), (valid, 105), (valid, -9),
                           (current(without=4), 0), (current(tactics=1, timeout=1), 105),
                           ("Summary: 1 proved, 0 failed, 1 timeout, 0 skipped", 0)):
            with self.subTest(text=text, code=code):
                bad = verify(text, code)
                self.assertNotEqual(bad.status, "clean")
                self.assertTrue(gate.regression(verify(valid), bad))
        tinted = valid.replace("0 proved", "\x1b[32m0\x1b[0m proved")
        self.assertEqual(verify(tinted), verify(valid))

    def test_reviewed_failures_remain_visible_but_do_not_excuse_another_failure(self):
        old = verify("Summary: 2 proved, 1 failed, 0 timeout, 0 skipped", 105)
        self.assertEqual(old.status, "failures")
        self.assertTrue(gate.regression(None, verify(current(tactics=2, failed=1), 105)))
        self.assertIsNone(gate.regression(old, verify(current(tactics=2, failed=1), 105)))
        self.assertTrue(gate.regression(old, verify(current(tactics=2, failed=2), 105)))
        self.assertTrue(gate.regression(old, verify(current(tactics=2, failed=1), 1)))

    def test_missing_summary_preserves_the_source_diagnostic_but_never_excuses_a_crash(self):
        old = gate.Report("unverifiable")
        source_failure = verify("error: [ATS-V ATS-V-AP-041] VacuousContract", 105)
        self.assertIn("ATS-V-AP-041", source_failure.note)
        self.assertIsNone(gate.regression(old, source_failure))
        self.assertTrue(gate.regression(old, verify("error: interrupted", -9)))
        self.assertTrue(gate.regression(old, verify("", 0)))

    def test_timeout_never_seeds_or_weakens_existing_expectations(self):
        with tempfile.TemporaryDirectory() as tmp:
            manifest = Path(tmp, "map.tsv")
            rel = "core/math/advanced.vr"
            manifest.write_text(f"# reviewed exception\n{rel}\tclean\t5\t0\n")
            args = ["proof_gate", "--manifest", str(manifest), "--seed", "--bin", sys.executable]
            with patch.object(sys, "argv", args), patch.object(gate, "theorem_files", return_value=[rel]), \
                    patch.object(gate.subprocess, "run") as run, contextlib.redirect_stdout(io.StringIO()), \
                    contextlib.redirect_stderr(io.StringIO()) as err:
                run.return_value = subprocess.CompletedProcess([], 0, current(proved=2, tactics=3), "")
                self.assertEqual(gate.main(), 0)
                expected = manifest.read_text()
                self.assertIn("# reviewed exception\n", expected)
                self.assertEqual(gate.load_manifest(manifest)[rel], gate.Report("clean", 2, 0, 3))
                run.return_value = subprocess.CompletedProcess([], 0, current(tactics=5), "")
                self.assertEqual(gate.main(), 1)
                self.assertEqual(manifest.read_text(), expected)
                run.side_effect = subprocess.TimeoutExpired("verify", 120, output=current(tactics=6))
                self.assertEqual(gate.main(), 1)
                self.assertIn("timed out", err.getvalue())
                self.assertEqual(manifest.read_text(), expected)


if __name__ == "__main__":
    unittest.main()
