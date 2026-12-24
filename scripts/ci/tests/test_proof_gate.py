"""Exercise the stdlib proof ratchet with both CLI summary formats."""
import contextlib
import copy
import importlib.util
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

spec = importlib.util.spec_from_file_location("proof_gate", Path(__file__).parents[1] / "proof_gate.py")
gate = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gate)
math_spec = importlib.util.spec_from_file_location("math_gate", Path(spec.origin).with_name("check_math_obligations.py"))
math_gate = importlib.util.module_from_spec(math_spec)
with patch.dict(sys.modules, {"proof_gate": gate}):
    math_spec.loader.exec_module(math_gate)


def verify(text, code=0):
    return gate.parse_report(subprocess.CompletedProcess(["verum", "verify"], code, text, ""))


def current(proved=0, tactics=0, assumed=0, admitted=0, failed=0, timeout=0, skipped=0, without=0):
    return (f"Summary: {proved} proved, {tactics} tactic-checked, {assumed} assumed, "
            f"{admitted} admitted, {failed} failed, {timeout} timeout, "
            f"{skipped} skipped, {without} without obligations")


class MathEvidenceTests(unittest.TestCase):
    def setUp(self):
        self.required = {"proved": ("safe",), "tactic_checked": ("theorem bounds",)}
        self.data = {
            "total_functions": 3, "proved": 1, "failed": 0, "tactic_checked": 1,
            "no_obligations": 1, "timeout": 0, "skipped": 0, "admitted": 0, "assumed": 0,
            "results": [
                {"function": "safe", "status": "proved"},
                {"function": "theorem bounds", "status": "tactic_checked"},
                {"function": "other", "status": "no_obligations"},
            ],
        }
        self.original = verify(current(proved=1, tactics=1, without=1))

    def test_same_totals_cannot_hide_a_change_of_obligation_or_evidence(self):
        def validate(data):
            return math_gate.check_evidence(data, self.original, self.required)

        baseline = validate(self.data)
        self.data["results"].reverse()
        self.assertEqual(validate(self.data), baseline)
        for name in ("missing", "other", ""):
            data = copy.deepcopy(self.data)
            data["results"][1]["function"] = name
            with self.subTest(name=name), self.assertRaises(ValueError):
                validate(data)
        self.data["results"][1]["status"] = "proved"
        self.data["results"][0]["status"] = "tactic_checked"
        with self.assertRaises(ValueError):
            validate(self.data)

    def test_mutation_requires_its_own_counterexample_and_unchanged_siblings(self):
        original = math_gate.check_evidence(self.data, self.original, self.required)
        self.data.update(tactic_checked=0, failed=1)
        prefix = "unproved goal: counterexample in signed 64-bit source arithmetic"
        self.data["results"][1].update(status="failed", counterexample=f"{prefix} (y = -1, x = 0)")
        report = verify(current(proved=1, failed=1, without=1), 105)

        def validate(data):
            return math_gate.check_evidence(data, report, self.required, original,
                                            ("theorem bounds", "counterexample"))
        self.assertEqual(validate(self.data)["theorem bounds"], "failed")
        for model in ("no counterexample available", "Counterexample: x = 0", f"{prefix} ()",
                      f"{prefix} (x = unknown)", f"{prefix} (x = 0, x = 1)",
                      f"{prefix} (x = 9223372036854775808)", f"{prefix} (x = 1, )"):
            self.data["results"][1]["counterexample"] = model
            with self.subTest(model=model), self.assertRaises(ValueError):
                validate(self.data)
        self.data["results"][1]["counterexample"] = f"{prefix} (x = 42, y = -9223372036854775808)"
        self.assertEqual(validate(self.data)["theorem bounds"], "failed")
        for index, change in [(0, {"counterexample": "counterexample"}), (1, {"status": "inconclusive"}),
                              (1, {"diagnostic": "inconclusive"}),
                              (1, {"counterexample": None}), (2, {"function": "substitute"})]:
            data = copy.deepcopy(self.data)
            data["results"][index].update(change)
            with self.subTest(change=change), self.assertRaises(ValueError):
                validate(data)
        for field, value in [("total_functions", 4), ("no_obligations", 2), ("failed", True)]:
            with self.subTest(field=field), self.assertRaises(ValueError):
                validate({**self.data, field: value})
        with self.assertRaises(ValueError):
            validate({**self.data, "results": self.data["results"][:-1]})

    def test_body_mutation_needs_bindings_and_a_division_failure_in_the_same_model(self):
        original = math_gate.check_evidence(self.data, self.original, self.required)
        self.data.update(proved=0, failed=1)
        report = verify(current(tactics=1, failed=1, without=1), 105)
        violation = "Violates: divisor is non-zero (division by zero)"

        def validate(model):
            self.data["results"][0].update(status="failed", counterexample=model)
            return math_gate.check_evidence(self.data, report, self.required, original,
                                            ("safe", "division by zero"))

        for bindings in ("  interval = 0\n  layers = 3", "  layers = 4\n  interval = 0", "  group = 1"):
            model = f"Counterexample:\n{bindings}\n\n{violation}\n"
            self.assertEqual(validate(model)["safe"], "failed")
        for model in ("division by zero", violation, f"Counterexample:\n\n{violation}",
                      f"Counterexample:\n  group = unknown\n\n{violation}",
                      "Counterexample:\n  interval = 0\n\nViolates: integer overflow",
                      "Counterexample:\n  interval = 0\n\nHint: check for division by zero"):
            with self.subTest(model=model), self.assertRaises(ValueError):
                validate(model)

    def test_failed_run_preserves_its_exact_input_and_never_reuses_a_report(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            relative = Path("core/math/advanced.vr")
            source = root / relative
            source.parent.mkdir(parents=True)
            source.write_bytes((Path(gate.ROOT) / relative).read_bytes())
            record = root / "advanced-original"
            proc = subprocess.CompletedProcess(["verum"], 1, "", "verification interrupted")
            with patch.object(math_gate.subprocess, "run", return_value=proc) as run:
                with self.assertRaises(SystemExit):
                    math_gate.verify("verum", root, relative, record=record)
                self.assertEqual(run.call_args.args[0][-1], record / "report.json")
                self.assertEqual((record / relative.name).read_bytes(), source.read_bytes())
                process = json.loads((record / "process.json").read_text(encoding="utf-8"))
                self.assertEqual((process["returncode"], process["stderr"]), (1, proc.stderr))
                with self.assertRaises(FileExistsError):
                    math_gate.verify("verum", root, relative, record=record)
                run.assert_called_once()

    def test_timeout_is_preserved_but_never_accepted_as_a_counterexample(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            relative = Path("core/math/advanced.vr")
            record = root / "advanced-mutation"
            timeout = subprocess.TimeoutExpired(["verum"], 120, output=b"partial\xe2", stderr=b"timed out")
            with patch.object(math_gate.subprocess, "run", side_effect=timeout):
                with self.assertRaisesRegex(SystemExit, "verify exceeded 120s"):
                    math_gate.verify("verum", Path(gate.ROOT), relative, self.required,
                                     ("record_segments", "division by zero"), record=record)
            process = json.loads((record / "process.json").read_text(encoding="utf-8"))
            self.assertIsNone(process["returncode"])
            self.assertEqual(process["timeout_seconds"], 120)
            self.assertEqual(process["stdout"], "partial\ufffd")
            self.assertEqual(process["stderr"], "timed out")

    def test_every_reviewed_theorem_has_a_mutation(self):
        self.assertEqual(math_gate.CASES.keys(), math_gate.REQUIRED.keys())
        for module, required in math_gate.REQUIRED.items():
            targets = {case[0] for case in math_gate.CASES[module]}
            self.assertLessEqual(set(required["tactic_checked"]), targets)
            self.assertLessEqual(targets, set(required["tactic_checked"] + required["proved"]))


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
