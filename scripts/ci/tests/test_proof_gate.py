"""Exercise the stdlib proof ratchet with both CLI summary formats."""
import contextlib
import copy
import hashlib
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
with patch.object(sys, "path", [str(Path(spec.origin).parent), *sys.path]):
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

    def test_open_obligations_cannot_replace_a_controlled_counterexample(self):
        original = math_gate.check_evidence(self.data, self.original, self.required)
        self.data.update(tactic_checked=0, failed=1)
        summary = verify(current(proved=1, failed=1, without=1), 105)
        for state in ("inconclusive", "interrupted"):
            self.data["results"][1].update(status=state, diagnostic="goal still open")
            with self.subTest(state=state), self.assertRaisesRegex(ValueError, "unsupported evidence"):
                math_gate.check_evidence(self.data, summary, self.required, original,
                                         ("theorem bounds", "counterexample"))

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


class StrictProofGateTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.binary = self.root / "verum"
        self.binary.write_bytes(b"fixture")
        self.source = self.root / "core" / "law.vr"
        self.source.parent.mkdir()
        self.source.write_text("// theorem ignored\npublic theorem law() ensures 1 < 2 proof by auto;\n")
        self.manifest = self.root / "expected.tsv"
        self.manifest.write_text("core/law.vr\tunverifiable\t0\t0\n")
        self.output = self.root / "report.json"

    def gate_run(self, callback, *flags):
        args = ["proof_gate", "--bin", str(self.binary), "--manifest", str(self.manifest),
                "--output", str(self.output), *flags]
        self.stdout = io.StringIO()
        with patch.object(gate, "ROOT", str(self.root)), patch.object(sys, "argv", args), \
                patch.object(gate.subprocess, "run", side_effect=callback), \
                contextlib.redirect_stdout(self.stdout), contextlib.redirect_stderr(io.StringIO()):
            return gate.main()

    @staticmethod
    def clean(cmd, **_):
        if "--export" in cmd:
            Path(cmd[-1]).write_text(json.dumps({
                "total_functions": 1, "proved": 0, "tactic_checked": 1, "no_obligations": 0,
                "timeout": 0, "failed": 0, "skipped": 0, "assumed": 0, "admitted": 0,
                "results": [{"function": "theorem law", "status": "tactic_checked"}],
            }))
        return subprocess.CompletedProcess(cmd, 0, current(tactics=1), "")

    def test_release_tracks_real_names_and_input_identities(self):
        self.assertEqual(self.gate_run(self.clean, "--strict"), 0)
        report = json.loads(self.output.read_text())
        self.assertTrue(report["complete"] and report["accepted"])
        self.assertEqual(report["verum_sha256"], hashlib.sha256(self.binary.read_bytes()).hexdigest())
        row, = report["results"]
        self.assertEqual(report["schema"], 2)
        self.assertIs(row["accepted"], True)
        self.assertEqual(row["sha256"], hashlib.sha256(self.source.read_bytes()).hexdigest())
        self.assertEqual(row["goals"], {"theorem law": "tactic_checked"})
        self.manifest.write_text("core/law.vr\tclean\t2\t0\n")
        self.assertEqual(self.gate_run(self.clean, "--strict"), 1)
        self.assertEqual(self.manifest.read_text(), "core/law.vr\tclean\t2\t0\n")
        rejected = json.loads(self.output.read_text())
        self.assertIs(rejected["accepted"], False)
        row, = rejected["results"]
        self.assertEqual(row["status"], "clean")
        self.assertIs(row["accepted"], False)
        self.assertTrue(row["problems"])
        self.assertIn("strict acceptance 0/1, verifier runs 1, missing files 0, clean verifier summaries 1",
                      self.stdout.getvalue())

    def test_strict_verdict_does_not_leak_between_files(self):
        sibling = self.source.with_name("sibling.vr")
        sibling.write_text(self.source.read_text().replace("theorem law(", "theorem other("))
        self.assertEqual(self.gate_run(self.clean, "--strict"), 1)
        report = json.loads(self.output.read_text())
        self.assertIs(report["accepted"], False)
        self.assertEqual([(r["path"], r["status"], r["accepted"]) for r in report["results"]],
                         [("core/law.vr", "clean", True), ("core/sibling.vr", "clean", False)])
        self.assertIn("strict acceptance 1/2, verifier runs 2, missing files 0, clean verifier summaries 2",
                      self.stdout.getvalue())

    def test_one_proof_does_not_cover_another_theorem_or_disappeared_files(self):
        self.source.write_text('const label = "theorem ignored"; /* theorem hidden */\n'
                               'pub lemma second() ensures 1 < 2 proof by auto; ' + self.source.read_text())
        (self.source.parent / "empty.vr").write_text("// no theorems\n")
        with self.manifest.open("a") as out:
            out.write("core/gone.vr\tclean\t1\t0\ncore/empty.vr\tclean\t1\t0\n")
        self.assertEqual(self.gate_run(self.clean, "--strict"), 1)
        report = json.loads(self.output.read_text())
        self.assertFalse(report["complete"] or report["accepted"])
        empty, gone, law = report["results"]
        self.assertEqual(law["status"], "clean")
        for row in (empty, gone, law):
            self.assertIs(row["accepted"], False)
        self.assertIn("strict acceptance 0/3, verifier runs 2, missing files 1", self.stdout.getvalue())
        self.assertIn("no longer theorem-bearing", empty["problems"][0])
        self.assertIn("source is missing", gone["problems"][0])
        self.assertEqual(law["goals"], {"theorem law": "tactic_checked", "lemma second": None})
        self.assertIn("missing verification result for lemma second", law["problems"])

    def test_strict_rejects_known_failures_skips_and_missing_exports(self):
        for text, code in [("error: compiler rejected it", 105), ("interrupted", -9),
                           (current(tactics=1, failed=1), 105), (current(tactics=1, skipped=1), 0),
                           (current(proved=1, assumed=1), 0), (current(tactics=1, admitted=1), 0),
                           (current(tactics=1, timeout=1), 105), (current(tactics=1), 0)]:
            with self.subTest(text=text):
                def reply(cmd, **_):
                    return subprocess.CompletedProcess(cmd, code, text, "")
                self.assertEqual(self.gate_run(reply, "--strict"), 1)
                self.assertTrue(json.loads(self.output.read_text())["results"][0]["problems"])
        self.assertEqual(self.gate_run(lambda *a, **k: subprocess.CompletedProcess(
            [], 105, "error: compiler rejected it", "")), 0)

    def test_valid_open_goals_keep_their_names_and_do_not_pass(self):
        outcomes = {"theorem law": "inconclusive", "op": "failed", "helper": "interrupted"}

        def reply(cmd, **_):
            Path(cmd[-1]).write_text(json.dumps({
                "total_functions": 3, "proved": 0, "tactic_checked": 0, "no_obligations": 0,
                "failed": 3, "timeout": 0, "skipped": 0, "assumed": 0, "admitted": 0,
                "results": [{"function": name, "status": value, "diagnostic": "unproved"}
                            for name, value in outcomes.items()],
            }))
            return subprocess.CompletedProcess(cmd, 105, current(failed=3), "")

        self.assertEqual(self.gate_run(reply, "--strict"), 1)
        report = json.loads(self.output.read_text())
        self.assertTrue(report["complete"])
        self.assertFalse(report["accepted"])
        row, = report["results"]
        self.assertEqual(row["goals"], outcomes)
        self.assertEqual(row["failed"], 3)
        self.assertEqual(row["failure_breakdown"], report["failure_breakdown"])
        self.assertEqual(row["failure_breakdown"],
                         {"failed": 1, "interrupted": 1, "inconclusive": 1, "unclassified": 0})
        self.assertNotIn("invalid verifier export", str(row["problems"]))
        outcomes["op"] = "unexpected"
        self.assertEqual(self.gate_run(reply, "--strict"), 1)
        report = json.loads(self.output.read_text())
        self.assertIn("invalid verifier export", str(report["results"][0]["problems"]))
        self.assertEqual(report["failure_breakdown"]["unclassified"], 3)
        self.assertFalse(report["complete"])

    def test_explicit_skips_timeouts_and_assumptions_remain_named(self):
        statuses = {"theorem law": "assumed", "axiom zero": "admitted", "foo": "timeout", "bar": "skipped"}

        def reply(cmd, **_):
            Path(cmd[-1]).write_text(json.dumps({
                "total_functions": 4, "proved": 0, "tactic_checked": 0, "no_obligations": 0,
                "failed": 0, "timeout": 1, "skipped": 1, "assumed": 1, "admitted": 1,
                "results": [{"function": k, "status": v} for k, v in statuses.items()],
            }))
            return subprocess.CompletedProcess(cmd, 105, current(timeout=1, skipped=1, assumed=1, admitted=1), "")

        self.assertEqual(self.gate_run(reply, "--strict"), 1)
        row, = json.loads(self.output.read_text())["results"]
        self.assertEqual(row["goals"], statuses)
        self.assertNotIn("invalid verifier export", str(row["problems"]))

    def test_contract_only_manifest_requires_qualified_method_evidence(self):
        self.source.write_text("""
            type Reader is { count: Int };
            implement Reader {
                public fn depth(&self) -> Int{>= 0} ensures result == self.count { self.count }
            }
            fn depth() -> Int { 1 }
        """)
        self.manifest.write_text("core/law.vr\tclean\t1\t0\n")

        def export(label, state="proved"):
            def reply(cmd, **_):
                unverified = state == "no_obligations"
                Path(cmd[-1]).write_text(json.dumps({
                    "total_functions": 2, "proved": 2 - unverified, "tactic_checked": 0,
                    "no_obligations": int(unverified), "timeout": 0, "failed": 0, "skipped": 0,
                    "assumed": 0, "admitted": 0,
                    "results": [{"function": label, "status": state},
                                {"function": "unrelated", "status": "proved"}],
                }))
                return subprocess.CompletedProcess(
                    cmd, 0, current(proved=2 - unverified, without=int(unverified)), "")
            return reply

        expected = "method Reader.depth"
        self.assertEqual(self.gate_run(export(expected), "--strict"), 0)
        for label, state in [("depth", "proved"), ("method Another.depth", "proved"),
                             (expected, "no_obligations")]:
            with self.subTest(label=label, state=state):
                self.assertEqual(self.gate_run(export(label, state), "--strict"), 1)
                report = json.loads(self.output.read_text())
                self.assertFalse(report["complete"])
                row, = report["results"]
                self.assertEqual(row["source_goals"], [expected])
                self.assertIn(expected, " ".join(row["problems"]))

    def test_inventory_covers_explicit_contracts_and_excludes_locals_and_literal_text(self):
        src = """
            /* implement Fake { fn missing() ensures false; } */
            fn show() -> Text { "fn bad() requires false" }
            fn normal(x: Int) -> Int { x }
            fn bounded_arg(x: Int{>= 0}) -> Int { x }
            fn record(x: { x: Int }) -> { x: Int } { x }
            fn nested_args(x: Map<Int, Int{> 0}>) -> Int { 0 }
            fn tuple_args(x: (Int, Int{> 0})) -> Int { 0 }
            fn destructure(Point { x, y }: Point) -> Int { x }
            @inline
            fn nested() { fn nested_example() ensures false; }
            fn typed<F: fn(Int)->Int>(f: F) -> Int{it > 0} { f(1) }
            fn delegated() requires true { }
            fn bounded() -> Int where ensures result >= 0 { 1 }
            fn from_literal() -> Int contract#"ensures result >= 0" { 2 }
            type Read<T> is protocol { fn count(&self) -> Int{>= 0}; };
            implement<T: Eq> Read<T> for Reader<T> {
                public(in core.x) fn count(&self) -> Int{>= 0} { 1 }
            }
            axiom promised() -> Bool ensures result;
        """
        expected = {"typed", "delegated", "bounded", "bounded_arg", "nested_args", "tuple_args",
                    "from_literal", "method protocol Read.count",
                    "method Read<T> for Reader<T>.count", "axiom promised"}
        self.assertCountEqual(gate.contract_goals(src), expected)
        self.source.write_text(src)
        self.manifest.write_text("")
        self.assertEqual(self.gate_run(self.clean, "--strict"), 1)
        row, = json.loads(self.output.read_text())["results"]
        self.assertCountEqual(row["source_goals"], expected)

    def test_local_alias_chains_are_order_independent_and_stay_local(self):
        src = """
            fn identity(x: Count) -> Int { x }
            fn limit() -> Maybe<Count> { Maybe.None }
            fn imported(x: other.Count) -> other.Size { x }
            fn same_name(Count: Int) -> Int { Count }
            fn zero() -> Unrelated { 0 }
            type Count is Size;
            type Size is (Positive);
            type Positive is Int where |n| n >= 1;
            type Unrelated is Cycle;
            type Cycle is Unrelated;
        """
        self.assertCountEqual(gate.contract_goals(src), ["identity", "limit"])

    def test_inventory_mode_is_not_release_evidence(self):
        (self.source.parent / "contracts.vr").write_text("fn check() ensures true;")
        (self.source.parent / "assumption.vr").write_text("axiom spec() -> Bool ensures result;")
        self.binary.unlink()
        self.assertEqual(self.gate_run(AssertionError("must not run a verifier"), "--inventory"), 0)
        report = json.loads(self.output.read_text())
        self.assertNotIn("accepted", report)
        self.assertEqual(report["kind"], "declaration-inventory")
        self.assertEqual(report["counts"], {"laws": 1, "functions": 1, "methods": 0, "axioms": 1})
        self.assertEqual((report["source_files"], report["strict_targets"]), (3, 2))
        self.assertFalse(report["files"][0]["strict_target"])
        self.assertEqual(self.gate_run(self.clean, "--inventory", "--strict"), 2)
        self.assertEqual(self.gate_run(self.clean, "--inventory", "--seed"), 2)

    def test_checked_assumption_label_cannot_count_as_a_proof(self):
        self.source.write_text("axiom assumed() -> Bool ensures result;")
        def mislabeled(cmd, **kwargs):
            reply = self.clean(cmd, **kwargs)
            path = Path(cmd[-1])
            path.write_text(path.read_text().replace("theorem law", "axiom assumed"))
            return reply
        self.assertEqual(self.gate_run(mislabeled, "--strict"), 1)
        row, = json.loads(self.output.read_text())["results"]
        self.assertIn("axiom assumed is an assumption", " ".join(row["problems"]))

    def test_moved_file_retains_its_manifest_floor(self):
        reviewed = gate.load_manifest(gate.DEFAULT_MANIFEST)
        self.assertNotIn("core/math/random.vr", reviewed)
        rel = "core/random/deterministic.vr"
        self.assertTrue((Path(gate.ROOT) / rel).is_file())
        self.assertIn(rel, reviewed)
        self.assertGreaterEqual(reviewed[rel].completed, 13)
        self.assertIn("core/verify/kernel_v0/context.vr", reviewed)
        self.assertGreaterEqual(reviewed["core/verify/kernel_v0/context.vr"].completed, 5)
        self.assertIn("core/math/autodiff.vr", reviewed)
        self.assertGreaterEqual(reviewed["core/math/autodiff.vr"].proved, 18)
        for path, row in reviewed.items():
            self.assertEqual(row.status, "clean", f"{path} must remain clean")
            self.assertEqual(row.failed, 0, f"{path} must have zero failures")
            self.assertIsNotNone(row.tactics, f"{path} must carry separate proved/tactic floors")

    def test_reject_changed_inputs_and_seed_without_publishing(self):
        def change_source(cmd, **kwargs):
            self.source.write_text("// changed")
            return self.clean(cmd, **kwargs)
        self.assertEqual(self.gate_run(self.clean, "--strict", "--seed"), 2)
        self.assertEqual(self.gate_run(change_source, "--strict"), 2)
        self.assertFalse(self.output.exists())


if __name__ == "__main__":
    unittest.main()
