"""Offline contract checks for GST transfer replay. No Cargo or Lean process runs."""

from copy import deepcopy
import importlib.util
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch


def load(name):
    path = Path(__file__).resolve().parents[2] / "gst" / f"{name}.py"
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


wire = load("check_replay")
with patch.dict(sys.modules, {"check_replay": wire}):
    gate = load("check_transfers")

NAMES = ("exact_membership", "compose_descents", "no_common_source",
         "connected_coherence", "issued_sender", "ordered_extensional",
         "unique_ids", "exact_for_sorted", "filter_member", "wanted_increasing",
         "strict_order", "strict_asym", "strict_order_nat", "strict_asym_nat",
         "check_exact", "quick_iff", "anchor_iff", "segmented_iff", "partition_iff",
         "check_exact_kept", "check_exact_missing_extra", "check_exact_fold",
         "quick_iff_kept", "quick_iff_forbidden",
         "quick_iff_agreement", "quick_iff_disagreement",
         "quick_iff_shared_agreement", "quick_iff_shared_disagreement",
         "merged_iff", "covered_iff", "false_row", "failed_event", "true_row", "post_iff",
         "first_retained", "scan_anchor", "scan_survival", "scan_fold", "fold_survival",
         "padded_iff", "columns_iff")

INSTANCES = {
    "strict_order_nat": "strict_order",
    "strict_asym_nat": "strict_asym",
    "check_exact_kept": "check_exact",
    "check_exact_missing_extra": "check_exact",
    "check_exact_fold": "check_exact",
    "quick_iff_kept": "quick_iff",
    "quick_iff_forbidden": "quick_iff",
    "quick_iff_agreement": "quick_iff",
    "quick_iff_disagreement": "quick_iff",
    "quick_iff_shared_agreement": "quick_iff",
    "quick_iff_shared_disagreement": "quick_iff",
}


def exports():
    pairs = {}
    for level, name in enumerate(NAMES):
        universe = {"Universe": {"Concrete": level}}
        term = {"Lam": [universe, {"Var": 0}]}
        profile = wire.PI
        if name in INSTANCES:
            profile = wire.NATIVE
            source = pairs[INSTANCES[name]]["original"]
            body = term
            if name == "check_exact_fold":
                pred, decide = {"Var": 1}, {"Var": 0}
                args = [universe] * 43
                args[36] = pred
                args[37] = {"App": [{"App": [term, pred]}, decide]}
                body = {"Var": 2}
                for argument in args:
                    body = {"App": [body, argument]}
                body = {"Lam": [universe, {"Lam": [universe, body]}]}
            if INSTANCES[name] == "quick_iff":
                body = {"Var": 0}
                shared = name.startswith("quick_iff_shared_")
                comparator = {"Var": 1} if shared else {"Var": 5}
                for i in range(70):
                    argument = comparator if i in (51, 53, 55) else universe
                    body = {"App": [body, argument]}
            app = {"App": [{"Lam": [source["statement"], body]}, source["certificate"]["term"]]}
            term = {"Let": {"value": app, "body": term}} if INSTANCES[name] == "quick_iff" else app
            if name.startswith("quick_iff_shared_"):
                term = {"Let": {"value": {"Var": 5}, "body": term}}
        pairs[name] = {}
        for index, case in enumerate(("original", "substitution")):
            statement = {"Pi": [universe, {"Universe": {"Concrete": level + index}}]}
            certificate = dict(metadata=dict(declaration=name, profile=profile),
                               term=deepcopy(term), claimed_type=deepcopy(statement))
            pairs[name][case] = dict(profile=wire.NATIVE, statement=statement,
                                     certificate=certificate)
    return pairs


def write(root, pairs):
    for name, pair in reversed(list(pairs.items())):
        (root / (name + ".json")).write_bytes(wire.encode(pair))


def answer():
    verdicts = []
    for name in NAMES:
        verdicts.extend([dict(id=name + "/original", ok=True),
                         dict(id=name + "/substitution", ok=False, error="TypeMismatch")])
    return dict(schema_version=1, verdicts=verdicts)


class TransferTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name).resolve()

    def test_private_cargo_run_and_explicit_lean_claims(self):
        target = self.root / "private target"
        native = target / "debug" / "verum-proof"
        native.parent.mkdir(parents=True)
        native.touch()
        checker = self.root / "lean checker"
        checker.touch()
        pairs = exports()
        paths = []

        def cargo(args, *, check, cwd, env, stdout):
            self.assertTrue(check)
            self.assertEqual(cwd, gate.ROOT)
            self.assertIs(stdout, sys.stderr)
            self.assertEqual(args, [
                "cargo", "test", "--locked", "-p", "verum_source_proof",
                "--test", "gst_exact_membership", "--test", "gst_descent",
                "--test", "gst_quantifiers", "--test", "gst_analysis_boundary",
                "--test", "gst_transitions", "--test", "gst_ordered",
                "--test", "gst_unique_ids", "--test", "gst_filter_member",
                "--test", "gst_increasing", "--test", "gst_bounds", "--test", "gst_quick", "--test", "gst_anchor", "--test", "gst_partition",
                "--test", "gst_instance", "--test", "gst_merged",
                "--test", "gst_first_retained", "--test", "gst_scan_anchor",
                "--test", "gst_scan_survival", "--test", "gst_padded", "--test", "gst_columns",
                "--", "--test-threads=1"])
            self.assertEqual(env["CARGO_TARGET_DIR"], str(target))
            self.assertEqual(env["VERUM_NATIVE_WORKER"], str(native))
            directory = Path(env["VERUM_GST_TRANSFERS"])
            self.assertEqual(directory.parent, target)
            self.assertEqual(list(directory.iterdir()), [])
            paths.append(directory)
            write(directory, pairs)

        def lean(args, *, timeout):
            self.assertEqual(args[0], checker)
            self.assertEqual(args[1].parent, paths[-1])
            self.assertGreater(timeout, 0)
            vectors = [dict(id=f"{name}/{case}", profile=wire.NATIVE,
                            term=judgment["certificate"]["term"], claimed_type=judgment["statement"])
                       for name, pair in pairs.items() for case, judgment in pair.items()]
            wire.same(wire.decode(args[1].read_bytes()), dict(schema_version=1, certificates=vectors),
                      "Lean battery")
            return wire.encode(answer())

        with (patch.object(subprocess, "run", side_effect=cargo) as rust,
              patch.object(subprocess, "check_output", side_effect=lean) as replay):
            result = gate.run(Path(os.path.relpath(target)), Path(os.path.relpath(checker)))
        rust.assert_called_once()
        replay.assert_called_once()
        self.assertFalse(paths[0].exists())
        self.assertEqual(result["lean"], answer())
        for name, pair in pairs.items():
            self.assertEqual(result["sha256"][name], {
                "original": gate.digest(pair["original"]["statement"]),
                "substitution": gate.digest(pair["substitution"]["statement"]),
                "term": gate.digest(pair["original"]["certificate"]["term"])})

    def test_exact_files_and_unambiguous_json(self):
        pairs = exports()
        write(self.root, pairs)
        extra = self.root / "unexpected"
        extra.touch()
        with self.assertRaisesRegex(ValueError, "file set"):
            gate.collect(self.root)
        extra.unlink()
        first = self.root / (NAMES[0] + ".json")
        first.unlink()
        with self.assertRaisesRegex(ValueError, "file set"):
            gate.collect(self.root)
        first.write_bytes(b'{"original":null,' + wire.encode(pairs[NAMES[0]])[1:])
        with self.assertRaisesRegex(ValueError, "duplicate JSON"):
            gate.collect(self.root)

    def test_substitution_must_change_the_claim(self):
        pairs = exports()
        pair = pairs["connected_coherence"]
        pair["substitution"] = deepcopy(pair["original"])
        write(self.root, pairs)
        with self.assertRaisesRegex(ValueError, "repeated statement"):
            gate.collect(self.root)

    def test_one_native_judgment_cannot_borrow_the_other_budget(self):
        pairs = exports()
        row = pairs["quick_iff"]["original"]
        row["statement"] = row["certificate"]["claimed_type"] = {
            "Universe": {"Var": "x" * (wire.ADMISSION["max_bytes"] // 2)}}
        write(self.root, pairs)
        with self.assertRaisesRegex(ValueError, "quick_iff/original: oversized native judgment"):
            gate.collect(self.root)

    def test_native_specializations_use_the_same_full_source_proof_and_type(self):
        for name, other in (("strict_order_nat", "strict_asym"), ("strict_asym_nat", "strict_order"),
                            ("check_exact_kept", "quick_iff"), ("check_exact_missing_extra", "exact_membership"),
                            ("check_exact_fold", "exact_membership"),
                            ("quick_iff_kept", "check_exact"), ("quick_iff_forbidden", "anchor_iff"),
                            ("quick_iff_agreement", "strict_order"), ("quick_iff_disagreement", "exact_membership")):
            for edit in ("term", "domain", "profile", "app", "lambda"):
                pairs = exports()
                # Tamper identically in both halves. Comparing them only to
                # one another cannot detect this change of dependency.
                for row in pairs[name].values():
                    cert = row["certificate"]
                    term = cert["term"]
                    app = (term["Let"]["value"] if "Let" in term else term)["App"]
                    if edit == "term":
                        app[1] = pairs[other]["original"]["certificate"]["term"]
                    elif edit == "domain":
                        app[0]["Lam"][0] = pairs[other]["original"]["statement"]
                    elif edit == "profile":
                        cert["metadata"]["profile"] = wire.PI
                    elif edit == "app":
                        app.append({"Var": 1})
                    else:
                        app[0]["Pi"] = app[0].pop("Lam")
                write(self.root, pairs)
                with (self.subTest(name=name, edit=edit),
                      patch.object(subprocess, "check_output") as lean,
                      self.assertRaisesRegex(ValueError, name)):
                    gate.replay("checker", self.root)
                lean.assert_not_called()

    def test_quick_binding_must_use_all_arguments_of_the_actual_proof(self):
        name = "quick_iff_forbidden"
        for edit in ("exchange", "unused", "partial"):
            pairs = exports()
            for row in pairs[name].values():
                binding = row["certificate"]["term"]["Let"]
                domain = binding["value"]["App"][0]["Lam"]
                if edit == "exchange":
                    binding["value"], binding["body"] = binding["body"], binding["value"]
                elif edit == "partial":
                    domain[1] = domain[1]["App"][0]
                else:
                    spine = domain[1]
                    for _ in range(70):
                        spine = spine["App"][0]
                    spine["Var"] = 1
            write(self.root, pairs)
            with self.subTest(edit=edit), self.assertRaisesRegex(ValueError, name):
                gate.collect(self.root)

    def test_fold_uses_the_bound_theorem_and_the_same_predicate_and_decision(self):
        name = "check_exact_fold"
        for edit in ("unused", "partial", "predicate", "decision", "filter"):
            pairs = exports()
            for row in pairs[name].values():
                inner = row["certificate"]["term"]["App"][0]["Lam"][1]["Lam"][1]["Lam"]
                spine = inner[1]
                args = []
                for _ in range(43):
                    args.insert(0, spine["App"])
                    spine = spine["App"][0]
                if edit == "unused":
                    spine["Var"] = 1
                elif edit == "partial":
                    inner[1] = inner[1]["App"][0]
                elif edit == "predicate":
                    args[36][1] = {"Var": 0}
                elif edit == "decision":
                    args[37][1]["App"][1] = {"Var": 1}
                else:
                    args[37][1]["App"][0]["App"][1] = {"Var": 0}
            write(self.root, pairs)
            with self.subTest(edit=edit), self.assertRaisesRegex(ValueError, name):
                gate.collect(self.root)

    def test_shared_equality_has_the_same_definition_and_three_correct_references(self):
        for name in ("quick_iff_shared_agreement", "quick_iff_shared_disagreement"):
            for edit in ("definition", 51, 53, 55):
                pairs = exports()
                for row in pairs[name].values():
                    binding = row["certificate"]["term"]["Let"]
                    if edit == "definition":
                        binding["value"] = {"Var": 7}
                    else:
                        spine = binding["body"]["Let"]["value"]["App"][0]["Lam"][1]
                        for _ in range(69 - edit):
                            spine = spine["App"][0]
                        spine["App"][1] = {"Var": 0}
                write(self.root, pairs)
                with self.subTest(name=name, edit=edit), self.assertRaisesRegex(ValueError, name):
                    gate.collect(self.root)

    def test_failed_cargo_run_cannot_pass_on_preexisting_files(self):
        native = self.root / "debug" / "verum-proof"
        native.parent.mkdir()
        native.touch()
        checker = self.root / "checker"
        checker.touch()
        write(self.root, exports())
        with (patch.object(subprocess, "run", side_effect=subprocess.CalledProcessError(1, "cargo")),
              patch.object(subprocess, "check_output") as lean,
              self.assertRaises(subprocess.CalledProcessError)):
            gate.run(self.root, checker)
        lean.assert_not_called()
        self.assertFalse(list(self.root.glob("gst-transfers-*")))

    def test_reject_changed_judgments_before_lean(self):
        for case in ("original", "substitution"):
            for key in ("term", "statement", "claimed_type", "metadata", "profile",
                        "duplicate_type", "duplicate_term", "extra_case"):
                pairs = exports()
                pair = pairs[NAMES[0]]
                row = pair[case]
                cert = row["certificate"]
                if key == "term":
                    cert["term"]["Lam"][1]["Var"] = False  # 0 == False in Python
                elif key == "statement":
                    row[key] = {"Var": 0}
                elif key == "claimed_type":
                    cert[key] = {"Var": 0}
                elif key == "metadata":
                    for value in pair.values():
                        value["certificate"]["metadata"]["declaration"] = NAMES[1]
                elif key == "profile":
                    row[key] = "verum-native-funext/1"
                elif key == "duplicate_type":
                    row["statement"] = cert["claimed_type"] = pairs[NAMES[1]][case]["statement"]
                elif key == "duplicate_term":
                    for value in pair.values():
                        value["certificate"]["term"] = pairs[NAMES[1]][case]["certificate"]["term"]
                else:
                    pair["another"] = row
                write(self.root, pairs)
                with (self.subTest(case=case, key=key), patch.object(subprocess, "check_output") as lean,
                      self.assertRaises(ValueError)):
                    gate.replay("checker", self.root)
                lean.assert_not_called()

    def test_missing_permuted_or_untyped_verdicts_do_not_count_as_rejections(self):
        for edit in ("missing", "permuted", "duplicate", "integer", "accepted", "FuelExhausted",
                     "UnsupportedProfile", "DomainMismatch"):
            result = answer()
            rows = result["verdicts"]
            if edit == "missing":
                rows.pop()
            elif edit == "permuted":
                rows.reverse()
            elif edit == "duplicate":
                rows[3] = rows[1]
            elif edit == "integer":
                rows[0]["ok"] = 1
            elif edit == "accepted":
                rows[1] = dict(id=rows[1]["id"], ok=True)
            else:
                rows[1]["error"] = edit
            with self.subTest(edit=edit), tempfile.TemporaryDirectory() as temp:
                write(Path(temp), exports())
                with (patch.object(subprocess, "check_output", return_value=wire.encode(result)),
                      self.assertRaisesRegex(ValueError, "Lean transfer verdicts")):
                    gate.replay("checker", Path(temp))


if __name__ == "__main__":
    unittest.main()
