"""Offline protocol controls. The wire doubles do not perform proof admission."""

from copy import deepcopy
import importlib.util
from io import BytesIO
from pathlib import Path
import sys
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
    gate = load("check_external")

CHECKER = "a" * 64
NAME = "excludes_prior"
# Only the envelope matters in these tests. Never read a GST working tree.
RAW = "// α\npublic theorem excludes_prior(...);\n".encode()


def positive(signature=gate.fence):
    telescope, goal = signature()
    statement = gate.pi(*(b["domain"] for b in telescope), goal)
    certificate = dict(metadata=dict(declaration=NAME, profile=wire.PI),
                       claimed_type=deepcopy(statement), term={"Var": 0})
    return dict(profile=wire.PI, source=gate.binding(RAW, NAME), status="verified",
                elaborator=wire.GST_ELABORATOR, universe_bindings=[], diagnostic=None,
                telescope=telescope, conclusion=goal,
                judgment=dict(profile=wire.NATIVE, statement=statement, certificate=certificate),
                native=dict(profile=wire.NATIVE, checker=CHECKER, outcome="accepted",
                            accepted=True, diagnostic=None, limits=wire.ADMISSION, worker=None))


def check(report, mutation=None):
    with patch.object(wire, "invoke", return_value=(0, report, "digest")):
        return gate.check(None, dict(checker=CHECKER), None, NAME, RAW, gate.fence, mutation)


class ExternalTests(unittest.TestCase):
    def test_composed_type_binds_each_rule_to_its_own_head(self):
        digest = "efa696630f01bcf06e699f466b6a2b59c155dacb31890aeb9490f5e973bf6a7c"
        self.assertEqual(gate.composed_reference(), {
            "declaration": "stale_derivation", "profile": wire.NATIVE, "statement_sha256": digest,
        })
        statement = gate.stale_derivation()
        body = statement
        for _ in range(14):
            body = body["Pi"][1]
        sound, result = body["Pi"]
        self.assertEqual(result, {"Pi": [{"Universe": {"Concrete": 0}}, {"Var": 0}]})
        head = sound["Pi"][1]["Pi"][1]["Id"]
        self.assertEqual(head["lhs"], {"App": [{"Var": 5}, {"App": [{"Var": 7}, {"Var": 1}]}]})
        # At depth 16, goal has index 6. Substituting this well-scoped atom
        # for target(r) changes soundness to a claim about a fixed subject.
        head["lhs"]["App"][1] = {"Var": 6}
        with patch.object(gate, "stale_derivation", return_value=statement):
            with self.assertRaisesRegex(ValueError, "reference type mismatch"):
                gate.composed_reference()

    def test_independent_signatures_match_both_reviewed_worker_statements(self):
        # Digest the actual JSON wire order of the statement, independently
        # of the signature builder's fold, binder IDs and proof term.
        for signature, size, digest in [
            (gate.fence, 6, "c53cb3fa5d9b1eeed8ee38266f0a9fde7b66a78dbeaede33bb2d57a3eaff77fa"),
            (gate.conflict, 10, "29e81fde986089d715bf8dea4877a62d0e949cfa4caf684cf166a33bf6d8a022"),
        ]:
            telescope, body = signature()
            self.assertEqual(len(telescope), size)
            for entry in reversed(telescope):
                body = {"Pi": [entry["domain"], body]}
            self.assertEqual(wire.sha(wire.encode(body)), digest)

    def test_changed_bytes_or_swapped_files_stop_before_invocation(self):
        with (patch.object(wire, "read", return_value=b"{}"),
              patch.object(wire, "verify_pair"),
              patch.object(wire, "invoke") as invoke):
            for data in [RAW, RAW + b" ", b"", b"x" * (wire.ADMISSION["max_bytes"] + 1)]:
                with patch.object(Path, "open", return_value=BytesIO(data)):
                    with self.assertRaisesRegex(ValueError, "external source mismatch"):
                        gate.qualify(Path("unused"), None)
            invoke.assert_not_called()

    def test_matching_claim_and_telescope_cannot_change_the_reviewed_endpoint(self):
        case, _ = check(positive())
        self.assertEqual(case["status"], "verified")
        report = positive()
        # Change both copies of Path(old,fresh) to Path(old,old) and keep
        # the entire submitted Pi type consistent with the altered goal.
        goal = report["conclusion"]
        endpoints = goal["Pi"][1]["Pi"][0]["Id"]
        endpoints["rhs"] = endpoints["lhs"]
        for b in reversed(report["telescope"]):
            goal = {"Pi": [b["domain"], goal]}
        report["judgment"]["statement"] = goal
        report["judgment"]["certificate"]["claimed_type"] = deepcopy(goal)
        with self.assertRaisesRegex(ValueError, "direct report"):
            check(report)
        with self.assertRaisesRegex(ValueError, "direct report"):
            check(positive(gate.conflict))

    def test_source_span_metadata_and_direct_native_identity(self):
        report = positive()
        span = report["source"]["span"]
        self.assertEqual(span["start"], len("// α\n".encode()))
        for subject, edit in [
            (span, dict(start=0, sha256=wire.sha(RAW[:-1]))),
            (report["source"], dict(sha256="f" * 64)),
            (report["judgment"]["certificate"]["metadata"], dict(declaration="judgment_conflict")),
            (report["telescope"][1], dict(name="fresh")),
            (report, dict(elaborator="other")),
            (report["native"], dict(worker={})),
            (report["native"], dict(checker="other")),
            (report["native"], dict(accepted=False)),
        ]:
            with self.subTest(edit=edit), patch.dict(subject, edit), self.assertRaises(ValueError):
                check(report)

    def test_mutant_requires_semantic_diagnostic_inside_the_bound_declaration(self):
        report = positive()
        report.update(status="rejected", telescope=[], judgment=None, native=None, conclusion=None,
                      diagnostic=dict(stage="elaboration", code="ill_typed_source"),
                      diagnostic_span=report["source"]["span"].copy())
        mutation = ("a", "b")
        case, judgment = check(report, mutation)
        self.assertEqual(case["status"], "rejected")
        self.assertIsNone(judgment)
        for subject, edit in [
            (report["diagnostic"], dict(stage="parse")),
            (report["diagnostic"], dict(code="unsupported_source_construct")),
            (report["diagnostic_span"], dict(start=0, sha256=wire.sha(RAW[:-1]))),
            (report["diagnostic_span"], dict(sha256="f" * 64)),
            (report, dict(native=positive()["native"])),
        ]:
            with self.subTest(edit=edit), patch.dict(subject, edit), self.assertRaises(ValueError):
                check(report, mutation)


if __name__ == "__main__":
    unittest.main()
