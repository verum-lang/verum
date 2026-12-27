"""Projection protocol tests using synthetic reports only, with no checkout or worker."""

from copy import deepcopy
import importlib.util
from pathlib import Path
import sys
import unittest
from unittest.mock import call, patch


def load(name):
    path = Path(__file__).resolve().parents[2] / "gst" / f"{name}.py"
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


wire = load("check_replay")
with patch.dict(sys.modules, {"check_replay": wire}):
    external = load("check_external")
    with patch.dict(sys.modules, {"check_external": external}):
        gate = load("check_projection")

RAW = ("// λ\npublic theorem projection_nonidentifiable("
       "same: Path<View>(observe(a), observe(b)))\n"
       "proof { join(carry(same, left), right); };\n").encode()
PAIR = wire.CANDIDATES["T6611"]


def source_report(raw, site=None):
    report = dict(profile=wire.PI, source=gate.binding(raw, gate.NAME),
                  elaborator=PAIR["elaborator"], universe_bindings=[], diagnostic=None,
                  telescope=[], conclusion=None, judgment=None, native=None)
    if site:
        marker = (site + "(").encode()
        start = raw.index(marker)
        return dict(report, status="rejected",
                    diagnostic=dict(stage="elaboration", code="ill_typed_source",
                                    message="DomainMismatch"),
                    diagnostic_span=dict(start=start, end=start + len(marker), sha256=wire.sha(marker)))
    telescope, conclusion = gate.signature()
    certificate = dict(metadata=dict(declaration=gate.NAME, profile=wire.PI),
                       term={"Var": 0}, claimed_type=gate.closed())
    judgment = dict(profile=wire.NATIVE, statement=gate.closed(), certificate=certificate)
    native = dict(profile=wire.NATIVE, checker=PAIR["checker"], accepted=True, outcome="accepted",
                  diagnostic=None, limits=wire.ADMISSION, worker=None)
    return dict(report, status="verified", telescope=telescope, conclusion=conclusion,
                judgment=judgment, native=native)


class ProjectionTests(unittest.TestCase):
    def test_complete_type_and_roles_under_the_second_agreement(self):
        closed = gate.closed()
        self.assertEqual(wire.sha(wire.encode(closed)),
                         "00120597180268d55c73fd6d15589314c295404646e560a2f03e601b8a35d3f9")
        for _ in range(12):
            closed = closed["Pi"][1]
        right, tail = closed["Pi"]
        self.assertEqual(right["Id"]["lhs"], {"App": [{"Var": 1}, {"App": [{"Var": 8}, {"Var": 4}]}]})
        self.assertEqual(right["Id"]["rhs"], {"App": [{"Var": 7}, {"Var": 4}]})
        self.assertEqual(tail, {"Pi": [{"Universe": {"Concrete": 0}}, {"Var": 0}]})
        self.assertEqual(wire.sha(wire.encode(gate.closed(reuse_first=True))),
                         "137e55bac690aa4fad5661854a58810cc4923ed5110bb9619a3e2ac3bfc3f070")

    def test_source_and_policy_use_the_exact_reviewed_revision(self):
        with (patch.object(wire, "read", side_effect=[RAW, b"{}"]) as read,
              patch.object(gate, "SOURCE", wire.sha(RAW)),
              patch.object(wire, "verify_pair", return_value="native") as verify,
              patch.object(wire, "supervise_source", return_value={}) as supervise,
              patch.object(wire, "replay", return_value={}) as replay,
              patch.object(wire, "invoke", side_effect=lambda cmd, query, budget: (
                  0, source_report(query["source"].encode(),
                                   "carry" if "observe(a), observe(a)" in query["source"] else
                                   "join" if "same, left), left" in query["source"] else None),
                  "digest"))):
            result = gate.qualify("gst", "source", "T6611")
        self.assertEqual(read.call_args_list, [
            call("gst", gate.PATH, wire.MODULE_GST),
            call("gst", "canon/verum-toolchain.json", wire.MODULE_GST)])
        self.assertEqual(verify.call_count, 2)
        self.assertEqual([item.args[2]["status"] for item in supervise.call_args_list],
                         ["verified", "rejected", "rejected"])
        self.assertEqual(set(result["controls"]), {"unrelated_views", "reused_answer"})
        valid, invalid = [item.args for item in replay.call_args_list]
        self.assertEqual(invalid[3:], ("rejected", "type_mismatch"))
        self.assertEqual(invalid[2]["certificate"]["term"], valid[2]["certificate"]["term"])
        self.assertEqual(invalid[2]["statement"], gate.closed(reuse_first=True))
        self.assertEqual(invalid[2]["certificate"]["claimed_type"], invalid[2]["statement"])

    def test_unknown_file_cannot_start_the_producer(self):
        with (patch.object(wire, "read", return_value=RAW),
              patch.object(wire, "invoke") as invoke):
            with self.assertRaisesRegex(ValueError, "projection source"):
                gate.qualify(None, None)
            invoke.assert_not_called()

    def test_consistent_substitution_of_a_for_b_and_role_changes_are_rejected(self):
        substituted = source_report(RAW)
        substituted["conclusion"] = gate.signature(reuse_first=True)[1]
        judgment = substituted["judgment"]
        judgment["statement"] = gate.closed(reuse_first=True)
        judgment["certificate"]["claimed_type"] = deepcopy(judgment["statement"])
        role = source_report(RAW)
        role["telescope"][6]["role"] = "premise"
        for report in (substituted, role):
            with (patch.object(wire, "invoke", return_value=(0, report, "digest")),
                  self.assertRaisesRegex(ValueError, "direct report")):
                gate.check("source", PAIR, "T6611", gate.NAME, RAW, gate.signature, None)

    def test_rejection_requires_the_expected_application_and_reason(self):
        for control, (old, new, expected) in gate.CONTROLS.items():
            changed = RAW.replace(old.encode(), new.encode())
            for site, message in (("carry" if expected == "join" else "join", "DomainMismatch"),
                                  (expected, "another failure")):
                report = source_report(changed, site)
                report["diagnostic"]["message"] = message
                with (self.subTest(control=control, site=site, message=message),
                      patch.object(wire, "invoke", return_value=(0, report, "digest")),
                      patch.object(wire, "supervise_source", return_value={}),
                      self.assertRaisesRegex(ValueError, "must fail at")):
                    gate.refusal("source", PAIR, "T6611", RAW, control)


if __name__ == "__main__":
    unittest.main()
