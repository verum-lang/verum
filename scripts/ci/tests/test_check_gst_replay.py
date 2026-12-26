"""Offline checks of the qualification logic. These do not run a proof checker."""

from copy import deepcopy
import importlib.util
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch


spec = importlib.util.spec_from_file_location(
    "gst_replay", Path(__file__).resolve().parents[2] / "gst/check_replay.py"
)
gate = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gate)
CHECKER = "a" * 64


def identity():
    # Small wire double for the identity case in verum_source_proof/tests/admission.rs.
    code = "// доказательство\npublic theorem identity(a:Type, x:a): a proof = x;\n"
    query = dict(profile=gate.PI, source=code, declaration="identity")
    raw = code.encode()
    start = raw.index(b"public")
    span = dict(start=start, end=len(raw) - 1, sha256=gate.sha(raw[start:-1]))
    source = dict(sha256=gate.sha(raw), declaration="identity", span=span)
    universe, domain, result = {"Universe": {"Concrete": 0}}, {"Var": 0}, {"Var": 1}
    statement = {"Pi": [universe, {"Pi": [domain, result]}]}
    term = {"Lam": [universe, {"Lam": [domain, {"Var": 0}]}]}
    judgment = dict(profile=gate.NATIVE, statement=statement,
                    certificate=dict(term=term, claimed_type=deepcopy(statement)))
    native = dict(profile=gate.NATIVE, checker=CHECKER, worker=None, limits=gate.ADMISSION.copy(),
                  outcome="accepted", accepted=True, diagnostic=None)
    return query, dict(profile=gate.PI, status="verified", source=source, judgment=judgment,
                       native=native, diagnostic=None, conclusion=result,
                       telescope=[dict(name="a", domain=universe), dict(name="x", domain=domain)])


class ReplayTests(unittest.TestCase):
    def test_both_executables_must_match_the_host_policy(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "verum-source-replay"
            native = source.with_name("verum-proof")
            policy = dict(schema="gst-verum-toolchain/1", profile=gate.NATIVE, checker=CHECKER,
                          source_sha256=gate.sha(b"source"), native_sha256=gate.sha(b"native"))
            source.write_bytes(b"source")
            native.write_bytes(b"native")
            self.assertEqual(gate.verify_pair(source, policy), native)
            for field in ("native_sha256", "source_sha256", "schema", "profile"):
                with self.subTest(field=field), self.assertRaises(ValueError):
                    gate.verify_pair(source, {**policy, field: "0" * 64})

    def test_even_a_rehashed_expanded_span_fails_the_reviewed_vector(self):
        query, expected = identity()
        report = deepcopy(expected)
        self.assertEqual(gate.check_direct(query, report, expected, True, CHECKER),
                         {"primary": expected["judgment"]})
        raw = query["source"].encode()
        report["source"]["span"] = dict(start=0, end=len(raw), sha256=gate.sha(raw))
        with self.assertRaisesRegex(ValueError, "direct report"):
            gate.check_direct(query, report, expected, True, CHECKER)

    def test_input_binding_and_judgment_are_checked_independently_of_fixture_equality(self):
        query, report = identity()
        for field in ("source", "declaration", "profile"):
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "source binding"):
                gate.check_direct({**query, field: query[field] + "x"}, report, report, True, CHECKER)
        for field in ("statement", "certificate", "telescope", "checker", "worker"):
            changed = deepcopy(report)
            if field == "statement":
                changed["judgment"]["statement"] = {"Universe": {"Concrete": 0}}
                changed["judgment"]["certificate"]["claimed_type"] = changed["judgment"]["statement"]
            elif field == "certificate":
                changed["judgment"]["certificate"]["claimed_type"] = {"Var": 0}
            elif field == "telescope":
                changed["telescope"].pop()
            else:
                changed["native"][field] = "forged"
            with self.subTest(field=field), self.assertRaises(ValueError):
                gate.check_direct(query, changed, changed, True, CHECKER)

    def test_counterexample_does_not_promote_a_rejected_contract(self):
        # A wire double exercises routing. Live runs replay the real finite term.
        query, report = identity()
        query["profile"] = report["profile"] = gate.FINITE
        proof = dict(judgment=report["judgment"], native=report["native"])
        proof["judgment_sha256"] = gate.sha(gate.encode(proof["judgment"]))
        refusal = dict(code="type_mismatch")
        rejected = dict(report["native"], accepted=False, outcome="rejected", diagnostic=refusal)
        report.update(status="rejected", native=rejected, judgment=None, diagnostic=refusal,
                      counterexample=proof, conclusion=None, telescope=[])
        self.assertEqual(gate.check_direct(query, report, report, False, CHECKER),
                         {"counterexample": proof["judgment"]})
        with self.assertRaisesRegex(ValueError, "source outcome"):
            gate.check_direct(query, report, report, True, CHECKER)
        proof["judgment_sha256"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "auxiliary judgment"):
            gate.check_direct(query, report, report, False, CHECKER)

    def test_supervision_requires_actual_limits_and_consistent_outcome(self):
        native = identity()[1]["native"]

        def check(report, status=0):
            gate.check_supervised(status, report, CHECKER, "accepted", None, gate.ADMISSION, gate.PROCESS)

        with self.assertRaisesRegex(ValueError, "supervisor receipt"):
            check(native)
        native["worker"] = dict(requested=dict(admission=gate.ADMISSION, process=gate.PROCESS),
                                 installed=gate.inherited_limits())
        check(native)
        with self.assertRaisesRegex(ValueError, "exit status"):
            check(native, 1)
        for field, value in (("outcome", "inconclusive"), ("accepted", 1), ("checker", "b" * 64),
                             ("diagnostic", {"code": "type_mismatch"}), ("profile", "verum-native/2"),
                             ("unexpected", True),
                             ("limits", {}), ("worker", {**native["worker"], "installed": None})):
            with self.subTest(field=field), self.assertRaises(ValueError):
                check({**native, field: value})
        for key in native["worker"]["installed"]:
            changed = deepcopy(native)
            changed["worker"]["installed"][key] = 0
            with self.subTest(limit=key), self.assertRaises(ValueError):
                check(changed)
        changed = deepcopy(native)
        changed["worker"]["requested"]["process"]["wall_time_ms"] += 1
        with self.assertRaises(ValueError):
            check(changed)

    def test_prelaunch_exhaustion_is_not_rejection_or_acceptance(self):
        process = dict(gate.PROCESS, wall_time_ms=0)
        native = identity()[1]["native"]
        native.update(outcome="resource_exhausted", accepted=False, diagnostic=dict(code="wall_limit"),
                      worker=dict(requested=dict(admission=gate.ADMISSION, process=process), installed=None))
        gate.check_supervised(3, native, CHECKER, "resource_exhausted", "wall_limit", gate.ADMISSION, process)
        for outcome in ("rejected", "accepted", "unsupported", "inconclusive"):
            with self.subTest(outcome=outcome), self.assertRaises(ValueError):
                gate.check_supervised(3, native, CHECKER, outcome, "wall_limit", gate.ADMISSION, process)

    def test_interruption_stops_before_decoding_or_claiming_an_outcome(self):
        with patch.object(gate.subprocess, "run", return_value=subprocess.CompletedProcess([], -24)):
            with self.assertRaisesRegex(ValueError, "signal 24"):
                gate.invoke(["worker"], {}, 100)
        with self.assertRaisesRegex(ValueError, "duplicate JSON"):
            gate.decode(b'{"accepted":false,"accepted":true}')


if __name__ == "__main__":
    unittest.main()
