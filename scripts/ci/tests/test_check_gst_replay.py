"""Offline checks of the qualification logic. These do not run a proof checker."""

from copy import deepcopy
import importlib.util
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch


spec = importlib.util.spec_from_file_location(
    "gst_replay", Path(__file__).resolve().parents[2] / "gst/check_replay.py"
)
gate = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gate)
consumer_spec = importlib.util.spec_from_file_location(
    "gst_noesis", Path(spec.origin).with_name("check_noesis.py")
)
consumer = importlib.util.module_from_spec(consumer_spec)
with patch.dict(sys.modules, {"check_replay": gate}):
    consumer_spec.loader.exec_module(consumer)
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
    def test_mutations_are_local_to_the_bound_declaration_in_utf8(self):
        query, report = identity()
        binding = report["source"]
        body = query["source"] + "// proof = x;\n"
        binding["sha256"] = gate.sha(body.encode())
        edit = ("proof = x;", "proof = a;")
        self.assertEqual(gate.mutate_declaration(body, "identity", binding, edit),
                         body.replace(*edit, 1))
        for wrong in (("доказательство", "premise"), ("x", "y"), ("x;", "x;"), ("", "x")):
            with self.subTest(wrong=wrong), self.assertRaises(ValueError):
                gate.mutate_declaration(body, "identity", binding, wrong)
        for altered in (dict(binding, declaration="other"), dict(binding, sha256="a" * 64),
                        dict(binding, span=dict(binding["span"], start=True)),
                        dict(binding, span=dict(binding["span"], end=len(body.encode()) + 1))):
            with self.assertRaises(ValueError):
                gate.mutate_declaration(body, "identity", altered, edit)

    def test_reviewed_revisions_preserve_existing_mutations(self):
        older = gate.CORPORA[gate.TRANSPORT_GST]
        current = gate.CORPORA[gate.GST]
        self.assertLess(older.items(), current.items())
        self.assertEqual(len(current), 74)
        self.assertEqual(gate.CORPORA[gate.MODULE_GST], current)
        self.assertIn("time_read_alternation", current)

    def test_closed_replay_has_a_distinct_source_and_executable_pair(self):
        old, new = (gate.CANDIDATES[key] for key in ("T6302", "T6156"))
        self.assertEqual(old["checker"], new["checker"])
        for field in ("elaborator", "source_sha256", "native_sha256"):
            self.assertNotEqual(old[field], new[field])
        self.assertEqual(gate.toolchain({}, "T6156")["source_sha256"], new["source_sha256"])

    def test_module_pair_requires_new_source_with_the_reviewed_native_checker(self):
        for before, after in (("T6156", "T6157"), ("T6157", "T6611")):
            previous, current = gate.CANDIDATES[before], gate.CANDIDATES[after]
            for field in ("source_sha256", "elaborator"):
                self.assertNotEqual(previous[field], current[field])
            for field in ("native_sha256", "checker"):
                self.assertEqual(previous[field], current[field])

    def test_shared_native_checker_does_not_license_an_old_source_report(self):
        query, fixture = identity()
        fixture["elaborator"] = gate.GST_ELABORATOR
        pinned = dict(checker=CHECKER)
        old = gate.expected_report(fixture, pinned, "T6295")
        current = gate.expected_report(fixture, pinned, "T6297")
        self.assertEqual(old["native"], current["native"])
        self.assertNotEqual(old["elaborator"], current["elaborator"])
        self.assertNotEqual(gate.toolchain(pinned, "T6295"), gate.toolchain(pinned, "T6297"))
        with self.assertRaisesRegex(ValueError, "direct report"):
            gate.check_direct(query, old, current, True, current["native"]["checker"])

    def test_candidate_rebinding_is_explicit_and_cannot_replace_nested_data(self):
        query, fixture = identity()
        fixture["elaborator"] = gate.GST_ELABORATOR
        pinned = dict(checker=CHECKER)
        original = deepcopy(fixture)
        candidate = gate.expected_report(fixture, pinned, "T6295")
        self.assertEqual(fixture, original)
        self.assertEqual(gate.expected_report(fixture, pinned, None), original)
        self.assertEqual(candidate["elaborator"], gate.CANDIDATES["T6295"]["elaborator"])
        checker = gate.CANDIDATES["T6295"]["checker"]
        self.assertEqual(candidate["native"]["checker"], checker)
        gate.check_direct(query, candidate, candidate, True, checker)
        with self.assertRaisesRegex(ValueError, "direct report"):
            gate.check_direct(query, fixture, candidate, True, checker)
        for place, key in ((fixture, "elaborator"), (fixture["native"], "checker")):
            with self.subTest(key=key), patch.dict(place, {key: "0" * 64}), self.assertRaises(ValueError):
                gate.expected_report(fixture, pinned, "T6295")
        fixture["counterexample"] = dict(native=dict(checker="0" * 64))
        with self.assertRaisesRegex(ValueError, "fixture checker"):
            gate.expected_report(fixture, pinned, "T6295")

    def test_source_supervisor_binds_bytes_mode_child_and_effective_limits(self):
        query, report = identity()
        candidate = gate.CANDIDATES["T6295"]
        report["elaborator"] = candidate["elaborator"]
        report["native"]["checker"] = candidate["checker"]
        worker = dict(requested=dict(admission=gate.ADMISSION, process=gate.SOURCE_PROCESS),
                      installed=gate.inherited_limits(gate.SOURCE_PROCESS))
        receipt = dict(schema="verum-source-supervised/1", request_sha256=gate.sha(gate.encode(query)),
                       check_requires=False, checker=candidate["checker"], elaborator=candidate["elaborator"],
                       worker=worker, report=deepcopy(report), outcome="accepted", diagnostic=None)

        def check(value, code=0):
            gate.check_source_receipt(code, value, query, report, "T6295")

        check(receipt)
        with self.assertRaisesRegex(ValueError, "exited"):
            check(receipt, 1)
        reordered = dict(reversed(list(query.items())))
        for key, value in (("schema", "verum-source-supervised/2"), ("check_requires", True),
                           ("request_sha256", gate.sha(gate.encode(reordered))), ("outcome", "rejected"),
                           ("worker", None), ("worker", dict(worker, installed=None)),
                           ("checker", CHECKER), ("elaborator", gate.GST_ELABORATOR),
                           ("report", None), ("report", dict(report, conclusion={"Var": 0})),
                           ("unknown", True)):
            with self.subTest(field=key), self.assertRaisesRegex(ValueError, "source receipt"):
                check({**receipt, key: value})
        for field in ("cpu_seconds", "stack_bytes", "output_bytes", "address_space_bytes"):
            damaged = deepcopy(receipt)
            damaged["worker"]["installed"][field] = 0
            with self.subTest(field=field), self.assertRaises(ValueError):
                check(damaged)

    def test_unsupported_profile_is_refused_before_installing_limits(self):
        query, _ = identity()
        query["profile"] = "verum-source-pi-id/999"
        candidate = gate.CANDIDATES["T6295"]
        worker = dict(requested=dict(admission=gate.ADMISSION, process=gate.SOURCE_PROCESS), installed=None)
        diagnostic = dict(stage="profile", code="unsupported_profile", message="Unknown source profile.")
        receipt = dict(schema="verum-source-supervised/1", request_sha256=gate.sha(gate.encode(query)),
                       check_requires=False, checker=candidate["checker"], elaborator=candidate["elaborator"],
                       worker=worker, report=None, outcome="unsupported", diagnostic=diagnostic)
        gate.check_source_receipt(0, receipt, query, None, "T6295")
        for key, value in (("outcome", "rejected"), ("report", {}),
                           ("worker", dict(worker, installed=gate.inherited_limits(gate.SOURCE_PROCESS)))):
            with self.subTest(key=key), self.assertRaises(ValueError):
                gate.check_source_receipt(0, {**receipt, key: value}, query, None, "T6295")

    def test_noesis_draft_cannot_substitute_the_subject_or_treat_direct_as_supervised(self):
        query, report = identity()
        obj, head, revision = "proofs/identity", "b" * 64, "c" * 64
        blob = gate.encode(query)
        worker = dict(requested=dict(admission=gate.ADMISSION, process=gate.PROCESS),
                      installed=gate.inherited_limits())
        direct = deepcopy(report)
        del direct["native"]["worker"]
        formal = dict(profile="noesis-verum/1", scope="closed_formal_judgment", status="verified",
                      subject=dict(corpus=consumer.CORPUS, object=obj, revision=revision, blob=gate.sha(blob)),
                      source_alignment="not_checked", dependency_semantics="not_used",
                      native=dict(report["native"], worker=worker),
                      elaboration=dict(status="verified", diagnostic=None, report=direct))
        draft = dict(candidate_revision=revision, formal_verification="verified", base=head,
                     profile="noesis-admission/1", bytes=len(blob), formal=formal)

        def check():
            return consumer.check_draft(draft, query, report, True, CHECKER, obj, head)

        self.assertEqual(check()["roles"], ["primary"])
        for key in ("blob", "object", "corpus", "revision"):
            with self.subTest(key=key), patch.dict(formal["subject"], {key: "f" * 64}), self.assertRaises(ValueError):
                check()
        for key, value in (("native", report["native"]), ("status", "rejected"),
                           ("scope", "finite_contract"), ("source_alignment", "verified"),
                           ("dependency_semantics", "verified")):
            with self.subTest(key=key), patch.dict(formal, {key: value}), self.assertRaises(ValueError):
                check()

    def test_noesis_reordered_finite_proof_preserves_the_producer_digest_and_its_role(self):
        query, report = identity()
        query["profile"] = report["profile"] = gate.FINITE
        judgment = report["judgment"]
        witness = dict(judgment=judgment, native=report["native"],
                       judgment_sha256=gate.sha(gate.encode(judgment)))
        report["implementation"] = dict(requires_evidence=witness)
        # The JSON object returned by Noesis is in key order, while the
        # embedded digest describes the compact native producer serialization.
        reordered = gate.decode(gate.encode(report, sort=True))
        aux = reordered["implementation"]["requires_evidence"]
        self.assertNotEqual(gate.sha(gate.encode(aux["judgment"])), witness["judgment_sha256"])
        worker = dict(requested=dict(admission=gate.ADMISSION, process=gate.PROCESS),
                      installed=gate.inherited_limits())
        native = dict(report["native"], worker=worker)
        obj, head, revision = "proofs/bounded", "b" * 64, "c" * 64
        subject = dict(corpus=consumer.CORPUS, object=obj, revision=revision, blob=gate.sha(gate.encode(query)))
        formal = dict(profile="noesis-verum/1", scope="finite_contract", status="verified",
                      subject=subject, source_alignment="not_checked", dependency_semantics="not_used",
                      native=native, auxiliary_native=native,
                      elaboration=dict(status="verified", diagnostic=None, report=reordered))
        response = dict(candidate_revision=revision, formal_verification="verified", base=head,
                        profile="noesis-admission/1", bytes=len(gate.encode(query)), formal=formal)

        def check():
            return consumer.check_draft(response, query, report, True, CHECKER, obj, head)

        self.assertEqual(check()["roles"], ["primary", "requires"])
        with patch.dict(aux, judgment_sha256=gate.sha(gate.encode(aux["judgment"]))), self.assertRaises(ValueError):
            check()
        with patch.dict(formal, auxiliary_native=report["native"]), self.assertRaises(ValueError):
            check()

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
