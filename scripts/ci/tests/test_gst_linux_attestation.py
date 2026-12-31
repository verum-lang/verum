"""Offline synthetic Linux receipts. No worker execution or external checkout required."""
from copy import deepcopy
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[1] / "gst")]
import check_linux_evidence as audit
import check_linux_pair as pair
import check_replay as gate
import linux_pair_policy as policy
from test_gst_linux_pair import fake_versions


def digest(data):
    return gate.sha(gate.encode(data))


def direct_controls():
    """Wire doubles for hermetic tests. These terms make no proof claim."""
    controls = []
    telescope, conclusion = audit.balance_signature()
    types = audit.finite_types()
    for i, (profile, positive) in enumerate(((gate.PI, True), (gate.PI, False),
                                            (gate.FINITE, True), (gate.FINITE, False))):
        name = "balance_excess" if profile == gate.PI else "bounded"
        query = dict(profile=profile, declaration=name, source=f"sample {i}")
        raw = query["source"].encode()
        span = dict(start=0, end=len(raw), sha256=gate.sha(raw))
        source = dict(sha256=gate.sha(raw), declaration=name, span=span)
        direct = dict(profile=gate.NATIVE, checker=policy.CHECKER, accepted=True,
                      outcome="accepted", limits=gate.ADMISSION.copy(), worker=None, diagnostic=None)
        fixture = dict(profile=profile, source=source, status="verified" if positive else "rejected",
                       native=None, judgment=None, diagnostic=None, telescope=[], conclusion=None)

        def proof(statement):
            return dict(profile=gate.NATIVE, statement=statement,
                        certificate=dict(term={"sample": i}, claimed_type=deepcopy(statement)))

        if positive:
            if profile == gate.PI:
                statement = audit.pi(*(b["domain"] for b in telescope), conclusion)
                fixture.update(telescope=telescope, conclusion=conclusion)
            else:
                statement = types["primary"]
                fixture["conclusion"] = statement
                witness = proof(types["requires"])
                fixture["implementation"] = dict(requires_evidence=dict(
                    arguments=[audit.TRUE], status="inhabited", judgment=witness,
                    judgment_sha256=digest(witness), native=direct))
            fixture.update(judgment=proof(statement), native=direct)
        elif profile == gate.PI:
            fixture["diagnostic"] = dict(code="ill_typed_source")
        else:
            reason = dict(code="type_mismatch")
            witness = proof(types["counterexample"])
            obligation = dict(owner=source, kind="function_contract", call=None, callee=None)
            fixture.update(diagnostic=reason, native=dict(direct, accepted=False, outcome="rejected",
                                                         diagnostic=reason),
                           counterexample=dict(obligation=obligation, arguments=["true"], judgment=witness,
                                               judgment_sha256=digest(witness), native=direct))
        controls.append((query, fixture, positive))
    return controls


def synthetic_traces(controls):
    """Exercise the producer's serialization, substituting all process calls."""
    def native(_path, checker, job, outcome="accepted", diagnostic=None):
        zero = outcome == "resource_exhausted"
        process = dict(gate.PROCESS, wall_time_ms=0) if zero else gate.PROCESS
        caps = dict(cpu_seconds=3, address_space_bytes=536870912, stack_bytes=8388608, output_bytes=65536)
        worker = dict(requested=dict(admission=gate.ADMISSION, process=process), installed=None if zero else caps)
        report = dict(profile=gate.NATIVE, checker=checker, accepted=outcome == "accepted",
                      outcome=outcome, limits=gate.ADMISSION, worker=worker, diagnostic=diagnostic)
        return dict(judgment_sha256=digest(job), statement_sha256=digest(job["statement"]),
                    exit=gate.EXIT[outcome], report=report, report_sha256=gate.sha(gate.encode(report) + b"\n"))

    fixtures = [(0, fixture, digest(fixture)) for _, fixture, _ in controls]
    with patch.object(gate, "invoke", side_effect=fixtures), patch.object(gate, "replay", side_effect=native):
        source = pair.check_legacy(Path("/unused"), policy.CHECKER, controls)
    separate = [native(None, policy.CHECKER, *case) for case in audit.control_cases()]
    return gate.decode(gate.encode(dict(source=source, native=separate)))


class Attestation(unittest.TestCase):
    def setUp(self):
        self.controls = direct_controls()
        self.rows = synthetic_traces(self.controls)

    def compare(self):
        return audit.compare(self.rows, self.controls, policy.CHECKER)

    def test_separate_primary_requires_counterexample_and_negative_controls(self):
        result = self.compare()
        self.assertEqual([item["role"] for item in result["judgments"]],
                         ["primary", "primary", "requires", "counterexample"])
        self.assertEqual(result["separate_controls"], 4)
        self.assertEqual(result["declared_installed"]["stack_bytes"], 8388608)

    def test_same_flags_and_recomputed_digests_cannot_substitute_a_term_or_closed_type(self):
        for field in ("statement", "term", "claimed_type", "metadata"):
            forged = deepcopy(self.rows)
            row = forged["source"][0]["supervised_native"]["primary"]
            proof = row["judgment"]
            if field == "statement":
                proof["statement"] = proof["certificate"]["claimed_type"] = audit.TYPE
            else:
                proof["certificate"][field] = audit.TYPE
            row.update(judgment_sha256=digest(proof), statement_sha256=digest(proof["statement"]),
                       term_sha256=digest(proof["certificate"]["term"]))
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "submitted judgment"):
                audit.compare(forged, self.controls, policy.CHECKER)

    def test_equal_domain_binders_cannot_trade_names_or_positions(self):
        # a and inv have the same domain but different roles in the equality.
        telescope = self.controls[0][1]["telescope"]
        telescope[3]["name"], telescope[4]["name"] = telescope[4]["name"], telescope[3]["name"]
        self.rows = synthetic_traces(self.controls)
        with self.assertRaisesRegex(ValueError, "binders"):
            self.compare()

    def test_wrong_witness_and_owner_remain_wrong_with_new_direct_receipt(self):
        fixture = self.controls[3][1]
        fixture["counterexample"]["arguments"] = ["false"]
        self.rows = synthetic_traces(self.controls)
        with self.assertRaisesRegex(ValueError, "input witness"):
            self.compare()
        fixture["counterexample"]["arguments"] = ["true"]
        fixture["counterexample"]["obligation"]["owner"] = self.controls[2][1]["source"]
        self.rows = synthetic_traces(self.controls)
        with self.assertRaisesRegex(ValueError, "counterexample owner"):
            self.compare()

    def test_wrong_role_or_missing_premise_is_rejected(self):
        rows = self.rows["source"]
        positive, negative = rows[2]["supervised_native"], rows[3]["supervised_native"]
        positive["requires"], negative["counterexample"] = negative["counterexample"], positive["requires"]
        with self.assertRaisesRegex(ValueError, "submitted judgment"):
            self.compare()
        del positive["requires"]
        with self.assertRaisesRegex(ValueError, "native role"):
            self.compare()

    def test_direct_order_source_and_raw_hash_are_binding(self):
        for key in ("mode", "profile", "request_sha256", "receipt_sha256", "source", "status"):
            forged = deepcopy(self.rows)
            forged["source"][1][key] = "other"
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "source receipt"):
                audit.compare(forged, self.controls, policy.CHECKER)
        self.rows["source"].reverse()
        with self.assertRaisesRegex(ValueError, "source receipt"):
            self.compare()

    def test_producer_cannot_redefine_the_four_native_probes(self):
        # The importing theorem has the same closed type but a different
        # proof and declaration. Rebuild every producer-side request digest.
        other = pair.judgment(importing=True)
        self.assertEqual(other["statement"], pair.judgment()["statement"])
        self.assertNotEqual(other["certificate"]["term"], pair.judgment()["certificate"]["term"])
        invalid = dict(other, certificate=dict(other["certificate"], term=audit.TYPE))
        jobs = [other, invalid, dict(other, statement=audit.TYPE), other]
        for row, job in zip(self.rows["native"], jobs, strict=True):
            row.update(judgment_sha256=digest(job), statement_sha256=digest(job["statement"]))
        with patch.object(pair, "judgment", return_value=other):
            with self.assertRaisesRegex(ValueError, "native evidence"):
                self.compare()

    def test_separate_controls_are_required_in_order_and_wall_zero_cannot_launch(self):
        rows = self.rows["native"]
        rows[1], rows[2] = rows[2], rows[1]
        with self.assertRaisesRegex(ValueError, "native evidence"):
            self.compare()
        rows[1], rows[2] = rows[2], rows[1]
        rows[3]["report"]["worker"]["installed"] = rows[0]["report"]["worker"]["installed"]
        with self.assertRaisesRegex(ValueError, "native evidence"):
            self.compare()
        rows.pop()
        with self.assertRaisesRegex(ValueError, "four separate"):
            self.compare()

    def test_resource_declarations_are_positive_linux_bounds_consistent_across_roles(self):
        limits = self.rows["native"][0]["report"]["worker"]["installed"]
        for n in (None, 0, True, gate.PROCESS["memory_bytes"] + 1):
            limits["address_space_bytes"] = n
            with self.subTest(value=n), self.assertRaisesRegex(ValueError, "address_space_bytes"):
                self.compare()
        limits["address_space_bytes"] = 4096
        with self.assertRaisesRegex(ValueError, "native evidence"):
            self.compare()
        limits["output_bytes"] = 1
        with self.assertRaisesRegex(ValueError, "child receipt size"):
            self.compare()

    def test_reordered_linux_limits_cannot_define_the_expected_worker_wire(self):
        rows = list(self.rows["native"][:3])
        for trace in self.rows["source"]:
            rows.extend(trace["supervised_native"].values())
        for row in rows:
            worker = row["report"]["worker"]
            caps = worker["installed"]
            worker["installed"] = {key: caps[key] for key in reversed(caps)}
            row["report_sha256"] = gate.sha(gate.encode(row["report"]) + b"\n")
        with self.assertRaisesRegex(ValueError, "native evidence"):
            self.compare()

    def test_child_limit_counts_the_whole_receipt_but_only_supervisor_hash_includes_lf(self):
        row = self.rows["native"][0]
        installed = row["report"]["worker"]["installed"]
        # The bound itself contributes decimal digits to this synthetic wire.
        for _ in range(2):
            installed["output_bytes"] = len(gate.encode(row["report"]))
        child = gate.encode(row["report"])
        self.assertEqual(len(child), installed["output_bytes"])
        row["report_sha256"] = gate.sha(child + b"\n")
        audit.check_job(row, pair.judgment(), policy.CHECKER, installed)
        row["report_sha256"] = gate.sha(child)
        with self.assertRaisesRegex(ValueError, "native evidence"):
            audit.check_job(row, pair.judgment(), policy.CHECKER, installed)
        installed["output_bytes"] -= 1
        row["report_sha256"] = gate.sha(gate.encode(row["report"]) + b"\n")
        with self.assertRaisesRegex(ValueError, "child receipt size"):
            audit.check_job(row, pair.judgment(), policy.CHECKER, installed)
        # At wall=0 no child runs and the supervisor explicitly reports installed=null.
        audit.check_job(self.rows["native"][3], pair.judgment(), policy.CHECKER, None,
                        *audit.control_cases()[3][1:])

    def test_outer_approval_and_exact_delivery_context(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        args = dict(gst=root, pin=root / "pin.json", preparation=root / "preparation.json",
                    path=root / "report.json", elaborator=gate.GST_ELABORATOR, source_revision=policy.REVISION)
        pin = dict(schema="gst-verum-toolchain/1", profile=gate.NATIVE, source_sha256="a" * 64,
                   native_sha256="b" * 64, checker=policy.CHECKER)
        abi = {name: dict(format="ELF", interpreters=[pair.LOADER], bytes=128,
                          dependencies=["libc.so.6"], versions=["GLIBC_2.34"], required_glibc="2.34")
               for name in (pair.NATIVE, pair.SOURCE)}
        record = dict(schema=policy.LINUX, target=pair.TARGET, revision=policy.REVISION,
                      qualification="pending", workers_executed=False, versions=fake_versions(pair.TARGET),
                      toolchain=policy.TOOLCHAIN, toolchain_sha256=policy.TOOLCHAIN_SHA256,
                      cargo_lock_sha256=policy.LOCK_SHA256, checker_input_sha256=policy.CHECKER_INPUT_SHA256,
                      commands=policy.build_commands(), abi=abi, host_glibc="2.39", pin=pin,
                      source_profiles=[gate.PI, gate.FINITE], elaborator=gate.GST_ELABORATOR,
                      manifest_sha256=digest(pin))
        report = dict(self.rows, schema="verum-linux-pair-smoke/1", scope="gst-direct-controls",
                      preparation_schema=policy.LINUX, preparation_sha256=digest(record), pin=pin,
                      manifest_sha256=digest(pin), abi=abi, host_glibc="2.39", host_os="ubuntu-24.04",
                      source_revision=policy.REVISION, gst_revision=gate.MODULE_GST, target=pair.TARGET,
                      modules=None, elaborator=gate.GST_ELABORATOR)
        args["pin"].write_bytes(gate.encode(pin))
        args["preparation"].write_bytes(gate.encode(record))
        args["path"].write_bytes(gate.encode(report))
        args.update(report_sha256=digest(report), preparation_sha256=digest(record), pin_sha256=digest(pin))
        with patch.object(pair, "gst_controls", return_value=self.controls):
            result = audit.review(**args)
            self.assertFalse(result["workers_executed"])
            self.assertFalse(result["runtime_limits_observed"])
            args["path"].write_bytes(b"{")
            with self.assertRaisesRegex(ValueError, "report SHA-256"):
                audit.review(**args)
            for field in ("preparation_sha256", "manifest_sha256", "source_revision", "gst_revision",
                          "scope", "modules", "host_os", "elaborator"):
                changed = dict(report, **{field: "other"})
                args["path"].write_bytes(gate.encode(changed))
                args["report_sha256"] = digest(changed)
                with self.subTest(field=field), self.assertRaisesRegex(ValueError, "report context"):
                    audit.review(**args)


if __name__ == "__main__":
    unittest.main()
