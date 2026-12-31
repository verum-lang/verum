#!/usr/bin/env python3
"""Unit and negative-control tests for qualify_vbc_performance.py (T6750)."""
from __future__ import annotations

import copy
import json
from pathlib import Path
import shutil
import subprocess
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import qualify_vbc_performance as qual


def make_valid_bundle() -> dict:
    records = [
        dict(
            kind="runtime",
            label="verum",
            engine_kind="verum",
            executable="/fake/verum",
            size_bytes=1234,
            sha256="aaa111",
            version="verum 0.1.0",
            unit="process",
        ),
        dict(
            kind="runtime",
            label="bun",
            engine_kind="bun",
            executable="/fake/bun",
            size_bytes=5678,
            sha256="bbb222",
            version="1.4.4",
            unit="process",
        ),
        dict(
            kind="manifest",
            schema=qual.SCHEMA,
            mode="verum-vs-bun",
            unit="process",
            os="macOS-arm64",
            machine="arm64",
            repo_rev="c2d36686dddc61a92d1d38241f4092e703d99f50",
            uhm_rev="f26e2dd44014dae4967f64b70970f52f6a202a42",
            fixture_rev=qual.DEFAULT_FIXTURE_REV,
            cases=list(qual.ALL_CASES),
            repeats=2,
            include_edit=True,
            calibration_samples=16384,
            loadavg_start=[1.0, 1.0, 1.0],
            runtimes=["verum", "bun"],
        ),
    ]
    for case in qual.ALL_CASES:
        for rt, kind, sha in (("verum", "verum", "aaa111"), ("bun", "bun", "bbb222")):
            oracle = (
                dict(kind="uhm-m1-31-values", verum_stdout_sha256="uhmsha")
                if case == "uhm-m1"
                else dict(
                    kind="exact",
                    expected_sha256=f"out-{case}",
                    expected_edit_sha256=f"edit-{case}",
                )
            )
            records.append(
                dict(
                    kind="inputs",
                    case=case,
                    runtime=rt,
                    engine_kind=kind,
                    command=[f"/fake/{rt}"],
                    sources_sha256=f"in-{case}-{rt}",
                    oracle=oracle,
                )
            )
        phases = ["clean", "repeat", "repeat"]
        if case in qual.CALIBRATION_CASES:
            phases.extend(["edit", "repeat-edit"])
        for step_idx, phase in enumerate(phases):
            for rt, kind, sha in (("verum", "verum", "aaa111"), ("bun", "bun", "bbb222")):
                row = dict(
                    kind="sample",
                    unit="process",
                    case=case,
                    runtime=rt,
                    engine_kind=kind,
                    runtime_sha256=sha,
                    phase=phase,
                    step_index=step_idx,
                    order_position=0,
                    ok=True,
                    rc=0,
                    process_ms=10.0 if rt == "bun" else 25.0,
                    cpu_ms=9.0 if rt == "bun" else 24.0,
                    peak_rss_bytes=32 * 1024 * 1024,
                    stdout_sha256=(
                        f"edit-{case}" if phase in ("edit", "repeat-edit") else f"out-{case}"
                    ),
                )
                if kind == "verum":
                    row["route"] = qual.expected_route_for(case, phase)
                records.append(row)
    records.append(
        dict(
            kind="footer",
            ok=True,
            loadavg_end=[1.0, 1.0, 1.0],
            post_runtime_sha256=dict(verum="aaa111", bun="bbb222"),
        )
    )
    return dict(schema=qual.SCHEMA, ok=True, records=records)


class QualifyVbcPerformanceTests(unittest.TestCase):
    def test_jit_snapshot_does_not_turn_permission_into_a_native_return(self) -> None:
        snapshot = dict(policy="AllowNative", status="code_no_exit", run_ok=True, cache=True,
                        returned=0, deoptimized=0, code_bytes=128, typed_facts=2,
                        cache_verified_functions=3)
        line = b"  Baseline JIT " + json.dumps(snapshot).encode() + b"\n"
        row = dict(ok=True)
        qual.record_jit_report(row, b"  Run route Interpreter\n" + line, "allow-native")
        self.assertTrue(row["ok"])
        self.assertEqual(row["observed_jit"], snapshot)
        for change in [dict(status="returned"), dict(returned=True), dict(code_bytes=-1),
                       dict(cache=False), dict(run_ok=False), dict(typed_facts=0)]:
            self.assertFalse(qual.valid_jit_report(snapshot | change, "allow-native"))
        for blob, policy in [(line + line, "allow-native"), (line, "disabled"),
                             (b"Baseline JIT {", "allow-native")]:
            row = dict(ok=True)
            qual.record_jit_report(row, blob, policy)
            self.assertFalse(row["ok"])

    def test_baseline_policy_does_not_leak_across_processes(self) -> None:
        with patch.dict("os.environ", {"VERUM_BASELINE_JIT": "1"}):
            for host, policy, expected in [
                ("verum", "disabled", "0"),
                ("verum", "allow-native", "1"),
                ("verum", None, None),
                ("bun", None, None),
            ]:
                env = qual.process_environment(Path("/fake/home"), host=host, policy=policy)
                self.assertEqual(env.get("VERUM_BASELINE_JIT"), expected)
            with self.assertRaises(ValueError):
                qual.process_environment(Path("/fake/home"), host="bun", policy="allow-native")

    def test_baseline_policy_pair_binds_inputs_process_and_uhm_output(self) -> None:
        bundle = make_valid_bundle()
        records = bundle["records"]
        labels = dict(zip(("verum", "bun"), qual.JIT_PAIR, strict=True))
        for row in records:
            kind = row["kind"]
            if kind == "manifest":
                row.update(mode="verum-jit", runtimes=list(qual.JIT_PAIR))
            elif kind == "footer":
                row["post_runtime_sha256"] = dict.fromkeys(qual.JIT_PAIR, "aaa111")
            else:
                key = "label" if kind == "runtime" else "runtime"
                row[key] = labels[row[key]]
                row["engine_kind"] = "verum"
                if kind == "inputs":
                    row.update(command=["/fake/verum"], sources_sha256=row["case"])
                    continue
                row["requested_jit"] = qual.JIT_PAIR[row[key]]
                if kind == "runtime":
                    row.update(executable="/fake/verum", sha256="aaa111", version="verum")
                else:
                    row.update(runtime_sha256="aaa111",
                               route=qual.expected_route_for(row["case"], row["phase"]))
                    row["order_position"] = (row["step_index"] + list(qual.JIT_PAIR).index(row[key])) % 2
                    if row["case"] == "uhm-m1":
                        row["stdout_sha256"] = qual.UHM_EXPECTED_STDOUT_SHA256
        for case in qual.CALIBRATION_CASES:
            for label in qual.JIT_PAIR:
                records.insert(-1, dict(kind="edit", case=case, runtime=label,
                                        changed_files={"sensor.vr": "edited"}))
        self.assertEqual(qual.verify_bundle(bundle), [])
        observed = copy.deepcopy(bundle)
        samples = [row for row in observed["records"] if row["kind"] == "sample"]
        for sample in samples:
            active = sample["runtime"] == "native-permitted"
            sample["observed_jit"] = dict(
                policy="AllowNative" if active else "Disabled",
                status="returned" if active else "disabled", run_ok=True, cache=active,
                returned=int(active), deoptimized=0, code_bytes=128 if active else 0,
                typed_facts=1, cache_verified_functions=int(active),
            )
        self.assertEqual(qual.verify_bundle(observed), [])
        samples[0].pop("observed_jit")
        self.assertTrue(qual.verify_bundle(observed))
        for kind, key, value in [
            ("runtime", "executable", "/fake/other"),
            ("runtime", "requested_jit", "allow-native"),
            ("inputs", "sources_sha256", "another-source"),
            ("inputs", "command", ["/fake/other"]),
            ("sample", "requested_jit", "allow-native"),
            ("sample", "stdout_sha256", "bad-uhm"),
            ("sample", "order_position", 1),
            ("sample", "step_index", 1),
            ("edit", "changed_files", {"sensor.vr": "different"}),
            ("manifest", "mode", "verum-aa"),
        ]:
            with self.subTest(kind=kind, field=key):
                changed = copy.deepcopy(bundle)
                first = next(r for r in changed["records"] if r["kind"] == kind)
                first[key] = value
                self.assertTrue(qual.verify_bundle(changed))

    def test_valid_full_panel_verifies_and_summarizes(self) -> None:
        bundle = make_valid_bundle()
        self.assertEqual(qual.verify_bundle(bundle), [])
        summary = qual.summarize_bundle(bundle)
        self.assertEqual(len(summary["cases"]), 10)
        ratio = summary["cases"]["routes-large"]["paired_repeat_ratio"]["wall"]["median_ratio"]
        self.assertAlmostEqual(ratio, 2.5)

    def test_negative_wrong_output_rejected(self) -> None:
        bundle = make_valid_bundle()
        for r in bundle["records"]:
            if r.get("kind") == "sample" and r["case"] == "divisors" and r["runtime"] == "verum":
                r["stdout_sha256"] = "tampered-output"
                break
        errs = qual.verify_bundle(bundle)
        self.assertTrue(any("wrong output hash" in e for e in errs), errs)

    def test_negative_skipped_or_wrong_route_rejected(self) -> None:
        bundle = make_valid_bundle()
        for r in bundle["records"]:
            if (
                r.get("kind") == "sample"
                and r["case"] == "routes-large"
                and r["runtime"] == "verum"
                and r["phase"] == "repeat"
            ):
                r["route"] = "Interpreter"  # expected CachedVbc
                break
        errs = qual.verify_bundle(bundle)
        self.assertTrue(any("wrong/skipped route" in e for e in errs), errs)

    def test_negative_changed_input_rejected(self) -> None:
        bundle = make_valid_bundle()
        errs = qual.verify_bundle(
            bundle,
            expected_input_sha256={("routes-large", "verum"): "different-hash"},
        )
        self.assertTrue(any("tampered inputs" in e for e in errs), errs)

    def test_negative_missing_repeat_rejected(self) -> None:
        bundle = make_valid_bundle()
        bundle["records"] = [
            r
            for r in bundle["records"]
            if not (
                r.get("kind") == "sample"
                and r["case"] == "hello"
                and r["runtime"] == "bun"
                and r["step_index"] == 2
            )
        ]
        errs = qual.verify_bundle(bundle)
        self.assertTrue(any("missing/extra phases" in e for e in errs), errs)

    def test_negative_incomplete_panel_rejected(self) -> None:
        bundle = make_valid_bundle()
        for r in bundle["records"]:
            if r.get("kind") == "manifest":
                r["cases"].remove("uhm-m1")
        errs = qual.verify_bundle(bundle, require_full_panel=True)
        self.assertTrue(any("incomplete panel" in e for e in errs), errs)

    def test_negative_changed_tool_hash_rejected(self) -> None:
        bundle = make_valid_bundle()
        for r in bundle["records"]:
            if r.get("kind") == "footer":
                r["post_runtime_sha256"]["verum"] = "changed-mid-run"
        errs = qual.verify_bundle(bundle)
        self.assertTrue(any("runtime binary changed" in e for e in errs), errs)

    def test_negative_mixed_units_rejected(self) -> None:
        bundle = make_valid_bundle()
        for r in bundle["records"]:
            if r.get("kind") == "sample" and r["case"] == "uhm-m1" and r["runtime"] == "verum":
                r["unit"] = "vm_entry"
                break
        errs = qual.verify_bundle(bundle)
        self.assertTrue(any("mixed measurement unit" in e for e in errs), errs)

    def test_uhm_rejects_ambiguous_or_incomplete_numeric_records(self) -> None:
        passed = b"M1 SELFTEST PASS: 10000 states, all invariants and exact laws hold"
        data = b"ORACLE 0 P=1.0 R=2\nCHECKSUM P=3\n" + passed + b"\n"
        with patch.object(qual, "_UHM_ORACLE_CACHE", ([{"P": 1.0, "R": 2.0}], {"P": 3.0})):
            self.assertTrue(qual.verify_uhm_output(data)[0])
            for invalid in [
                data + passed, data + b"M1 SELFTEST FAIL: 1 failures",
                data + b"ORACLE 0 P=1 R=2", data + b"ORACLE 1 P=1 R=2",
                data + b"CHECKSUM P=3", data.replace(b" R=2", b""),
                data.replace(b"P=1.0", b"P=9 P=1.0"), data.replace(b"P=3", b"P=3 P=9"),
                data.replace(b"P=3", b"P=3 extra=9"), data.replace(b"CHECKSUM P=3", b""),
                data.replace(b"P=3", b"P"), data.replace(b"R=2", b"R==2"),
            ]:
                with self.subTest(invalid=invalid):
                    self.assertFalse(qual.verify_uhm_output(invalid)[0])
            for old in (b"1.0", b"3"):
                for raw in (b"NaN", b"-nan", b"+Inf", b"1e10000", b"?", b""):
                    self.assertFalse(qual.verify_uhm_output(data.replace(b"P=" + old, b"P=" + raw))[0])
            for before, within, outside in [
                (b"P=1.0", b"P=1.000000000001", b"P=1.00000000001"),
                (b"P=3", b"P=3.000000001", b"P=3.00000001"),
            ]:
                self.assertTrue(qual.verify_uhm_output(data.replace(before, within))[0])
                self.assertFalse(qual.verify_uhm_output(data.replace(before, outside))[0])


    def test_uhm_m1_js_matches_independent_oracle_under_bun(self) -> None:
        bun = shutil.which("bun")
        if not bun:
            self.skipTest("bun not installed")
        js = Path(__file__).resolve().parents[1] / "mixed_workloads" / "uhm_m1.mjs"
        out = subprocess.check_output([bun, str(js)], timeout=30)
        ok, detail = qual.verify_uhm_output(out)
        self.assertTrue(ok, detail)
        # Negative control: corrupt one CHECKSUM digit and confirm oracle rejects it.
        tampered = out.replace(b"CHECKSUM P=", b"CHECKSUM P=999")
        ok_bad, _ = qual.verify_uhm_output(tampered)
        self.assertFalse(ok_bad)

    def test_bootstrap_ci_identifies_unity_crossing(self) -> None:
        ci_uncertain = qual.bootstrap_ratio_ci([0.95, 1.05, 0.98, 1.04, 0.97, 1.02])
        self.assertTrue(ci_uncertain["crosses_unity"])
        ci_clear = qual.bootstrap_ratio_ci([2.0, 2.1, 2.2, 2.05, 2.15, 2.1])
        self.assertFalse(ci_clear["crosses_unity"])


if __name__ == "__main__":
    unittest.main()
