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

    def test_jit_vs_bun_requires_verum_snapshot_even_for_hello(self) -> None:
        from tempfile import TemporaryDirectory

        snapshot = dict(
            policy="AllowNative", status="no_cache", run_ok=True, cache=False,
            returned=0, deoptimized=0, code_bytes=0, typed_facts=0, cache_verified_functions=0,
        )
        report = b"  Baseline JIT " + json.dumps(snapshot).encode() + b"\n"
        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            runtimes = [(name, name, root / name) for name in ("verum", "bun")]
            for name, _, exe in runtimes:
                exe.write_bytes(name.encode())
                exe.chmod(0o700)

            def run(*, omit_repeat: bool) -> dict:
                calls = []

                def observe(cmd, cwd, home, timeout, *, environment):
                    host = Path(cmd[0]).name
                    repeat = host in calls
                    calls.append(host)
                    env = environment(home)
                    err = b""
                    if host == "verum":
                        self.assertEqual(env.get("VERUM_BASELINE_JIT"), "1")
                        route = b"CachedVbc" if repeat else b"Interpreter"
                        err = b"Run route " + route + b" (script preparation through VM execution) 1 ms\n"
                        if not (repeat and omit_repeat):
                            err += report
                    else:
                        self.assertNotIn("VERUM_BASELINE_JIT", env)
                    row = dict(rc=0, process_ms=1.0, cpu_ms=1.0, peak_rss_bytes=1024)
                    return row, b"hello\n", err

                with (
                    patch.dict("os.environ", {"VERUM_BASELINE_JIT": "0"}),
                    patch.object(qual.hosts, "version", return_value="1.0.0"),
                    patch.object(qual.bench, "observe", side_effect=observe),
                    patch.object(qual, "git_rev", return_value="a" * 40),
                    patch.object(qual, "host_loadavg", return_value=[]),
                ):
                    bundle = qual.run_process_qualification(
                        mode="verum-jit-vs-bun", runtimes=runtimes, cases=("hello",),
                        repeats=1, include_edit=False, inputs_dir=root, uhm_dir=None,
                        work_dir=root, timeout=1, calibration_samples=16384,
                        fixture_rev=qual.DEFAULT_FIXTURE_REV, repo_root=root,
                    )
                self.assertEqual(calls, ["verum", "bun", "bun", "verum"])
                return bundle

            good = run(omit_repeat=False)
            self.assertTrue(good["ok"])
            self.assertEqual(qual.verify_bundle(good, require_full_panel=False), [])
            for row in good["records"]:
                if row["kind"] == "manifest":
                    self.assertEqual(row["runtimes"], ["verum", "bun"])
                elif row["kind"] in ("runtime", "sample"):
                    if row["engine_kind"] == "verum":
                        self.assertEqual(row["requested_jit"], "allow-native")
                        if row["kind"] == "sample":
                            self.assertEqual(row["observed_jit"], snapshot)
                    else:
                        self.assertNotIn("requested_jit", row)
                        self.assertNotIn("observed_jit", row)

            for mutation in ("missing version", "truncated command", "regrouped samples"):
                with self.subTest(mutation=mutation):
                    changed = copy.deepcopy(good)
                    rows = changed["records"]
                    if mutation == "missing version":
                        next(r for r in rows if r["kind"] == "runtime").pop("version")
                    elif mutation == "truncated command":
                        inputs = next(r for r in rows if r["kind"] == "inputs")
                        inputs["command"] = inputs["command"][:1]
                    else:
                        # Keep both local sequences intact but separate the clean pair.
                        _, j, k, m = [i for i, r in enumerate(rows) if r["kind"] == "sample"]
                        rows[j], rows[k], rows[m] = rows[m], rows[j], rows[k]
                    self.assertTrue(qual.verify_bundle(changed, require_full_panel=False))

            # A saved run with all snapshots stripped must also fail verification.
            for row in good["records"]:
                row.pop("observed_jit", None)
            self.assertTrue(qual.verify_bundle(good, require_full_panel=False))
            missing = run(omit_repeat=True)
            self.assertFalse(missing["ok"])
            last = [row for row in missing["records"] if row["kind"] == "sample"][-1]
            self.assertEqual(
                (last["runtime"], last["phase"], last["route"]), ("verum", "repeat", "CachedVbc")
            )
            self.assertFalse(last["ok"])
            self.assertTrue(qual.verify_bundle(missing, require_full_panel=False))

    def test_jit_vs_bun_binds_the_full_panel_to_inputs_order_and_uhm_values(self) -> None:
        from tempfile import TemporaryDirectory

        # Real source staging and one-file edits, synthetic process responses.
        staged = {}
        stage = qual.stage_case
        m1 = b"ORACLE 0 A=1\nCHECKSUM A=2\nM1 SELFTEST PASS: 10000 states, all invariants and exact laws hold\n"
        snapshot = dict(policy="AllowNative", status="returned", run_ok=True, cache=True,
                        returned=2, deoptimized=1, code_bytes=256, typed_facts=3,
                        cache_verified_functions=1)

        def prepare(*args):
            result = stage(*args)
            staged[result["app"]] = (result, iter(("clean", "repeat", "edit", "repeat-edit")))
            return result

        def observe(cmd, cwd, home, timeout, *, environment):
            app, phases = staged[cwd]
            phase = next(phases)
            out = app["expected_edit_bytes"] if "edit" in phase else app["expected_bytes"]
            if app["case"] == "uhm-m1":
                out = m1
            err = b""
            if app["engine_kind"] == "verum":
                route = qual.expected_route_for(app["case"], phase)
                kind = "project" if app["is_project"] else "script"
                err = f"Run route {route} ({kind} preparation through VM execution) 1 ms\n".encode()
                err += b"Baseline JIT " + json.dumps(snapshot).encode() + b"\n"
            return dict(rc=0, process_ms=2, cpu_ms=1, peak_rss_bytes=1234), out, err

        with (
            TemporaryDirectory() as tmp,
            patch.object(qual, "_UHM_ORACLE_CACHE", ([{"A": 1.0}], {"A": 2.0})),
            patch.object(qual, "UHM_EXPECTED_STDOUT_SHA256", qual.sha256_bytes(m1)),
            patch.object(qual, "stage_case", side_effect=prepare),
            patch.object(qual.mixed, "read_case", return_value=(b"4\n", b"data\n")),
            patch.object(qual.hosts, "version", return_value="test"),
            patch.object(qual.bench, "observe", side_effect=observe),
            patch.object(qual, "git_rev", return_value="a" * 40),
        ):
            root = Path(tmp).resolve()
            uhm = root / "uhm"
            uhm.mkdir()
            (uhm / "verum.toml").write_bytes(b"")
            runtimes = [(name, name, root / name) for name in qual.BUN_PAIR]
            for name, _, exe in runtimes:
                exe.write_bytes(name.encode())
            bundle = qual.run_process_qualification(
                mode=qual.JIT_BUN, runtimes=runtimes, cases=qual.ALL_CASES, repeats=1,
                include_edit=True, inputs_dir=root, uhm_dir=uhm, work_dir=root, timeout=1,
                calibration_samples=128, fixture_rev=qual.DEFAULT_FIXTURE_REV, repo_root=root,
            )
            self.assertEqual(qual.verify_bundle(bundle), [])
            bad = m1.replace(b"A=1", b"A=NaN")
            data = {"main.mjs": "a" * 64, "input.txt": "b" * 64}
            for kind, case, rt, change in (
                ("inputs", "outline-large", "bun",
                 dict(sources=data, sources_sha256=qual.source_digest(data))),
                ("inputs", "divisors", "bun", dict(oracle=dict(kind="exact", expected_sha256="c" * 64))),
                ("edit", "calibration-inline", "verum", dict(changed_files={"x.vr": "a" * 64})),
                ("sample", "uhm-m1", "bun", dict(uhm_stdout=bad.decode(), stdout_sha256=qual.sha256_bytes(bad))),
                ("sample", "uhm-m1", "verum", dict(uhm_stdout=None)),
                ("sample", "hello", "bun", dict(observed_jit=snapshot)),
                ("sample", "oscillator", "verum", dict(stdout_sha256="d" * 64)),
                ("sample", "calibration-calls", "bun", dict(order_position=0)),
                ("sample", "routes-large", "bun", dict(cpu_ms=float("nan"))),
            ):
                with self.subTest(case=case, runtime=rt):
                    changed = copy.deepcopy(bundle)
                    row = next(r for r in changed["records"] if r["kind"] == kind
                               and r["case"] == case and r["runtime"] == rt)
                    row.update(change)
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


class BalancedRepeatTests(unittest.TestCase):
    @staticmethod
    def rows(ratios: list[float]) -> list[dict]:
        rows = []
        for step, ratio in enumerate(ratios, start=1):
            for position, runtime in enumerate("ba" if step % 2 else "ab"):
                rows.append(dict(
                    kind="sample", case="hello", phase="repeat", unit="process", ok=True,
                    runtime=runtime, step_index=step, order_position=position,
                    process_ms=ratio if runtime == "a" else 1.0, cpu_ms=1.0,
                ))
        return rows

    def test_bootstrap_and_cycle_estimates_are_separate(self) -> None:
        manifest = dict(kind="manifest", mode="verum-paired", unit="process",
                        cases=["hello"], runtimes=["a", "b"], repeats=2)
        ratios = [0.5, 1.6]
        summary = qual.summarize_bundle(dict(records=[manifest, *self.rows(ratios)]))
        case = summary["cases"]["hello"]
        self.assertEqual(case["paired_repeat_ratio"]["wall"], qual.bootstrap_ratio_ci(ratios))
        estimate = case["balanced_repeat_ratio"]
        self.assertEqual(estimate["status"], "insufficient_data")
        self.assertEqual(estimate["cycles"], 1)
        self.assertAlmostEqual(estimate["wall"]["median_ratio"], 0.8 ** 0.5)
        for key in ("ci_low", "ci_high", "crosses_unity"):
            self.assertIsNone(estimate["wall"][key])

    def test_sign_interval_uses_complete_cycles_only(self) -> None:
        def summary(ratios):
            return qual.balanced_repeat_ratio(self.rows(ratios), ["a", "b"], len(ratios))

        self.assertIsNone(summary([0.5])["wall"]["median_ratio"])
        self.assertEqual(summary([0.5] * 10)["status"], "insufficient_data")
        six = summary([0.5] * 12 + [20.0])
        self.assertEqual(six["status"], "interval")
        self.assertEqual((six["cycles"], six["unpaired_repeats"]), (6, 1))
        self.assertEqual(six["coverage_lower_bound"], 62 / 64)
        self.assertAlmostEqual(six["wall"]["ci_high"], 0.5)
        self.assertFalse(six["wall"]["crosses_unity"])
        self.assertTrue(six["cpu"]["crosses_unity"])
        nine = summary([x for x in range(1, 10) for _ in range(2)])
        self.assertAlmostEqual(nine["wall"]["ci_low"], 2.0)
        self.assertAlmostEqual(nine["wall"]["ci_high"], 8.0)

    def test_fixed_position_cost_cancels_in_both_metrics(self) -> None:
        rows = self.rows([0.75] * 12)
        for row in rows:
            if row["order_position"] == 0:
                row["process_ms"] *= 2
            else:
                row["cpu_ms"] *= 4
        report = qual.balanced_repeat_ratio(rows, ["a", "b"], 12)
        self.assertAlmostEqual(report["wall"]["median_ratio"], 0.75)
        self.assertFalse(report["wall"]["crosses_unity"])
        self.assertAlmostEqual(report["cpu"]["median_ratio"], 1.0)
        self.assertTrue(report["cpu"]["crosses_unity"])

    def test_incomplete_or_misordered_rows_do_not_form_cycles(self) -> None:
        for change, status in [
            (dict(ok=False), "incomplete_data"),
            (dict(step_index=1), "invalid_schedule"),
            (dict(order_position=False), "invalid_schedule"),
            (dict(unit="vm-entry"), "invalid_schedule"),
            (dict(order_position=1), "invalid_schedule"),
            (dict(cpu_ms=0), "invalid_timing"),
        ]:
            with self.subTest(change=change):
                rows = self.rows([0.8] * 14)
                rows[2].update(change)
                report = qual.balanced_repeat_ratio(rows, ["a", "b"], 14)
                self.assertEqual(report["status"], status)
                self.assertIsNone(report["wall"])
        rows = self.rows([0.8] * 14)
        rows[2], rows[3] = rows[3], rows[2]
        self.assertEqual(qual.balanced_repeat_ratio(rows, ["a", "b"], 14)["status"],
                         "invalid_schedule")


class JitPhaseSummaryTests(unittest.TestCase):
    def test_jit_phases_keep_reports_separate_from_timings(self) -> None:
        snapshot = dict(policy="AllowNative", status="returned", run_ok=True, cache=True,
                        returned=9, deoptimized=1, code_bytes=128, typed_facts=2,
                        cache_verified_functions=2)
        disabled = dict(policy="Disabled", status="disabled", run_ok=True, cache=False,
                        returned=0, deoptimized=0, code_bytes=0, typed_facts=2,
                        cache_verified_functions=0)
        for mode, active, other in [
            ("verum-jit", "native-permitted", "tier0"),
            ("verum-jit-vs-bun", "verum", "bun"),
        ]:
            with self.subTest(mode=mode):
                manifest = dict(kind="manifest", mode=mode, unit="process", repeats=4,
                                cases=["calibration-calls"], runtimes=[active, other])
                base = dict(kind="sample", case="calibration-calls", runtime=active,
                            engine_kind="verum", requested_jit="allow-native", ok=True,
                            process_ms=10, cpu_ms=9)
                records = [
                    manifest,
                    dict(base, phase="clean", observed_jit=dict(
                        snapshot, status="code_no_exit", returned=0, deoptimized=0)),
                    dict(base, phase="repeat", step_index=1, observed_jit=snapshot),
                    dict(base, phase="repeat", step_index=2, observed_jit=snapshot),
                    dict(base, phase="repeat", step_index=3, ok=False, timeout_s=5),
                    dict(base, phase="repeat", step_index=4, ok=False, jit_error="duplicate"),
                    dict(base, phase="edit", observed_jit=dict(
                        snapshot, status="deoptimized_only", returned=0)),
                    dict(base, phase="repeat-edit", ok=False, observed_jit=None),
                ]
                if other == "tier0":
                    records.append(dict(base, runtime=other, requested_jit="disabled",
                                        phase="clean", observed_jit=disabled))
                else:
                    records.append(dict(kind="sample", case="calibration-calls",
                                        runtime=other, engine_kind="bun", phase="clean", ok=True))
                summary = qual.summarize_bundle(dict(records=records))
                sides = summary["cases"]["calibration-calls"]["runtimes"]
                self.assertEqual(sides[active]["repeat_count"], 2)
                self.assertEqual(sides[active]["jit_by_phase"], {
                    "clean": dict(valid=1, missing=0, invalid=0, statuses={"code_no_exit": 1}),
                    "repeat": dict(valid=2, missing=1, invalid=1, statuses={"returned": 2}),
                    "edit": dict(valid=1, missing=0, invalid=0, statuses={"deoptimized_only": 1}),
                    "repeat-edit": dict(valid=0, missing=0, invalid=1, statuses={}),
                })
                if other == "tier0":
                    self.assertEqual(sides[other]["jit_by_phase"], {
                        "clean": dict(valid=1, missing=0, invalid=0, statuses={"disabled": 1})
                    })
                else:
                    self.assertNotIn("jit_by_phase", sides[other])

    def test_jit_snapshot_validation_is_bound_to_policy(self) -> None:
        row = dict(phase="clean", engine_kind="verum", requested_jit="allow-native")
        report = dict(policy="AllowNative", status="no_cache", run_ok=True, cache=False,
                      returned=0, deoptimized=0, code_bytes=0, typed_facts=2,
                      cache_verified_functions=0)
        rows = [
            row,
            dict(row, observed_jit=report),
            dict(row, observed_jit=dict(report, status="returned")),
            dict(row, observed_jit=report, requested_jit="disabled"),
            dict(row, observed_jit=report, engine_kind="bun"),
            dict(row, observed_jit=report, jit_error="duplicate"),
        ]
        self.assertEqual(qual.summarize_jit_by_phase(rows, "allow-native"), {
            "clean": dict(valid=1, missing=1, invalid=4, statuses={"no_cache": 1})
        })
        plain = qual.summarize_bundle(make_valid_bundle())
        for case in plain["cases"].values():
            for rt in case["runtimes"].values():
                self.assertNotIn("jit_by_phase", rt)


if __name__ == "__main__":
    unittest.main()
