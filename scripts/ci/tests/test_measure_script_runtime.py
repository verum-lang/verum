import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import measure_script_runtime as bench


class RuntimeMeasurementTests(unittest.TestCase):
    def test_archive_load_preserves_each_owner_wave_and_its_own_clock(self):
        trace = (b"[loadcost] phase_type_check: 5.1 ms total\n"
                 b"[loadcost]   decode_entries   3.0 ms\n"
                 b"[loadcost]   (unaccounted)    2.1 ms\n"
                 b"[loadcost] apply_lazy_with_types: 2.0 ms total\n"
                 b"[loadcost]   tc_stdlib_types_for_module   1.5 ms\n"
                 b"[loadcost]   decode_entries   0.6 ms\n"
                 b"[loadcost]   decode_extra_owners   0.4 ms\n"
                 b"[loadcost]   decode_extra_owners   0.3 ms\n"
                 b"[loadcost]   merge_bodies   0.7 ms\n"
                 b"[loadcost]   (unaccounted)   0.0 ms\n")
        result = bench.archive_load_breakdown(trace, cached=False)
        self.assertEqual(result["elapsed_ms"], 2.0)
        self.assertFalse(result["empty_wanted"])
        self.assertEqual(result["stages_ms"]["decode_entries"], [0.6])
        self.assertEqual(result["stages_ms"]["decode_extra_owners"], [0.4, 0.3])
        self.assertNotIn("types_import", result["stages_ms"])
        with self.assertRaises(RuntimeError):
            bench.archive_load_breakdown(trace, cached=True)
        for bad in (trace + trace, trace.rsplit(b"[loadcost]", 1)[0],
                    trace.replace(b"0.3 ms", b"NaN ms"),
                    trace.replace(b"2.0 ms total", b"two seconds"),
                    trace.replace(b"types:", b"types (empty wanted):")):
            with self.subTest(trace=bad), self.assertRaises(RuntimeError):
                bench.archive_load_breakdown(bad, cached=False)

    def test_no_trace_is_distinct_from_an_empty_library_request(self):
        self.assertIsNone(bench.archive_load_breakdown(b"", cached=False))
        trace = (b"[loadcost] apply_lazy_with_types (empty wanted): 0.0 ms total\n"
                 b"[loadcost]   (unaccounted)   0.0 ms\n")
        self.assertEqual(bench.archive_load_breakdown(trace, cached=False),
                         {"empty_wanted": True, "elapsed_ms": 0.0, "stages_ms": {}})

    def test_startup_breakdown_counts_every_nanosecond_once(self):
        for project in (False, True):
            for cached in (False, True):
                with self.subTest(project=project, cached=cached):
                    stages = ["main", "arguments_begin", "arguments_end", "runtime_begin",
                              "runtime_ready", "worker_spawn", "worker_start"]
                    if not project:
                        stages += ["lookup_begin", "lookup_end", "admission_end"]
                    if cached:
                        stages += ["dispatch_begin", "dispatch_ready"]
                    stages += ["vm_begin", "constructors_begin", "entry_call", "entry_return"]
                    if not project:
                        stages += ["cached_return"] if cached else [
                            "compiled_return", "publication_begin", "publication_end"]
                    stages += ["worker_return", "main_return"]
                    route = ("Project" if project else "") + ("CachedVbc" if cached else "Interpreter")
                    rows = [f"[startup] {name} {i*i}" for i, name in enumerate(stages, 1)]
                    marker = f"  Run route {route} (through VM execution) 0.001 ms"
                    rows.insert(-2, marker)
                    trace = "\n".join(rows).encode()
                    elapsed = len(stages)**2
                    kwargs = dict(project=project, cached=cached, process_ns=elapsed + 123)
                    result = bench.startup_breakdown(trace, **kwargs)
                    self.assertEqual(result["route"], route)
                    self.assertEqual("lookup_end" in result["intervals_ending_at_ns"], not project)
                    phases = result["phases_ns"]
                    vm = stages.index("vm_begin") + 1
                    self.assertEqual(phases, {
                        "before_vm": vm**2, "vm_setup": 2*vm + 1, "constructors": 2*vm + 3,
                        "entry": 2*vm + 5, "after_entry": elapsed - (vm + 3)**2, "outside_trace": 123,
                    })
                    self.assertEqual(sum(phases.values()), result["process_ns"])
                    for bad in (trace.replace(route.encode(), b"CompiledAot"), marker.encode(),
                                trace + b"\n" + marker.encode(), trace.replace(marker.encode(), b""),
                                trace.replace(b"[startup] vm_begin", b"[startup] entry_return")):
                        with self.assertRaises(RuntimeError):
                            bench.startup_breakdown(bad, **kwargs)
                    with self.assertRaises(RuntimeError):
                        bench.startup_breakdown(trace, project=project, cached=cached, process_ns=elapsed - 1)

    def test_startup_intervals_are_consecutive_and_route_specific(self):
        self.assertIsNone(bench.startup_intervals(b"legacy\n", False))
        for cached in (False, True):
            stages = ["main", "arguments_begin", "arguments_end", "runtime_begin",
                      "runtime_ready", "worker_spawn", "worker_start", "lookup_begin",
                      "lookup_end", "admission_end"]
            if cached:
                stages += ["dispatch_begin", "dispatch_ready"]
            stages += ["vm_begin", "constructors_begin", "entry_call", "entry_return"]
            stages += ["cached_return"] if cached else ["compiled_return", "publication_begin", "publication_end"]
            stages += ["worker_return", "main_return"]
            rows = [f"[startup] {key} {i*i}".encode() for i, key in enumerate(stages, 1)]
            trace = b"\n[vm] trace\n".join(rows)
            result = bench.startup_intervals(trace, cached)
            self.assertEqual(sum(result.values()), len(stages)**2)
            self.assertEqual(result["entry_return"], 2 * stages.index("entry_return") + 1)
            with self.assertRaises(RuntimeError):
                bench.startup_intervals(trace, not cached)
            for bad in [rows[:-1], rows + rows, rows[::-1],
                        [*rows[:-2], b"[startup] script_exit 900"],
                        [*rows[:8], b"[startup] lookup_skipped 81", *rows[9:]],
                        [*rows[:-1], b"[startup] main_return 0"],
                        [*rows[:-1], b"[startup] main_return 1ms"]]:
                with self.assertRaises(RuntimeError):
                    bench.startup_intervals(b"\n".join(bad), cached)

    def test_import_profiles_require_one_valid_cold_measurement(self):
        route = b"Running hello.vr (interpreter)\n"
        marker = b"[loadcost]     prep_imports              163.4 ms (inputs=2)\n"

        def profile(stderr, stdout=b"hello\n", status=0):
            child = subprocess.CompletedProcess([], status, stdout, stderr)
            with patch.object(bench.subprocess, "run", return_value=child) as run:
                value = bench.measure_imports("verum", Path.cwd(), 10)
                self.assertEqual(run.call_args.kwargs["env"]["VERUM_TRACE_LOADCOST"], "1")
                return value

        self.assertEqual(profile(route + marker), 163.4)
        for bad in [route, route + marker * 2, route + marker.replace(b"163.4", b"-1.0"),
                    route.replace(b"interpreter", b"cached VBC") + marker]:
            with self.assertRaises(RuntimeError):
                profile(bad)
        with self.assertRaises(RuntimeError):
            profile(route + marker, b"wrong\n")
        with self.assertRaises(RuntimeError):
            profile(route + marker, status=1)

    def sample(self, stdout, route=b"Running loop.vr (cached VBC)", status=0):
        child = subprocess.CompletedProcess([], status, stdout, route)
        with patch.object(bench.subprocess, "run", return_value=child):
            return bench.measure(Path("verum"), Path.cwd(), "loop", True, 534766, 1)

    def test_measures_the_verified_loop(self):
        self.assertEqual(bench.expected_value(), 534766)
        self.assertEqual(self.sample(b"534766 80000000\n"), 400)

    def test_failed_or_unconfirmed_runs_do_not_become_samples(self):
        for output in [b"", b"534766 0\n", b"534767 80000000\n", b"534766 80000000\nextra"]:
            with self.subTest(output=output), self.assertRaises(RuntimeError):
                self.sample(output)
        for route in [b"", b"Running loop.vr (interpreter)", b"Running other.vr (cached VBC)",
                      b"Running loop.vr (cached VBC)\nRunning loop.vr (interpreter)"]:
            with self.subTest(route=route), self.assertRaises(RuntimeError):
                self.sample(b"534766 80000000\n", route=route)
        with self.assertRaises(RuntimeError):
            self.sample(b"534766 80000000\n", status=1)

    def test_statistics_preserve_raw_order(self):
        samples = list(range(100, 0, -1))
        result = bench.distribution(samples)
        self.assertEqual(result["median"], 50.5)
        self.assertEqual(result["p95"], 95)
        self.assertEqual(result["samples"][0], 100)

    def test_trace_observes_a_real_child_and_keeps_measurements_separate(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "run").write_text("""
import os, sys
from pathlib import Path
tracing = "--timings" in sys.argv
assert tracing == ("VERUM_TRACE_PHASES" in os.environ)
assert tracing == ("VERUM_TRACE_ACCEPT" in os.environ)
mark = Path("seen")
route = "cached VBC" if mark.exists() else "interpreter"
print(f"Running hello.vr ({route})", file=sys.stderr, flush=True)
if tracing:
    print("x" * 100000, file=sys.stderr)
    payload = Path(".verum/script-cache/entry/cog.vbc")
    payload.parent.mkdir(parents=True, exist_ok=True)
    payload.write_bytes(b"payload")
    payload.with_name("meta.toml").write_bytes(b"aux")
print("hello", flush=True)
mark.touch()
""", encoding="utf-8")
            for cached in (False, True):
                trace = bench.trace_startup(sys.executable, root, cached, 10)
                self.assertEqual(trace["cached"], cached)
                self.assertEqual(trace["cached_payload_bytes"], [7])
                self.assertEqual(len(trace["stderr"][1]), 100000)
                self.assertGreater(trace["first_stdout_ms"], 0)
                self.assertGreater(trace["first_stderr_ms"], 0)
                self.assertGreater(trace["process_ms"], 0)
                if bench.resource:
                    self.assertGreaterEqual(trace["child_cpu_ms"], 0)
            cpu = []
            self.assertGreater(bench.measure(sys.executable, root, "hello", True, 0, 10, cpu), 0)
            if bench.resource:
                self.assertEqual(len(cpu), 1)
                self.assertGreaterEqual(cpu[0], 0)
            with patch.object(bench, "resource", None):
                missing = []
                bench.measure(sys.executable, root, "hello", True, 0, 10, missing)
                self.assertEqual(missing, [])
            with self.assertRaises(RuntimeError):
                bench.trace_startup(sys.executable, root, False, 10)

    def test_packaged_trace_requires_one_correct_route_and_exact_result(self):
        cold = b"  Run route Interpreter (script preparation through VM execution) 510.241 ms\n"
        warm = cold.replace(b"Interpreter", b"CachedVbc")

        def validate(stderr, cached=False, rc=0, stdout=b"hello, script 6\n"):
            bench.validate_packaged_trace(subprocess.CompletedProcess([], rc, stdout, stderr), cached)

        validate(cold)
        validate(warm, cached=True)
        for stderr in [b"", b"Running entry.vr (interpreter)\n", warm, cold * 2, cold + warm,
                       cold.replace(b"Interpreter", b"InterpreterExtra")]:
            with self.subTest(stderr=stderr), self.assertRaises(RuntimeError):
                validate(stderr)
        with self.assertRaises(RuntimeError):
            validate(cold, cached=True)
        with self.assertRaises(RuntimeError):
            validate(warm, cached=True, rc=1)
        for wrong in [b"hello, script 5\n", b"hello, script 6", b"hello, script 6\nextra"]:
            with self.assertRaises(RuntimeError):
                validate(cold, stdout=wrong)

    def test_packaged_pair_uses_its_own_home_and_the_real_release_source(self):
        from check_packaged_script import SCRIPT
        homes = []
        trace = bench.trace_startup

        def observe(exe, root, cached, timeout, *, packaged):
            if not packaged:
                return {"cached": cached}
            homes.append(root)
            self.assertEqual((root / "entry.vr").read_bytes(), SCRIPT.encode("utf-8"))
            self.assertFalse((root / "hello.vr").exists())
            (root / "run").write_text(r"""
import os, sys
from pathlib import Path
assert Path(os.environ["HOME"]).samefile(Path.cwd())
assert sys.argv[1:] == ["--interp", "--timings", "entry.vr", "--", "hello, script"]
payload = Path(".verum/script-cache/entry/cog.vbc")
route = "CachedVbc" if payload.exists() else "Interpreter"
payload.parent.mkdir(parents=True, exist_ok=True)
payload.write_bytes(b"packaged")
print("first", file=sys.stderr)
print(f"  Run route {route} (script preparation through VM execution) 1.000 ms", file=sys.stderr)
print("last", file=sys.stderr)
sys.stdout.buffer.write(b"hello, script 6\n")
""", encoding="utf-8")
            return trace(exe, root, cached, timeout, packaged=True)

        with tempfile.TemporaryDirectory() as tmp, patch.object(bench, "resource", None), \
                patch.object(bench, "measure", return_value=1), \
                patch.object(bench, "trace_startup", side_effect=observe) as traced:
            args = SimpleNamespace(verum=[Path(sys.executable)], work_dir=tmp, cold=1, warm=1,
                                   loops=1, timeout=10, import_samples=0, trace_startup=True)
            default = bench.run(args)
            self.assertNotIn("packaged_script_trace", default["artifacts"][0])
            self.assertNotIn("packaged_script", default["source"])
            args.trace_packaged_script = True
            result = bench.run(args)
            self.assertEqual(result["source"]["packaged_script"], SCRIPT)
            self.assertEqual(len(homes), 2)
            self.assertEqual(homes[0], homes[1])
            self.assertNotEqual(homes[0], traced.call_args_list[-3].args[1])
            pair = result["artifacts"][0]["packaged_script_trace"]
            self.assertEqual([t["cached"] for t in pair], [False, True])
            for t in pair:
                self.assertEqual(t["cached_payload_bytes"], [8])
                self.assertEqual(t["stderr"][::2], ["first", "last"])
                self.assertGreater(t["first_stdout_ms"], 0)
                self.assertGreater(t["process_ms"], 0)

    def test_trace_reaps_a_stalled_child(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "run").write_text("import time\ntime.sleep(30)\n", encoding="utf-8")
            with self.assertRaises(subprocess.TimeoutExpired):
                bench.trace_startup(sys.executable, root, False, 0.1)


if __name__ == "__main__":
    unittest.main()
