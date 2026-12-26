import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import measure_script_runtime as bench


class RuntimeMeasurementTests(unittest.TestCase):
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

    def test_trace_reaps_a_stalled_child(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "run").write_text("import time\ntime.sleep(30)\n", encoding="utf-8")
            with self.assertRaises(subprocess.TimeoutExpired):
                bench.trace_startup(sys.executable, root, False, 0.1)


if __name__ == "__main__":
    unittest.main()
