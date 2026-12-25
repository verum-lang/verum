import subprocess
import sys
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import measure_script_runtime as bench


class RuntimeMeasurementTests(unittest.TestCase):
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


if __name__ == "__main__":
    unittest.main()
