"""Verify the source transformations, balanced schedule and paired measurements."""
from collections import Counter
from contextlib import redirect_stderr
from io import StringIO
from itertools import permutations
import json
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import measure_vbc_calls as bench


class CalibrationTests(unittest.TestCase):
    def test_inline_preserves_program_and_recurrence(self):
        programs, expected = bench.sources(2, 3, 20)
        self.assertEqual(expected, b"7838\n")
        self.assertEqual(bench.oracle(2, 3, 40), b"25943\n")
        self.assertEqual(programs["call"], bench.calibration(2, 3, 20, False)[0]["main.vr"])
        self.assertEqual(programs["call"].count("fn trim_"), 6)
        leaf, full = programs["leaf_inline"], programs["all_inline"]
        self.assertEqual(leaf.split("fn main()")[1], programs["call"].split("fn main()")[1])
        self.assertEqual(leaf.count("public fn reading"), 2)
        self.assertNotIn("reading", full)
        self.assertEqual(full.count("fn "), 1)
        for text in (leaf, full):
            self.assertNotIn("trim_", text)
            self.assertEqual(text.count("if "), 6)
            self.assertEqual(text.count("total = (total + "), 2)
        self.assertIn("let v1_3 = if v1_2 > 397 { v1_2 - 1 } else { v1_2 + 5 };", full)
        self.assertIn("total = (total + v1_3) % 1000003;", full)

    def test_drift_between_oracle_and_calibration_fails(self):
        with patch.object(bench, "oracle", return_value=b"0\n"), self.assertRaises(ValueError):
            bench.sources(2, 3, 20)

    def test_mirrored_permutations_for_each_complete_block(self):
        jobs = list(bench.schedule(20, 40, 2))
        self.assertEqual(len(jobs), 6 * 13)
        self.assertEqual(len(set(jobs)), len(jobs))
        for block in (1, 7):
            orders = []
            for r in range(block, block + 6):
                runs = [(n, v) for k, n, v in jobs if k == r]
                first, second = (20, 40) if r % 2 else (40, 20)
                self.assertEqual([n for n, _ in runs], [first] * 3 + [second] * 3)
                large = tuple(v for n, v in runs if n == 40)
                self.assertEqual(tuple(v for n, v in runs if n == 20), large[::-1])
                orders.append(large)
            self.assertCountEqual(orders, permutations(bench.VARIANTS))

    def test_pair_within_round_before_aggregating(self):
        # The difference of the medians is 50. The median paired difference is 0.
        args = SimpleNamespace(blocks=1, small=1, large=2, channels=1, stages=1)
        slopes = dict(call=[0, 0, 0, 100, 100, 100], leaf_inline=[0, 0, 100, 0, 0, 100],
                      all_inline=[0] * 6)
        rows = []
        for r, n, variant in bench.schedule(1, 2, 1):
            ms = slopes[variant][r - 1] if r and n == 2 else 0
            rows.append(dict(round=r, n=n, variant=variant, process_ms=ms, cpu_ms=ms, route_ms=ms))
        delta = bench.summarize(rows, args)["cpu_ms"]["call_minus_leaf_inline"]
        self.assertEqual(delta["slope_ns_per_stage"]["median"], 0)
        self.assertEqual(delta["slope_ns_per_stage"]["samples"], [0, 0, -1e8, 1e8, 1e8, 0])
        rows[-1]["cpu_ms"] = None
        with self.assertRaisesRegex(ValueError, "incomplete samples"):
            bench.summarize(rows, args)


class DriverTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.output = self.root / "result.json"
        self.argv = ["--verum", sys.executable, "--work-dir", str(self.root),
                     "--output", str(self.output), "--channels", "2", "--stages", "3",
                     "--small", "20", "--large", "40"]
        self.homes = Counter()
        self.fault = None

    def child(self, cmd, cwd, home, timeout):
        self.assertEqual(cmd[1:], ["run", "--interp", "--timings", "main.vr"])
        self.assertTrue(home.is_dir())
        self.assertEqual(cwd.parent, home.parent)
        self.assertNotEqual(cwd, home)
        script = (cwd / "main.vr").read_text()
        n = 20 if "stamp < 20" in script else 40
        stdout = b"7838\n" if n == 20 else b"25943\n"
        r = self.homes[home]
        self.homes[home] += 1
        route = "CachedVbc" if r else "Interpreter"
        # All variants have different fixed costs. Each removed source call
        # saves 100 ns in this model, independently of the cold start.
        calls = 8 if "trim_" in script else 2 if "reading" in script else 0
        ms = 200 if not r else 1 + calls + n * (1 + calls) / 10000
        row = dict(rc=0, cpu_ms=ms, process_ms=ms + 3)
        if self.fault == "cpu":
            row["cpu_ms"] = None
        if self.fault == "cold":
            route = "CachedVbc"
        if r:
            if self.fault == "timeout":
                raise bench.ChildTimeout()
            if self.fault == "exit":
                row["rc"] = 1
            if self.fault == "stdout":
                stdout += b"extra\n"
            if self.fault == "miss":
                route = "Interpreter"
            if self.fault == "source":
                (cwd / "main.vr").write_bytes(b"changed")
        stderr = f"Run route {route} (script preparation through VM execution) {ms} ms\n".encode()
        if r and self.fault == "duplicate":
            stderr *= 2
        if r and self.fault == "scope":
            stderr = stderr.replace(b"script", b"project")
        if r and self.fault == "missing":
            stderr = b""
        return row, stdout, stderr

    def run_driver(self, success):
        with patch.object(bench, "observe", self.child), redirect_stderr(StringIO()):
            self.assertEqual(bench.main(self.argv), 0 if success else 1)
        report = json.loads(self.output.read_text(encoding="utf-8"))
        self.assertIs(report["ok"], success)
        return report

    def test_paired_slopes_exclude_cold_and_normalize_by_removed_calls(self):
        report = self.run_driver(True)
        self.assertEqual(len(report["rows"]), 42)
        self.assertEqual(len(self.homes), 6)
        self.assertEqual(set(self.homes.values()), {7})
        self.assertEqual(len(report["sources"]), 6)
        self.assertEqual(Counter(r["route"] for r in report["rows"]), {"Interpreter": 6, "CachedVbc": 36})
        for table in report["summary"].values():
            for key in ("call_minus_leaf_inline", "leaf_inline_minus_all_inline", "call_minus_all_inline"):
                values = table[key]["slope_ns_per_removed_source_call"]
                self.assertAlmostEqual(values["median"], 100)
                self.assertEqual(values["positive"], 6)
            self.assertAlmostEqual(table["leaf_inline_minus_all_inline"]["slope_ns_per_stage"]["median"],
                                   100 / 3)

    def test_no_cpu_measurements_without_wait4(self):
        self.fault = "cpu"
        summary = self.run_driver(True)["summary"]
        self.assertIsNone(summary["cpu_ms"])
        self.assertIn("call", summary["process_ms"])

    def test_failures_do_not_leave_successful_summary(self):
        for self.fault in ("cold", "exit", "stdout", "miss", "duplicate", "scope", "missing",
                           "timeout", "source"):
            with self.subTest(fault=self.fault):
                self.output.write_text('{"ok": true, "summary": {}}')
                report = self.run_driver(False)
                self.assertNotIn("summary", report)
                self.assertFalse(report["rows"][-1]["ok"])
                self.assertIn("error", report)
                self.assertEqual(len(report["rows"]), 1 if self.fault == "cold" else 7)

    def test_executable_drift_discards_the_entire_summary(self):
        digest = bench.digest
        executable = Path(sys.executable).resolve()

        def observed_digest(path):
            if path == executable and self.homes:
                return "0" * 64
            return digest(path)

        with patch.object(bench, "digest", observed_digest):
            report = self.run_driver(False)
        self.assertEqual(len(report["rows"]), 42)
        self.assertIn("executable changed", report["error"])
        self.assertNotIn("summary", report)

    def test_invalid_inputs_fail_before_launch(self):
        for flag, value in (("--blocks", "0"), ("--stages", "-1"), ("--large", "20"),
                            ("--output", sys.executable), ("--verum", str(self.root))):
            with self.subTest(flag=flag), redirect_stderr(StringIO()), self.assertRaises(SystemExit):
                bench.main(self.argv + [flag, value])


if __name__ == "__main__":
    unittest.main()
