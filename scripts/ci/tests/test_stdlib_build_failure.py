"""Source annotations must not turn a failed precompile into evidence of completeness."""

import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest


REPORT = Path(__file__).resolve().parents[1] / "report_stdlib_failure.py"


class FailedBuild(unittest.TestCase):
    def setUp(self):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name).resolve()
        self.file = self.root / "core" / "sys" / "io.vr"
        self.file.parent.mkdir(parents=True)
        self.file.touch()

    def run_report(self, lines):
        (self.root / "build.log").write_text("\n".join(lines), encoding="utf-8")
        result = subprocess.run(
            [sys.executable, "-B", REPORT, "build.log", "--output", "report.json",
             "--summary", "summary.md"],
            cwd=self.root, check=True, capture_output=True, text=True,
        )
        report = json.loads((self.root / "report.json").read_text())
        self.assertEqual((report["build"], report["coverage"]), ("failed", "unknown"))
        self.assertIn("coverage is unknown", (self.root / "summary.md").read_text())
        return report, result.stdout

    def test_preserves_independent_failures_and_deduplicates_cargo_context(self):
        first = f"compiling stdlib bodies for core.sys: missing function at {self.file}:316:48"
        second = f"compiling stdlib bodies for core.sys.linux: missing type at {self.file}:304:24"
        report, output = self.run_report([
            "  [stdlib-body-error] core.sys: " + first,
            "  [stdlib-body-error] core.sys.linux: " + second,
            "    1: " + first, "  " + second,
        ])
        self.assertEqual(report["reported_modules"], ["core.sys", "core.sys.linux"])
        self.assertEqual([d["line"] for d in report["diagnostics"]], [316, 304])
        self.assertIn("file=core/sys/io.vr,line=316,col=48", output)
        self.assertEqual(output.count("::error "), 2)

    def test_semantic_ranges_escaping_and_outside_paths(self):
        outside = self.root / "other.vr"
        outside.touch()
        report, output = self.run_report([
            f"core.sys ({self.file}): {self.file}:4:2-5:3: E400 failure %0A",
            f"compiling stdlib bodies for core.sys: other at {outside}:2:1",
        ])
        first, second = report["diagnostics"]
        self.assertEqual(first["stage"], "typecheck")
        self.assertIn("line=4,col=2", output)
        self.assertIn("failure %250A", output)
        self.assertNotIn("path", second)
        self.assertNotIn(str(outside), output)

    def test_failure_without_location_or_valid_module_stays_unknown(self):
        report, output = self.run_report([
            "error: linking failed", "[stdlib-body-error] core.x: compiling stdlib bodies for core.y: bad",
        ])
        self.assertEqual(report["reported_modules"], [])
        self.assertEqual(output, "")

    def test_json_is_not_limited_to_first_ten_annotations(self):
        report, output = self.run_report([
            f"compiling stdlib bodies for core.sys: issue {number}" for number in range(13)
        ])
        self.assertEqual(len(report["diagnostics"]), 13)
        self.assertEqual(report["reported_modules"], ["core.sys"])
        self.assertEqual(output.count("::error "), 10)
