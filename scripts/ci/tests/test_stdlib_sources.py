#!/usr/bin/env python3
"""Exercise the source gate against a controlled Verum CLI protocol."""

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

CI = Path(__file__).resolve().parents[1]
SCRIPT = CI / "check_stdlib_sources.py"
MAKEFILE = CI.parents[1] / "Makefile"


class StdlibSources(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix="source gate ")
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name).resolve()
        self.root = self.cwd / "small tree"
        self.root.mkdir()
        # Python stands in for the built binary. Its script is the CLI subcommand.
        (self.cwd / "check").write_text(
            """import sys, time
from pathlib import Path
assert sys.argv[1:-1] == ["--parse-only", "--color", "never"]
path = Path(sys.argv[-1])
assert path.is_absolute()
with open("calls", "a") as log:
    print(path.name, file=log)
mode = path.stem
if mode == "legacy":
    print("error: [ATS-V ATS-V-AP-041] VacuousContract (in X): 14 vacuous or tautological contract(s): ...")
    print(f"  --> {path}:5:7")
    print("error: [ATS-V ATS-V-AP-043] BareBoolWitnessField (in X): 2 bare-bool witness field(s) ...")
    print("error: compilation failed with 2 errors")
    sys.exit(101)
if mode == "current":
    for code in ["041", "043", "041"]:
        print(f"error<ATS-V-AP-{code}>: contract excerpt is not evidence of a count", file=sys.stderr)
        print(f"  --> {path}:17:4", file=sys.stderr)
    print("error<E400>: ordinary type error", file=sys.stderr)
    print("error: compilation failed with 4 errors", file=sys.stderr)
    sys.exit(101)
if mode == "panic":
    print("thread 'main' panicked at file.rs:17")
    sys.exit(101)
if mode == "partial":
    print("error<E315>: first")
    print("error: compilation failed with 7 errors")
    sys.exit(101)
if mode == "uncounted":
    print("error: [ATS-V ATS-V-AP-041] VacuousContract (in X): unknown group size")
    sys.exit(101)
if mode == "hang":
    time.sleep(15)
if mode == "silent":
    sys.exit(0)
if mode == "contradiction":
    print("error<ATS-V-AP-041>: no success")
if mode == "drift":
    path.write_text("different source")
if mode == "extra":
    path.with_name("new.vr").touch()
print(f"    Finished parsing {path} in 0.03s")
""", encoding="utf-8")

    def files(self, *names):
        for name in names:
            target = self.root / name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.touch()

    def invoke(self, *args):
        return subprocess.run(args, cwd=self.cwd, text=True, capture_output=True, timeout=20)

    def report(self, expected, *extra):
        proc = self.invoke(sys.executable, SCRIPT, "--verum", sys.executable,
                           "--root", self.root, *extra)
        self.assertEqual(proc.returncode, expected, proc.stderr)
        return json.loads(proc.stdout)

    def test_mixed_diagnostics_are_per_source(self):
        self.files("legacy.vr", ".hidden/current.vr", "empty file.vr", "nested/legacy.vr", "other.md")
        data = self.report(1)
        self.assertTrue(data["complete"])
        self.assertEqual(data["source_files"], 4)
        self.assertIsNone(data["archive_modules"])
        self.assertEqual(data["statuses"], dict(diagnostic=3, passed=1))
        self.assertEqual(data["diagnostic_counts"],
                         {"ATS-V-AP-041": 30, "ATS-V-AP-043": 5, "E400": 1})
        self.assertEqual(len(data["results"]), 4)
        first = data["results"][0]
        self.assertEqual(first["path"], ".hidden/current.vr")
        self.assertEqual(first["diagnostics"][0]["line"], 17)
        self.assertEqual(first["diagnostics"][0]["column"], 4)
        self.assertEqual(len((self.cwd / "calls").read_text().splitlines()), 4)

    def test_abnormal_processes_and_incomplete_outputs_never_pass(self):
        self.files("partial.vr", "uncounted.vr", "panic.vr", "silent.vr",
                   "contradiction.vr", "hang.vr", "current.vr", "last.vr")
        data = self.report(2, "--timeout", "1.5")
        self.assertFalse(data["complete"])
        self.assertEqual(data["statuses"], dict(process_error=1, timeout=1, invalid_output=4,
                                                 diagnostic=1, passed=1))
        self.assertEqual(len(data["results"]), 8)

    def test_missing_empty_and_changing_trees(self):
        self.assertFalse(self.report(2)["complete"])
        self.root.rmdir()
        self.assertFalse(self.report(2)["complete"])
        self.files("drift.vr", "extra.vr")
        data = self.report(2)
        self.assertFalse(data["complete"])
        self.assertEqual(data["statuses"], {"passed": 2})
        self.assertTrue(data["errors"])

    def test_missing_executable_and_invalid_options(self):
        self.files("example.vr")
        result = self.invoke(sys.executable, SCRIPT, "--verum", self.cwd / "missing",
                             "--root", self.root)
        self.assertEqual(result.returncode, 2)
        data = json.loads(result.stdout)
        self.assertFalse(data["complete"])
        self.assertEqual(data["statuses"], {"not_run": 1})
        for args in [("--timeout", "0"), ("--timeout", "inf"), ("--output", self.root / "example.vr")]:
            result = self.invoke(sys.executable, SCRIPT, "--verum", sys.executable,
                                 "--root", self.root, *args)
            self.assertEqual(result.returncode, 2)
        self.assertFalse((self.cwd / "calls").exists())

    def test_fatal_signal_and_uncoded_diagnostic(self):
        sys.path.insert(0, str(CI))
        try:
            from check_stdlib_sources import classify
        finally:
            sys.path.pop(0)
        self.assertEqual(classify("x", -11, "error<E400>: x"), {"status": "signal", "signal": 11})
        result = classify("x", 101, "error: cannot parse\n --> x:42:1\n")
        self.assertEqual(result["status"], "diagnostic")
        self.assertIsNone(result["diagnostics"][0]["code"])
        result = classify("x", 101, "error<ATS-V-AP-041>: 999 is only an excerpt\n"
                          "  3 │ error<ATS-V-AP-043>: not a diagnostic\n"
                          "error: compilation failed with 1 error\n")
        self.assertEqual(result["status"], "diagnostic")
        self.assertEqual(len(result["diagnostics"]), 1)
        self.assertEqual(result["diagnostics"][0]["count"], 1)
        self.assertEqual(result["diagnostics"][0]["code"], "ATS-V-AP-041")

    def test_help_and_rule_links_belong_to_one_diagnostic(self):
        sys.path.insert(0, str(CI))
        try:
            from check_stdlib_sources import classify
        finally:
            sys.path.pop(0)
        link = "https://verum-lang.org/docs/architecture-types/anti-patterns/#ap-041"
        result = classify("x", 101, "error<ATS-V-AP-041>: tautology\n"
                          "  --> x:5:13\n  5 │ help: excerpt\n"
                          f"  note: docs: {link}\n  help: state a consequence\n"
                          "error<E434>: unavailable\n  --> x:8:3\n"
                          "  help: select an implementation\n"
                          "error: compilation failed with 2 errors\n")
        first, second = result["diagnostics"]
        self.assertEqual(first["documentation"], link)
        self.assertEqual(first["help"], ["state a consequence"])
        self.assertEqual(second["help"], ["select an implementation"])
        self.assertNotIn("documentation", second)

    def test_make_from_a_different_directory(self):
        self.files("ok.vr")
        dest = self.cwd / "actual report.json"
        (self.cwd / "check-stdlib-sources").touch()
        result = self.invoke("make", "-f", MAKEFILE, "check-stdlib-sources",
                             f"VERUM_BIN={sys.executable}", f"STDLIB_SOURCE_ROOT={self.root}",
                             f"STDLIB_SOURCE_REPORT={dest}")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(dest.read_text())["statuses"], {"passed": 1})


if __name__ == "__main__":
    unittest.main()
