"""Check GitHub rendering of the per-source stdlib audit."""

import hashlib
import importlib.util
from pathlib import Path
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().parents[1] / "stdlib_annotations.py"
SPEC = importlib.util.spec_from_file_location("stdlib_annotations", SCRIPT)
render = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(render)
REPO = "https://github.com/verum-lang/verum"
SHA = "12abcdef" * 5


class StdlibAnnotations(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.workspace = Path(tmp.name).resolve()
        self.root = self.workspace / "core"
        (self.root / "math").mkdir(parents=True)

    def report(self, name="math/probe.vr", count=1):
        source = self.root / name
        source.write_bytes(b"// source\n" + b"// contract\n" * count)
        code = "ATS-V-AP-041"
        issues = [dict(code=code, count=1, message="tautology", file=str(source),
                       line=i + 2, column=4, help=["state a consequence"]) for i in range(count)]
        row = dict(path=name, sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
                   status="diagnostic", exit_code=101, diagnostics=issues)
        return dict(schema=1, source_root=str(self.root), source_files=1, archive_modules=None,
                    complete=True, statuses={"diagnostic": 1}, diagnostic_counts={code: count},
                    errors=[], results=[row])

    def summary(self, report):
        return render.summary(report, self.workspace, REPO, SHA)

    def test_command_and_link_use_distinct_escaping(self):
        report = self.report("math/a,b%25.vr")
        issue = report["results"][0]["diagnostics"][0]
        issue["message"] = "100%\r\n::error::extra"
        issue["help"] = ["state a consequence %0A"]
        command, = render.annotations(report, self.workspace)
        self.assertTrue(command.startswith("::warning "))
        properties, message = command[2:].split("::", 1)
        for field in ("file=core/math/a%2Cb%2525.vr", "line=2", "col=4"):
            self.assertIn(field, properties.split(","))
        self.assertEqual(command.splitlines(), [command])
        for text in ("ATS-V-AP-041", "100%25%0D%0A", "state a consequence %250A"):
            self.assertIn(text, message)
        self.assertIn(f"{REPO}/blob/{SHA}/core/math/a%2Cb%2525.vr#L2", self.summary(report))

    def test_a_different_diagnostic_site_cannot_supply_the_location(self):
        report = self.report()
        other = self.root / "math/other.vr"
        other.touch()
        report["results"][0]["diagnostics"][0]["file"] = str(other)
        command, = render.annotations(report, self.workspace)
        self.assertNotIn("other.vr", command)
        self.assertNotIn("line=", command)
        self.assertNotIn("#L2", self.summary(report))
        self.assertNotIn("other.vr", self.summary(report))

    def test_paths_cannot_escape_the_scan_root(self):
        report = self.report()
        outside = self.workspace / "outside.vr"
        outside.write_bytes((self.root / "math/probe.vr").read_bytes())
        (self.root / "alias.vr").symlink_to(outside)
        row = report["results"][0]
        for name in ("../outside.vr", str(outside), "alias.vr"):
            with self.subTest(name=name):
                row["path"] = name
                row["diagnostics"][0]["file"] = str(self.root / name)
                for command in render.annotations(report, self.workspace):
                    self.assertNotIn("file=", command)
                self.assertNotIn(f"{REPO}/blob/", self.summary(report))

    def test_inventory_error_with_all_individual_checks_passed(self):
        report = self.report()
        report.update(complete=False, statuses={"passed": 1}, diagnostic_counts={},
                      errors=["inventory changed\n::warning::untrusted output"])
        report["results"][0].update(status="passed", diagnostics=[], exit_code=0)
        command, = render.annotations(report, self.workspace)
        self.assertTrue(command.startswith("::error "))
        self.assertIn("incomplete", command)
        self.assertNotIn("untrusted", command)
        self.assertIn("incomplete", self.summary(report))

    def test_interrupted_check_precedes_a_full_page_of_diagnostics(self):
        report = self.report(count=2)
        self.assertEqual(len(render.annotations(report, self.workspace)), 1)
        for i in range(14):
            report["results"].extend(self.report(f"math/{i}.vr")["results"])
        report.update(source_files=15, statuses={"diagnostic": 15},
                      diagnostic_counts={"ATS-V-AP-041": 16})
        warnings = render.annotations(report, self.workspace)
        self.assertEqual(len(warnings), 10)
        self.assertTrue(all(line.startswith("::warning ") for line in warnings))
        self.assertIn(f"{REPO}/blob/{SHA}/core/math/13.vr#L2", self.summary(report))
        report.update(complete=False, source_files=16, statuses={"diagnostic": 15, "timeout": 1})
        (self.root / "timeout.vr").touch()
        report["results"].append(dict(path="timeout.vr", status="timeout",
                                      sha256=hashlib.sha256(b"").hexdigest()))
        commands = render.annotations(report, self.workspace)
        self.assertTrue(commands[0].startswith("::error"))
        self.assertIn("timeout", commands[0])
        self.assertLessEqual(len(commands), 10)
        self.assertIn("incomplete", self.summary(report))


if __name__ == "__main__":
    unittest.main()
