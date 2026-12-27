"""Validate the mixed runner with tiny source trees and simulated process results."""

import concurrent.futures
from contextlib import redirect_stdout
import hashlib
import io
import json
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import compare_mixed_hosts as mixed
from mixed_workloads import check, outline, prepare, routes


def trace(route, scope="script"):
    return f"  Run route {route} ({scope} preparation through VM execution) 1.25 ms\n".encode()


class PreparedInputs(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        paths = (["core/text/api.vr"] + [f"crates/api/tests/test{i}.rs" for i in range(63)]
                 + ["crates/lib/benches/bench.rs", "crates/lib/src/main.rs", "core-tests/text/t.vr",
                    "vcs/specs/L0/one.vr", "docs/by-example/intro.md", "examples/demo.vr"])
        docs = [
            ("docs/by-example/intro.md", "# Заголовок\r\n```text\n## hidden\n~~~\n```\n ### End ".encode()),
            ("docs/guide.md", b"~~~\n# hidden\n~~~\n#### deep\n## Next\n"),
        ]
        with patch.object(prepare, "snapshot", return_value=("a" * 40, paths, docs)):
            prepare.prepare(self.root, self.root, "HEAD")

    def test_oracles_are_independent_of_application_output(self):
        reports = {
            "routes/small": "library/text\t1\nbenches/lib\t1\n",
            "routes/large": ("library/text\t2\ntests/api\t63\nbenches/lib\t1\nrust/lib\t1\n"
                             "conformance/L0\t1\ndocs/by-example\t1\nother\t1\n"),
            "outline/small": "@@ DOC docs/by-example/intro.md\n1\t# Заголовок\n6\t### End\n",
        }
        reports["outline/large"] = reports["outline/small"] + "@@ DOC docs/guide.md\n5\t## Next\n"
        for key, report in reports.items():
            with self.subTest(case=key):
                expected, data = check.read_case(self.root, key)
                self.assertEqual(expected, report.encode())
                check.negative_controls(key.split("/")[0], expected)
                program = routes if key.startswith("routes/") else outline
                output = io.StringIO()
                with patch("builtins.open", return_value=io.StringIO(data.decode())), redirect_stdout(output):
                    program.main()
                self.assertEqual(output.getvalue(), report)

    def test_document_markers_cannot_come_from_the_document(self):
        with self.assertRaisesRegex(ValueError, "marker"):
            prepare.outline([("real.md", b"# title\n  @@ DOC other.md\n")])

    def test_runner_checks_both_payloads_before_launch(self):
        args = SimpleNamespace(inputs=self.root, repeats=1, timeout=5)
        for name in ("input.txt", "expected.txt"):
            path = self.root / "routes/small" / name
            data = path.read_bytes()
            for replacement in (b"X" + data[1:], (self.root / "routes/large" / name).read_bytes()):
                path.write_bytes(replacement)
                with self.subTest(file=name), patch.object(mixed.bench, "observe") as observe:
                    with self.assertRaisesRegex(ValueError, "differs from inputs.json"):
                        list(mixed.measure(args, "routes-small", {"verum": "exe"}, self.root / "run"))
                    observe.assert_not_called()
            path.write_bytes(data)
        manifest = self.root / "inputs.json"
        metadata = json.loads(manifest.read_text())
        del metadata["cases"]["routes/small"]
        manifest.write_text(json.dumps(metadata))
        with self.assertRaisesRegex(ValueError, "both sizes"):
            mixed.materials("routes-small", self.root)

    def test_rotating_order_isolated_homes_and_identical_file_inputs(self):
        expected, data = check.read_case(self.root, "routes/small")
        homes = {}
        calls = []

        def observe(cmd, app, home, timeout, *, environment):
            host = home.parent.name
            self.assertEqual(home, homes.setdefault(host, home))
            self.assertEqual(environment(home)["HOME"], str(home))
            self.assertTrue((app / cmd[-1]).is_file())
            self.assertFalse((app / "expected.txt").exists())
            self.assertEqual((app / "input.txt").read_bytes(), data)
            self.assertEqual("--allow-read=input.txt" in cmd, host == "deno")
            self.assertEqual("--jitless" in cmd, host == "node_jitless")
            self.assertEqual(timeout, 5)
            route = "CachedVbc" if host in calls else "Interpreter"
            calls.append(host)
            return {"rc": 0}, expected, trace(route)

        args = SimpleNamespace(inputs=self.root, repeats=2, timeout=5)
        with patch.object(mixed.bench, "observe", side_effect=observe):
            rows = list(mixed.measure(args, "routes-small", dict.fromkeys(mixed.ENGINES, "exe"),
                                      self.root / "run"))
        self.assertEqual(len(set(homes.values())), len(mixed.ENGINES))
        self.assertEqual(calls, [h for i in range(3) for h in mixed.ENGINES[i:] + mixed.ENGINES[:i]])
        for row in rows:
            if row["kind"] == "inputs":
                self.assertEqual(row["sources"]["input.txt"], hashlib.sha256(data).hexdigest())
                self.assertEqual(row["expected_sha256"], hashlib.sha256(expected).hexdigest())
            else:
                self.assertTrue(row["ok"], row)
                self.assertEqual(row["phase"], "repeat" if row["index"] else "clean")
        self.assertNotIn("--allow-read=input.txt", mixed.command("deno", "exe", False, False, "main.mjs"))


class MixedResults(unittest.TestCase):
    def test_verum_route_and_scope_must_match_each_phase(self):
        for case, scope, first, again in (
            ("hello", "script", "Interpreter", "CachedVbc"),
            ("calibration", "project", "ProjectInterpreter", "ProjectCachedVbc"),
        ):
            for phase, route, wrong in (("clean", first, again), ("repeat", again, first)):
                marker = trace(route, scope)
                wrong_scope = "script" if scope == "project" else "project"
                for err in (marker, b"", marker * 2, trace(wrong, scope), trace(route, wrong_scope)):
                    with self.subTest(case=case, phase=phase, stderr=err):
                        row = {"rc": 0}
                        mixed.validate(case, "verum", phase, row, b"x\n", err, b"x\n")
                        self.assertEqual(row["ok"], err == marker)
        with self.assertRaisesRegex(ValueError, "phase"):
            mixed.validate("hello", "verum", "edit", {"rc": 0}, b"x", trace("Interpreter"), b"x")

    def test_exit_status_and_complete_result_required_on_every_host(self):
        for host in mixed.ENGINES:
            for status, out in ((1, b"g\t2\n"), (0, b"g\t1\n"), (0, b"g\t2\nextra\n")):
                with self.subTest(host=host, status=status, out=out):
                    row = {"rc": status}
                    mixed.validate("routes-large", host, "repeat", row, out, trace("CachedVbc"), b"g\t2\n")
                    self.assertFalse(row["ok"])
                    self.assertEqual(row["stdout_sha256"], hashlib.sha256(out).hexdigest())

    def test_binary64_validation_retains_actual_bytes_and_rejects_near_misses(self):
        for host in ("verum", "python"):
            for out in (b"1e0\n", b"1.0000000000000002\n", b"1_0e-1\n", b"nan\n", b"inf\n", b"1\n1\n"):
                with self.subTest(host=host, out=out):
                    row = {"rc": 0}
                    expected = b"1.0\n"
                    mixed.validate("oscillator", host, "clean", row, out, trace("Interpreter"), expected)
                    self.assertEqual(row["ok"], out == b"1e0\n")
                    self.assertEqual(row["raw_stdout_sha256"], hashlib.sha256(out).hexdigest())
                    if row["ok"]:
                        self.assertEqual(row["stdout_sha256"], hashlib.sha256(expected).hexdigest())

    def test_timeout_and_failed_warmup_leave_other_hosts_running(self):
        counts = {}

        def observe(cmd, app, home, timeout, *, environment):
            host = home.parent.name
            n = counts[host] = counts.get(host, 0) + 1
            if host == "python" and n == 2:
                raise concurrent.futures.TimeoutError
            return {"rc": 0}, b"hello\n", trace("CachedVbc")

        args = SimpleNamespace(inputs=None, repeats=2, timeout=5)
        with tempfile.TemporaryDirectory() as tmp, patch.object(mixed.bench, "observe", side_effect=observe):
            rows = mixed.measure(args, "hello", dict.fromkeys(["python", "verum", "node"], "exe"), Path(tmp))
            samples = {(r["host"], r["index"]): r for r in rows if r["kind"] == "sample"}
        self.assertEqual(len(samples), 9)
        self.assertEqual(counts, {"python": 2, "verum": 1, "node": 3})
        self.assertEqual(samples["python", 1]["timeout_s"], 5)
        self.assertEqual(samples["python", 2]["skipped_after_failure"], 1)
        self.assertEqual(samples["verum", 1]["skipped_after_failure"], 0)
        self.assertEqual([k for k, row in samples.items() if row["ok"]],
                         [("python", 0), ("node", 0), ("node", 1), ("node", 2)])


if __name__ == "__main__":
    unittest.main()
