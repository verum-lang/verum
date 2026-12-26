"""Exercise the corpus wrapper, including real child processes and copied sources."""
import hashlib
import io
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import measure_interpreter_examples as examples
import measure_interpreter_workloads as driver


# Pin the reviewed bytes independently of the fake child's successful responses.
EXPECTED = {
    "raw_decode.vr": "727da8a3e2c0c0ccc1e4732a73570d4ae7d73daf961f3bb8e901e50e762f50c5",
    "290_interp_interpreter.vr": "47a9888c3133aa975ce4d1e94a92739c5f70e39d7693a28d97c8babe0645e59f",
    "term_compose_demo.vr": "68376b38091ef5dd8362686b95e17a404bf18ffeebd2cd62a14a3166ce19c84f",
}

CHILD = r'''
import hashlib, json, os, sys, time
from pathlib import Path

exe = Path(__file__)
home = Path(os.environ["HOME"])
source = Path(sys.argv[-1])
assert sys.argv[1:-1] == ["run", "--interp", "--timings"]
assert source == Path(source.name) and not os.environ.get("VERUM_HOME")
assert Path.cwd().parent == home.parent and home != Path.cwd()
with (exe.parent / "events").open("a") as log:
    print(json.dumps([source.name, hashlib.sha256(source.read_bytes()).hexdigest(), str(home)]), file=log)
payload = home / ".verum/script-cache/key/cog.vbc"
warm = payload.exists()
payload.parent.mkdir(parents=True, exist_ok=True)
payload.write_bytes(b"vbc")
route = "CachedVbc" if warm else "Interpreter"
answer = b"hello, script 6\n" if source.name == "main.vr" else answers[source.name]
fault = (exe.parent / "fault").read_text()
if source.name == "main.vr" and warm:
    if fault == "resize":
        payload.write_bytes(b"another image")
    if fault == "extra":
        other = payload.parent.parent / "extra" / "cog.vbc"
        other.parent.mkdir()
        other.write_bytes(b"vbc")
    if fault == "missing":
        payload.unlink()
    if fault == "empty":
        payload.write_bytes(b"")
if source.name == "290_interp_interpreter.vr" and warm:
    if fault == "missing-newline":
        answer = answer.rstrip()
    if fault == "miss":
        route = "Interpreter"
    if fault == "timeout":
        time.sleep(8)
    if fault == "replace":
        with exe.open("a") as stream:
            stream.write("\n# changed\n")
print(f"Run route {route} (script preparation through VM execution) 4.00 ms", file=sys.stderr)
sys.stdout.buffer.write(answer)
if source.name == "raw_decode.vr" and fault == "exit":
    print("test child failed", file=sys.stderr)
    sys.exit(19)
'''


class InterpreterExampleTests(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.root = Path(scratch.name).resolve()
        self.exe = self.root / "test runtime.py"
        answers = {Path(k).name: v for k, v in examples.EXAMPLES.items()}
        self.exe.write_text(f"answers = {answers!r}\n" + CHILD, encoding="utf-8")
        self.work = self.root / "work"
        self.work.mkdir()
        observe = driver.observe

        def launch(command, *args, **kwargs):
            return observe([sys.executable, "-I", *command], *args, **kwargs)

        launcher = patch.object(driver, "observe", launch)
        launcher.start()
        self.addCleanup(launcher.stop)

    def invoke(self, fault="", timeout=10, formatting=False):
        (self.root / "fault").write_text(fault)
        stdout, stderr = io.StringIO(), io.StringIO()
        with redirect_stdout(stdout), redirect_stderr(stderr), patch.dict(os.environ, VERUM_HOME="host"):
            status = examples.main(["--verum", str(self.exe), "--work-dir", str(self.work),
                                    "--repeats", "1", "--timeout", str(timeout)]
                                   + (["--format-boundary"] if formatting else []))
        self.assertEqual(list(self.work.iterdir()), [])
        return status, json.loads(stdout.getvalue()) if stdout.getvalue() else None, stderr.getvalue()

    def test_independent_homes_and_exact_source_output_and_executable_identity(self):
        status, report, stderr = self.invoke()
        self.assertEqual((status, stderr), (0, ""))
        self.assertEqual(report["schema"], "verum.interpreter-examples/1")
        self.assertEqual(report["executable"], str(self.exe))
        self.assertEqual(report["bytes"], self.exe.stat().st_size)
        self.assertEqual(report["sha256"], hashlib.sha256(self.exe.read_bytes()).hexdigest())
        events = [json.loads(line) for line in (self.root / "events").read_text().splitlines()]
        self.assertEqual(len(events), 6)
        self.assertEqual(len({event[2] for event in events}), 3)
        self.assertEqual([Path(w["source"]).name for w in report["workloads"]], list(EXPECTED))
        for index, result in enumerate(report["workloads"]):
            source = examples.ROOT / result["source"]
            checksum = hashlib.sha256(source.read_bytes()).hexdigest()
            self.assertEqual(result["inputs"], {source.name: checksum})
            first, repeat = events[2 * index:2 * index + 2]
            self.assertEqual(first[:2], [source.name, checksum])
            self.assertEqual(first, repeat)
            self.assertNotIn("edit", result)
            self.assertEqual(result["expected_sha256"], EXPECTED[source.name])
            self.assertEqual([(s["phase"], s["route"]) for s in result["samples"]],
                             [("clean", "Interpreter"), ("repeat", "CachedVbc")])
            for sample in result["samples"]:
                self.assertEqual(sample["stdout_sha256"], EXPECTED[source.name])
                self.assertTrue(sample["ok"])

    def test_format_boundary_preserves_one_character_control_and_measures_same_route(self):
        status, report, stderr = self.invoke(formatting=True)
        self.assertEqual((status, stderr), (0, ""))
        self.assertEqual(report["schema"], "verum.interpreter-format/1")
        cases = {case["source"]: case for case in report["workloads"]}
        self.assertEqual(set(cases), {"literal", "variable", "typed", "text", "direct"})
        literal = cases["literal"]["source_text"]
        self.assertIn("{6}", literal)
        self.assertEqual(cases["variable"]["source_text"], literal.replace("{6}", "{n}"))
        events = [json.loads(line) for line in (self.root / "events").read_text().splitlines()]
        self.assertEqual(len({event[2] for event in events}), 5)
        for case in cases.values():
            self.assertEqual(case["inputs"], {"main.vr": hashlib.sha256(case["source_text"].encode()).hexdigest()})
            self.assertEqual(case["expected_sha256"], hashlib.sha256(b"hello, script 6\n").hexdigest())
            self.assertEqual([(s["route"], s["cached_payload_bytes"]) for s in case["samples"]],
                             [("Interpreter", [3]), ("CachedVbc", [3])])

    def test_format_boundary_rejects_unusable_payload_measurements(self):
        for fault in ("resize", "missing", "empty", "extra"):
            with self.subTest(fault=fault):
                status, report, stderr = self.invoke(fault, formatting=True)
                self.assertEqual((status, report), (2, None))
                self.assertIn("expected one stable, nonempty cached payload", stderr)

    def test_one_failed_example_fails_the_suite_and_preserves_diagnostics(self):
        for fault in ("exit", "missing-newline", "miss", "timeout"):
            with self.subTest(fault=fault):
                status, report, stderr = self.invoke(fault, 1 if fault == "timeout" else 10)
                self.assertEqual(status, 1)
                self.assertEqual(len(report["workloads"]), 3)
                failed, = [(w["source"], s) for w in report["workloads"]
                           for s in w["samples"] if not s["ok"]]
                path, sample = failed
                self.assertIn(path, stderr)
                self.assertIn(sample["phase"], stderr)
                if fault == "exit":
                    self.assertEqual(sample["rc"], 19)
                    self.assertIn("test child failed", sample["stderr"])
                    self.assertIn("test child failed", stderr)
                elif fault == "timeout":
                    self.assertEqual(sample["timeout_s"], 1)
                    self.assertIn("timeout", stderr)
                elif fault == "miss":
                    self.assertEqual(sample["expected_route"], "CachedVbc")
                else:
                    self.assertNotEqual(sample["expected_sha256"], sample["stdout_sha256"])

    def test_changed_executable_invalidates_report(self):
        status, report, stderr = self.invoke("replace")
        self.assertEqual(status, 2)
        self.assertIsNone(report)
        self.assertIn("executable changed", stderr)


if __name__ == "__main__":
    unittest.main()
