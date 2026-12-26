"""Check the application used to separate front-end work from VM costs."""
import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import compare_project_hosts as app
import report_project_hosts as dashboard


class ProjectHosts(unittest.TestCase):
    def test_inlining_keeps_modules_leaf_definitions_and_the_edited_result(self):
        for edit in (False, True):
            direct, expected = app.bench.calibration(3, 4, 20, True, edit, 2)
            inline, result = app.bench.calibration(3, 4, 20, True, edit, 2, inline_stages=True)
            self.assertEqual(result, expected)
            for lang in ("verum", "python", "js"):
                if lang != "verum":
                    direct = app.sources(lang, 3, 4, 20, 2, edit)
                    inline = app.sources(lang, 3, 4, 20, 2, edit, inline_stages=True)
                self.assertEqual(set(direct), set(inline))
                for path in direct:
                    if "sensor" not in path:
                        self.assertEqual(direct[path], inline[path])
                        continue
                    lines = zip(direct[path].splitlines(), inline[path].splitlines(), strict=True)
                    changed = [(a, b) for a, b in lines if a != b]
                    self.assertEqual(len(changed), 8 if "sensor0" in path else 4)
                    for before, after in changed:
                        self.assertIn("= trim_", before)
                        self.assertNotIn("trim_", after)
                if lang == "python":
                    with tempfile.TemporaryDirectory() as temp:
                        app.stage(Path(temp), {}, inline)
                        output = subprocess.check_output([sys.executable, "main.py"], cwd=temp,
                                                         env=app.environment(Path(temp), host="python"))
                        self.assertEqual(output, expected)

    def test_edit_must_be_observable_before_launching_hosts(self):
        args = SimpleNamespace(channels=2, modules=None, stages=2,
                               samples=1_000_003, repeats=1, timeout=60)
        with patch.object(app.bench, "calibration", return_value=({}, b"0\n")), \
                self.assertRaisesRegex(ValueError, "reference result must change"):
            app.run(args)

    def test_partition_and_edit_match_the_reference_in_a_real_python_process(self):
        for modules in (1, 2, 3):
            with self.subTest(modules=modules), tempfile.TemporaryDirectory() as temp:
                root = Path(temp)
                previous = {}
                for edited in (False, True):
                    files = app.sources("python", 3, 4, 20, modules, edited)
                    self.assertEqual(len(files), modules + 1)
                    changes = app.stage(root, previous, files)
                    if edited:
                        self.assertEqual(list(changes), [f"sensor{modules - 1}.py"])
                    _, expected = app.bench.calibration(3, 4, 20, True, edited, modules)
                    for _ in range(2):
                        output = subprocess.check_output([sys.executable, "main.py"], cwd=root,
                                                         env=app.environment(root, host="python"))
                        self.assertEqual(output, expected)
                    if not edited:
                        self.assertTrue(any((root / "__pycache__").glob("sensor*.pyc")))
                    previous = files

    def test_js_uses_the_same_members_and_only_the_final_leaf_changes(self):
        before, after = (app.sources("js", 2, 3, 20, 1, edited) for edited in (False, True))
        self.assertEqual(before["main.mjs"], after["main.mjs"])
        self.assertEqual(before["main.mjs"].count('from "./sensor0.mjs"'), 2)
        source = before["sensor0.mjs"]
        self.assertEqual(source.count("export function reading"), 2)
        self.assertEqual(source.count("function trim_"), 6)
        self.assertEqual(sum(a != b for a, b in zip(source.splitlines(),
                                                    after["sensor0.mjs"].splitlines(), strict=True)), 1)

    def test_five_hosts_verify_every_invocation_and_keep_separate_homes(self):
        homes = {}

        def observe(cmd, cwd, home, timeout, *, environment):
            self.assertNotIn("PYTHONDONTWRITEBYTECODE", environment(home))
            host = home.parent.name
            self.assertEqual(homes.setdefault(host, home), home)
            self.assertNotEqual(cwd, home)
            if host == "deno":
                self.assertIn("--deny-net", cmd)
            self.assertEqual(timeout, 60)
            n = counts.get(host, 0)
            counts[host] = n + 1
            route = "ProjectInterpreter" if n in (0, 2) else "ProjectCachedVbc"
            trace = f"  Run route {route} (project preparation through VM execution) 1.00 ms\n"
            return {"rc": 0}, (b"7658\n" if n < 2 else b"7678\n"), trace.encode()

        counts = {}
        with tempfile.TemporaryDirectory() as temp, patch.object(app.hosts, "version", return_value="1"), \
                patch.object(app.bench, "observe", side_effect=observe):
            root = Path(temp)
            args = SimpleNamespace(work_dir=root, channels=2, modules=None, stages=2,
                                   samples=20, repeats=1, timeout=60)
            for host in ("verum", "python", "bun", "node", "deno"):
                path = root / host
                path.write_bytes(host.encode())
                setattr(args, host, path)
            report, ok = app.run(args)
            self.assertTrue(ok, report)
            self.assertEqual(len(set(homes.values())), 5)
            self.assertEqual(set(counts.values()), {4})
            self.assertEqual(len({row[0] for row in report["order"]}), 4)
            for host in ("bun", "deno"):
                for field in ("inputs", "edit"):
                    self.assertEqual(report["hosts"][host][field], report["hosts"]["node"][field])
            homes.clear()
            counts.clear()
            args.include_node_jitless = True
            report, ok = app.run(args)
            self.assertTrue(ok, report)
            self.assertEqual(len(set(homes.values())), 6)
            default = report["hosts"]["node"]
            control = report["hosts"]["node_jitless"]
            for field in ("sha256", "version", "inputs", "edit"):
                self.assertEqual(control[field], default[field])
            self.assertEqual(control["command"], [default["command"][0], "--jitless", "main.mjs"])
            self.assertNotIn("--jitless", default["command"])
            with patch.object(app.bench, "observe", return_value=({"rc": 0}, b"7658\n", b"")):
                self.assertFalse(app.run(args)[1])


class ProjectReport(unittest.TestCase):
    def comparison(self):
        reports = {}
        for size, inline in dashboard.MATRIX:
            engines = {}
            for name in dashboard.ENGINES:
                samples = []
                for phase in ("clean", "repeat", "edit", "repeat-edit"):
                    expected = "2" if phase in ("edit", "repeat-edit") else "1"
                    row = dict(phase=phase, rc=0, ok=True, cpu_ms=3, process_ms=5,
                               first_stdout_ms=4, peak_rss_bytes=56)
                    if name == "verum":
                        row["route"] = ("ProjectCachedVbc" if phase.startswith("repeat")
                                        else "ProjectInterpreter")
                        row["stdout_sha256"] = hashlib.sha256(expected.encode()).hexdigest()
                    else:
                        row["stdout"] = expected
                    samples.append(row)
                flags = ["--jitless"] if name == "node_jitless" else []
                engines[name] = dict(version="1", sha256="b" * 64, samples=samples,
                                     inputs={}, edit={}, command=["exe", *flags, "main.mjs"])
            reports[size, inline] = dict(schema="verum.project-hosts/1", host="test",
                                         channels=96, modules=96, stages=24, samples=size,
                                         stage_evaluations=96 * 24 * size, inline_stages=inline,
                                         expected_stdout=["1", "2"], hosts=engines)
        return reports

    def test_snapshot_rejects_mismatched_or_incomplete_measurements(self):
        for key, value in (("cpu_ms", float("nan")), ("process_ms", -1), ("ok", False),
                           ("route", "ProjectCachedVbc"), ("stdout_sha256", "-"), ("phase", "edit")):
            with self.subTest(field=key):
                matrix = self.comparison()
                matrix[16, False]["hosts"]["verum"]["samples"][0][key] = value
                with self.assertRaises(ValueError):
                    dashboard.snapshot(matrix, "now")
        matrix = self.comparison()
        matrix[4096, True]["hosts"]["node_jitless"]["command"].pop(1)
        with self.assertRaisesRegex(ValueError, "Node"):
            dashboard.snapshot(matrix, "now")
        with self.assertRaisesRegex(ValueError, "incomplete"):
            dashboard.snapshot({}, "now")

    def test_refresh_retains_the_previous_snapshot_on_failure(self):
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / "report.html"
            matrix = self.comparison()
            when = "2026-12-27T01:00:00+03:00"
            for case in matrix.values():
                case["hosts"]["python"]["version"] = "</script><script>bad()"
            archive = dashboard.publish(target, matrix, when)
            old = target.read_bytes()
            self.assertEqual(len(list(archive.glob("*.json"))), 4)
            self.assertNotIn(b"<script>bad()", old)
            self.assertNotIn(b"/*RESULTS*/", old)
            matrix[4096, True]["hosts"]["python"]["sha256"] = "a" * 64
            with self.assertRaisesRegex(ValueError, "executable"):
                dashboard.publish(target, matrix, when)
            self.assertEqual(target.read_bytes(), old)
            matrix[4096, True]["hosts"]["python"]["sha256"] = "b" * 64
            matrix[4096, True]["hosts"]["python"]["samples"][0]["cpu_ms"] = 7
            other = dashboard.publish(target, matrix, when)
            self.assertNotEqual(archive, other)
            self.assertEqual((archive / "report.html").read_bytes(), old)
            self.assertNotEqual(target.read_bytes(), old)


if __name__ == "__main__":
    unittest.main()
