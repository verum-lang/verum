"""Exercise the workload driver with real processes, pipes and isolated homes."""
import hashlib
import io
import json
import os
import sys
import tempfile
import time
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import measure_interpreter_workloads as bench


# For 20 samples the two transfer curves sum to 3186 and 4472. The last
# stage edit adds exactly one to each reading of sensor 1, on both branches.
# The child determines cache state from files, never from a phase argument.
CHILD = r'''
import hashlib, json, os, sys, time
from pathlib import Path

root = Path(__file__).parent
home = Path(os.environ["HOME"])
fault = (root / "fault").read_text()
project = Path("Verum.toml").exists() or Path("verum.toml").exists()
entry = "." if project else "main.vr"
assert sys.argv[1:] == ["run", "--interp", "--timings", entry]
assert home == Path(os.environ["USERPROFILE"]) == Path(os.environ["TMPDIR"])
assert home != root and not os.environ.get("VERUM_STDLIB_PATH")
assert Path.cwd().parent == home.parent and Path.cwd() != root
files = {p.as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
         for p in Path(".").rglob("*") if p.is_file()}
with (root / "events").open("a") as out:
    print(json.dumps([str(home), files, os.getpid()]), file=out)
leaf = next(path for path in files if path.startswith("src/sensor")
            and "public fn reading1(" in Path(path).read_text()) if project else entry
edited = "if x > 338 { x - 10 } else { x + 8 }" in Path(leaf).read_text()
payload = home / ".verum/script-cache" / files[leaf] / "cog.vbc"
route = "ProjectInterpreter" if project else ("CachedVbc" if payload.exists() else "Interpreter")
if not project:
    payload.parent.mkdir(parents=True, exist_ok=True)
    payload.write_bytes(b"edit" if edited else b"original")
if fault == "hit-on-edit" and edited:
    route = "CachedVbc"
if fault == "miss-on-repeat":
    route = "Interpreter"
if project and fault.startswith("project-cache"):
    if payload.exists() or (edited and fault == "project-cache-stale-hit"):
        route = "ProjectCachedVbc"
    if edited and fault == "project-cache-late-miss":
        route = "ProjectInterpreter"
    payload.parent.mkdir(parents=True, exist_ok=True)
    payload.write_bytes(b"project")
if fault.startswith("route="):
    route = fault.split("=")[1]
scope = ("project" if project else "script") + " preparation through VM execution"
if fault == "scope":
    scope = "file preparation to native handoff"
duration = {"negative": "-1.0", "overflow": "9" * 400}.get(fault, "0.125")
marker = f"  Run route {route} ({scope}) {duration} ms"
if fault != "missing":
    print(marker, file=sys.stderr)
if fault == "duplicate":
    print(marker, file=sys.stderr)
if fault == "broken-second":
    print("  Run route CachedAot (truncated", file=sys.stderr)
if fault == "large-stderr":
    print("x" * 200000, file=sys.stderr)
if fault == "trace":
    for name in ("PHASES", "REGIMPL", "CODEGEN_PATH", "LOADCOST"):
        assert os.environ["VERUM_TRACE_" + name] == "1"
    if project:
        print("[run_interpreter] sibling prelude hits 1/2 eligible=true captured=true", file=sys.stderr)
    print("[stdlib-registry] scoped closure=8 modules, built=5 in 1.25ms", file=sys.stderr)
    for _ in range(2):
        print("[regimpl] proto=Eq for=Z from=crates/types/src/protocol.rs:20:4", file=sys.stderr)
    print("[reachable] wanted=2 reached_qualified=4 reached_modules=1", file=sys.stderr)
    print("[mount-prune] entries=2 total_fns=33 kept_fns=12 disabled=false", file=sys.stderr)
    print("[mount-prune] pass-2 supplemental merged_fns=3", file=sys.stderr)
    print("[loadcost]   register_filtered  2.0 ms", file=sys.stderr)
    print("[loadcost]   keep_set_fixpoint  13.0 ms", file=sys.stderr)
    print("[loadcost]   decode_extra_owners   3.0 ms", file=sys.stderr)
    print("[loadcost]   register_filtered  1.0 ms", file=sys.stderr)
    print("[loadcost]   keep_set_fixpoint  17.0 ms", file=sys.stderr)
sys.stdout.buffer.write(b"7678\n" if edited and fault != "stale" else b"7658\n")
sys.stdout.buffer.flush()
if fault == "closed-pipes":
    sys.stderr.flush()
    os.close(1)
    os.close(2)
    time.sleep(8)
    os._exit(0)
if fault == "timeout":
    time.sleep(15)
if fault == "inherited-pipe":
    import fcntl
    assert os.getpid() == os.getpgrp()
    sys.stderr.flush()
    if os.fork():
        os._exit(0)
    with (root / "writer").open("w") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        print(os.getpgrp(), file=lock, flush=True)
        time.sleep(8)
    os._exit(0)
if fault == "exit":
    sys.exit(17)
'''


class CalibrationPartitionTests(unittest.TestCase):
    def test_default_and_one_module_per_channel_match_the_original_bytes(self):
        # Baseline from the generator before module partitioning, including
        # every filename, import, blank line and final newline.
        original = []
        for project in (True, False):
            for edited in (False, True):
                args = (7, 3, 23, project, edited)
                files, expected = bench.calibration(*args)
                original.append(files)
                self.assertEqual(expected, b"60682\n" if edited else b"60659\n")
                for modules in (None, 7):
                    self.assertEqual(bench.calibration(*args, modules=modules), (files, expected))
        packed = json.dumps(original, sort_keys=True, separators=(",", ":")).encode()
        self.assertEqual(hashlib.sha256(packed).hexdigest(),
                         "3f397adebab65cd2038f4ab549ba515a8fbd122dbee20b1e2c5e5cbc40d30606")

    def test_every_partition_preserves_functions_import_count_and_work(self):
        for modules in range(1, 8):
            with self.subTest(modules=modules):
                owners = [i * modules // 7 for i in range(7)]
                for edited in (False, True):
                    script = bench.calibration(7, 3, 23, False, edited)
                    self.assertEqual(bench.calibration(7, 3, 23, False, edited, modules=modules), script)
                    original, checksum = bench.calibration(7, 3, 23, True, edited)
                    files, expected = bench.calibration(7, 3, 23, True, edited, modules=modules)
                    self.assertEqual(expected, checksum)
                    self.assertEqual(checksum, script[1])
                    self.assertEqual(files["verum.toml"], original["verum.toml"])
                    self.assertEqual(len(files), modules + 2)
                    for owner in range(modules):
                        contents = "".join(original[f"src/sensor{i}.vr"]
                                           for i in range(7) if owners[i] == owner)
                        self.assertEqual(files[f"src/sensor{owner}.vr"], contents)
                    imports = [f"mount calibration.sensor{owner}.{{reading{i}}};\n"
                               for i, owner in enumerate(owners)]
                    main = original["src/main.vr"].splitlines(keepends=True)
                    self.assertEqual(files["src/main.vr"], "".join(imports + main[7:]))
                    self.assertEqual(sum(len(s.splitlines()) for k, s in files.items()
                                         if k.endswith(".vr")), 155)
                    if not edited:
                        clean = files
                    else:
                        self.assertEqual([k for k in clean if clean[k] != files[k]],
                                         [f"src/sensor{modules - 1}.vr"])

    def test_direct_calls_reject_empty_or_excess_modules(self):
        for count in (-1, 0, 8):
            with self.subTest(modules=count), self.assertRaises(ValueError):
                bench.calibration(7, 3, 23, True, modules=count)


class InterpreterWorkloadTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name).resolve()
        self.exe = self.root / "test runtime.py"
        self.exe.write_text(CHILD, encoding="utf-8")
        self.args = SimpleNamespace(work_dir=self.root, input=None, stdout=None,
                                    channels=2, stages=2, samples=20, repeats=2, timeout=10, modules=None)
        # The only adapter is a portable Python launcher. Keep the driver's
        # observe(), Popen, wait4, route parsing and timeout handling intact.
        observe = bench.observe

        def launch(command, *args, **kwargs):
            return observe([sys.executable, "-I", *command], *args, **kwargs)

        launcher = patch.object(bench, "observe", launch)
        launcher.start()
        self.addCleanup(launcher.stop)

    def run_workload(self, fault="", project=False, project_cache=False):
        (self.root / "fault").write_text(fault)
        self.args.project_cache = project_cache
        return bench.workload(self.exe, self.args, project)

    def events(self):
        return [json.loads(row) for row in (self.root / "events").read_text().splitlines()]

    def test_structural_traces_are_explicitly_separate_from_cache_and_timing_runs(self):
        (self.root / "fault").write_text("trace")
        argv = ["measure", "--verum", str(self.exe), "--work-dir", str(self.root),
                "--channels", "2", "--stages", "2", "--samples", "20", "--trace-stdlib-work"]
        out = io.StringIO()
        with patch.object(sys, "argv", argv), redirect_stdout(out):
            self.assertEqual(bench.main(), 0)
        report = json.loads(out.getvalue())
        self.assertEqual(report["schema"], "verum.stdlib-work/1")
        self.assertEqual(len(set(row[0] for row in self.events())), 4)
        for workload in report["workloads"]:
            first, edited = workload["samples"]
            self.assertEqual([first["phase"], edited["phase"]], ["clean", "edit"])
            self.assertNotEqual(first["stdout_sha256"], edited["stdout_sha256"])
            for row in first, edited:
                self.assertTrue(row["ok"])
                self.assertFalse(any(k.endswith(("_ms", "_bytes")) for k in row))
                work = row["stdlib_work"]
                self.assertEqual(work["sibling_prelude"],
                                 dict(siblings=2, eligible=True, captured=True, hits=1)
                                 if workload["kind"] == "project" else None)
                self.assertEqual(work["registrations"], 2)
                self.assertEqual(work["registration_sites"], {"types/src/protocol.rs:20:4": 2})
                self.assertEqual(work["primary_closure_passes"], 2)
                self.assertEqual(work["primary_pruning"], [{"entries": 2, "total": 33, "kept": 12}])
                self.assertEqual(work["supplemental_merges"], [3])
        for extra in (["--input", "x", "--stdout", "y"], ["--project-cache"]):
            with patch.object(sys, "argv", argv + extra), redirect_stderr(io.StringIO()), \
                    self.assertRaises(SystemExit):
                bench.main()

    def test_prelude_trace_requires_a_complete_run_with_the_right_sibling_count(self):
        row = b"[run_interpreter] sibling prelude hits 1/3 eligible=true captured=true\n"
        self.assertEqual(bench.sibling_prelude(row, 3),
                         dict(hits=1, siblings=3, eligible=True, captured=True))
        self.assertIsNone(bench.sibling_prelude(b"", 0))
        single = row.replace(b"1/3", b"0/1").replace(b"true", b"false")
        self.assertEqual(bench.sibling_prelude(single, 1),
                         dict(hits=0, siblings=1, eligible=False, captured=False))
        for bad, count in [(b"", 3), (row, 0), (row, 2), (row + row, 3), (row[:-4], 3),
                           (row.replace(b"1/3", b"3/3"), 3),
                           (row.replace(b"eligible=true", b"eligible=false"), 3),
                           (row.replace(b"captured=true", b"captured=false"), 3),
                           (row.replace(b"1/3", b"0/1"), 1)]:
            with self.subTest(event=bad, count=count), self.assertRaisesRegex(ValueError, "prelude"):
                bench.sibling_prelude(bad, count)

    def test_missing_or_inconsistent_trace_never_counts_as_reduced_work(self):
        self.args.trace_stdlib_work = True
        failed, = self.run_workload()["samples"]
        self.assertFalse(failed["ok"])
        self.assertIn("incomplete", failed["trace_error"])
        trace = (b"[stdlib-registry] scoped closure=7 modules, built=3 in 1.25ms\n"
                 b"[regimpl] proto=Eq for=A from=C:\\build\\crates\\types\\src\\a.rs:1:4\n"
                 b"[reachable] wanted=2 reached_qualified=4 reached_modules=1\n"
                 b"[mount-prune] entries=1 total_fns=20 kept_fns=5 disabled=false\n"
                 b"[loadcost] register_filtered 3.0 ms\n"
                 b"[loadcost] keep_set_fixpoint 1.0 ms\n"
                 b"[loadcost] decode_extra_owners 2.0 ms\n"
                 b"[loadcost] register_filtered 1.1 ms\n"
                 b"[loadcost] keep_set_fixpoint 0.5 ms\n")
        self.assertEqual(bench.stdlib_work(trace)["registration_sites"], {"types/src/a.rs:1:4": 1})
        for before, after in [(b"from=", b"x="), (b"wanted=", b"broken="),
                              (b"disabled=false", b"disabled=true"), (b"kept_fns=5", b"kept_fns=25"),
                              (b"[regimpl]", b""), (b"[reachable]", b""), (b"1.0 ms", b"-1.0 ms")]:
            with self.subTest(before=before), self.assertRaises(ValueError):
                bench.stdlib_work(trace.replace(before, after))
        for row in trace.splitlines(keepends=True)[4:]:
            for count in (0, 2):
                with self.subTest(row=row, copies=count), self.assertRaises(ValueError):
                    bench.stdlib_work(trace.replace(row, row * count))
        for count, copies in ((0, 1), (16, 1), (2, 2)):
            with self.assertRaises(ValueError):
                bench.stdlib_work(trace + (b"[mount-prune] pass-2 supplemental merged_fns=%d\n"
                                           % count) * copies)

    def test_modules_cli_groups_both_channels_and_edits_only_the_shared_leaf(self):
        (self.root / "fault").write_text("project-cache")
        argv = ["measure", "--verum", str(self.exe), "--work-dir", str(self.root),
                "--channels", "2", "--modules", "1", "--stages", "2", "--samples", "20",
                "--repeats", "1", "--project-cache"]
        out = io.StringIO()
        with patch.object(sys, "argv", argv), redirect_stdout(out):
            self.assertEqual(bench.main(), 0)
        report = json.loads(out.getvalue())
        self.assertEqual(report["calibration"]["modules"], 1)
        script, project = report["workloads"]
        self.assertEqual(set(script["edit"]), {"main.vr"})
        self.assertEqual(set(project["edit"]), {"src/sensor0.vr"})
        self.assertEqual({Path(k).as_posix() for k in project["inputs"]},
                         {"verum.toml", "src/main.vr", "src/sensor0.vr"})
        self.assertEqual([row["route"] for row in project["samples"]],
                         ["ProjectInterpreter", "ProjectCachedVbc"] * 2)
        self.assertEqual([row["stdout_sha256"] for row in project["samples"]],
                         [row["stdout_sha256"] for row in script["samples"]])

    def test_modules_cli_rejects_invalid_count_and_existing_inputs_before_execution(self):
        argv = ["measure", "--verum", str(self.exe), "--work-dir", str(self.root), "--channels", "2"]
        for options in [["--modules", str(n)] for n in (-1, 0, 3)] + [
                ["--modules", "1", "--input", str(path), "--stdout", str(self.exe)]
                for path in (self.exe, self.root)]:
            with self.subTest(options=options), patch.object(sys, "argv", argv + options):
                err = io.StringIO()
                with redirect_stderr(err), self.assertRaises(SystemExit) as stopped:
                    bench.main()
                self.assertEqual(stopped.exception.code, 2)
                self.assertIn("--modules", err.getvalue())
        self.assertFalse((self.root / "events").exists())

    def test_clean_repeats_and_edit_observe_the_actual_leaf_in_one_home(self):
        with patch.dict(os.environ, VERUM_STDLIB_PATH="host-only"):
            script = self.run_workload("large-stderr")
            project = self.run_workload(project=True)
        events = self.events()
        self.assertEqual(len(events), 10)
        self.assertNotEqual(events[0][0], events[5][0])
        for result, group, leaf in [(script, events[:5], "main.vr"),
                                    (project, events[5:], "src/sensor1.vr")]:
            with self.subTest(kind=result["kind"]):
                self.assertEqual(len({home for home, _, _ in group}), 1)
                self.assertFalse(Path(group[0][0]).exists())
                self.assertEqual(set(result["edit"]), {leaf})
                self.assertNotEqual(result["inputs"][leaf], result["edit"][leaf])
                before = {Path(k).as_posix(): v for k, v in result["inputs"].items()}
                self.assertEqual(set(before), {"verum.toml", "src/main.vr", "src/sensor0.vr",
                                               "src/sensor1.vr"} if result is project else {"main.vr"})
                after = {**before, **result["edit"]}
                self.assertEqual([files for _, files, _ in group], [before] * 3 + [after] * 2)
                rows = result["samples"]
                self.assertEqual([r["phase"] for r in rows],
                                 ["clean", "repeat", "repeat", "edit", "repeat-edit"])
                for sample, expected in zip(rows, [b"7658\n"] * 3 + [b"7678\n"] * 2):
                    self.assertTrue(sample["ok"], sample)
                    self.assertEqual(sample["stdout_sha256"], hashlib.sha256(expected).hexdigest())
                    self.assertEqual(sample["route_ms"], 0.125)
                    self.assertGreater(sample["first_stdout_ms"], 0)
                    self.assertGreater(sample["process_ms"], 0)
                    if hasattr(os, "wait4"):
                        self.assertGreaterEqual(sample["cpu_ms"], 0)
                        self.assertGreater(sample["peak_rss_bytes"], 0)
        self.assertEqual([r["route"] for r in script["samples"]],
                         ["Interpreter", "CachedVbc", "CachedVbc", "Interpreter", "CachedVbc"])
        self.assertEqual([r["cached_payload_bytes"] for r in script["samples"]],
                         [[8]] * 3 + [[4, 8]] * 2)
        self.assertEqual([r["route"] for r in project["samples"]], ["ProjectInterpreter"] * 5)

    def test_wrong_route_bad_evidence_or_stale_result_stops_the_series(self):
        for fault in ("route=CachedVbc", "route=CompiledAot", "route=ProjectInterpreter",
                      "missing", "duplicate", "negative", "scope", "broken-second", "overflow",
                      "exit", "miss-on-repeat", "hit-on-edit", "stale"):
            phase = {"miss-on-repeat": "repeat", "hit-on-edit": "edit", "stale": "edit"}.get(
                fault, "clean")
            with self.subTest(fault=fault):
                rows = self.run_workload(fault)["samples"]
                self.assertEqual(rows[-1]["phase"], phase)
                self.assertTrue(all(r["ok"] for r in rows[:-1]))
                self.assertFalse(rows[-1]["ok"], rows[-1])
                self.assertIn("stderr", rows[-1])
                if fault == "exit":
                    self.assertEqual(rows[-1]["rc"], 17)
                json.dumps(rows, allow_nan=False)
        for route in ("CachedVbc", "ProjectAot", "Interpreter"):
            with self.subTest(project_route=route):
                rows = self.run_workload("route=" + route, project=True)["samples"]
                self.assertEqual(len(rows), 1)
                self.assertFalse(rows[0]["ok"])
        for fault, phase in [("project-cache", "repeat"), ("stale", "edit")]:
            with self.subTest(project_failure=fault):
                rows = self.run_workload(fault, project=True)["samples"]
                self.assertEqual(rows[-1]["phase"], phase)
                self.assertFalse(rows[-1]["ok"])

    def test_project_cache_requires_hits_only_for_unchanged_sources(self):
        rows = self.run_workload("project-cache", project=True, project_cache=True)["samples"]
        self.assertTrue(all(r["ok"] for r in rows), rows)
        self.assertEqual([r["route"] for r in rows],
                         ["ProjectInterpreter", "ProjectCachedVbc", "ProjectCachedVbc",
                          "ProjectInterpreter", "ProjectCachedVbc"])
        for fault, phase in [("", "repeat"), ("project-cache-stale-hit", "edit"),
                             ("project-cache-late-miss", "repeat-edit")]:
            with self.subTest(fault=fault):
                rows = self.run_workload(fault, project=True, project_cache=True)["samples"]
                self.assertEqual(rows[-1]["phase"], phase)
                self.assertFalse(rows[-1]["ok"])

    def test_timeout_is_not_success_even_after_stdout_and_route(self):
        self.args.timeout = 1
        for fault in ("timeout", "closed-pipes"):
            with self.subTest(fault=fault):
                row, = self.run_workload(fault)["samples"]
                self.assertFalse(row["ok"])
                self.assertEqual(row["timeout_s"], 1)
                self.assertEqual(row["phase"], "clean")
                if hasattr(os, "wait4"):
                    with self.assertRaises(ChildProcessError):
                        os.waitpid(self.events()[-1][2], os.WNOHANG)

    @unittest.skipUnless(os.name == "posix", "process groups and inherited pipes")
    def test_exited_leader_cannot_leave_an_inherited_pipe_open(self):
        import fcntl
        self.args.timeout = 1
        start = time.monotonic()
        row, = self.run_workload("inherited-pipe")["samples"]
        self.assertLess(time.monotonic() - start, 5)
        self.assertFalse(row["ok"])
        self.assertEqual(row["timeout_s"], 1)
        leader = self.events()[0][2]
        with self.assertRaises(ChildProcessError):
            os.waitpid(leader, os.WNOHANG)
        # An orphan may briefly be a zombie. Its file lock proves whether
        # the writer was stopped without relying on how fast init reaps it.
        with (self.root / "writer").open("r+") as lock:
            self.assertEqual(int(lock.read()), leader)
            deadline = time.monotonic() + 1
            while True:
                try:
                    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    break
                except BlockingIOError:
                    if time.monotonic() >= deadline:
                        self.fail("inherited writer still running after timeout")
                    time.sleep(0.01)

    def test_existing_project_preserves_manifest_case_and_prefers_canonical(self):
        files, expected = bench.calibration(2, 2, 20, True)
        self.args.stdout = self.root / "answer"
        self.args.stdout.write_bytes(expected)
        self.args.repeats = 1
        for index, names in enumerate([("verum.toml",), ("Verum.toml",),
                                       ("Verum.toml", "verum.toml")]):
            with self.subTest(names=names):
                project = self.root / str(index)
                self.args.input = project
                (project / "src").mkdir(parents=True)
                for name, source in files.items():
                    if name.startswith("src/"):
                        (project / name).write_bytes(source.encode())
                (project / names[0]).write_text(bench.MANIFEST)
                if len(names) == 2 and not (project / names[1]).exists():
                    (project / names[1]).write_text("different manifest")
                result = self.run_workload(project=True)
                self.assertEqual([r["ok"] for r in result["samples"]], [True, True])
                self.assertNotIn("edit", result)
                self.assertEqual({k for k in result["inputs"] if k.endswith(".toml")}, {names[0]})
                self.assertEqual(result["inputs"][names[0]], bench.digest(project / names[0]))

    def test_existing_input_is_copied_without_edits_and_stdout_must_match_exactly(self):
        source = self.root / "main.vr"
        files, expected = bench.calibration(2, 2, 20, False)
        source.write_bytes(files["main.vr"].encode())
        answer = self.root / "answer"
        (self.root / "fault").write_text("")
        argv = ["measure", "--verum", str(self.exe), "--work-dir", str(self.root),
                "--input", str(source), "--stdout", str(answer), "--repeats", "1"]
        for contents, status in [(expected, 0), (expected.rstrip(), 1)]:
            answer.write_bytes(contents)
            out = io.StringIO()
            with patch.object(sys, "argv", argv), redirect_stdout(out):
                self.assertEqual(bench.main(), status)
            report = json.loads(out.getvalue())
            self.assertIsNone(report["calibration"])
            workload, = report["workloads"]
            self.assertNotIn("edit", workload)
            self.assertEqual([s["phase"] for s in workload["samples"]],
                             ["clean"] if status else ["clean", "repeat"])
            self.assertEqual(source.read_bytes(), files["main.vr"].encode())


if __name__ == "__main__":
    unittest.main()
