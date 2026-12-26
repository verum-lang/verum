import argparse
import itertools
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import compare_script_hosts as hosts


class HostComparisonTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        paths = {name: self.root / name for name in hosts.EXTENSIONS}
        for host, path in paths.items():
            path.write_bytes(host.encode())
        self.args = argparse.Namespace(work_dir=self.root, cold=2, warm=5, loops=2,
                                       timeout=7, **paths)
        self.launches = []

    def launch(self, command, *, cwd, env, stdin, capture_output, timeout, check=False):
        exe = Path(command[0])
        host = exe.name
        self.assertEqual(cwd.parent.parent, self.root)
        for name in ("HOME", "TMPDIR", "TEMP", "USERPROFILE"):
            self.assertEqual(env[name], str(cwd))
        for name in ("VERUM_TRACE_WANTED", "NODE_OPTIONS", "BUN_INSTALL", "DENO_AUTH_TOKENS", "PYTHONPATH"):
            self.assertNotIn(name, env)
        if host == "deno":
            self.assertEqual(env["DENO_DIR"], str(cwd / ".deno"))
            self.assertEqual(env["DENO_NO_UPDATE_CHECK"], "1")
            for flag in ("--no-config", "--no-lock", "--no-remote", "--no-npm", "--cached-only", "--no-prompt"):
                self.assertIn(flag, command)
        else:
            self.assertNotIn("DENO_DIR", env)
        self.assertEqual(timeout, 7)
        self.assertEqual(stdin, subprocess.DEVNULL)
        self.assertTrue(capture_output)
        if check:
            self.assertEqual(command[1], {"verum": "--version", "python": "-c", "deno": "eval"}.get(host, "-e"))
            if host == "deno":
                self.assertIn("Deno.execPath()", command[-1])
                self.assertIn("Deno.version.deno", command[-1])
            output = b"verum 1.0\n" if host == "verum" else json.dumps([host, str(exe), "1.0"]).encode()
            return subprocess.CompletedProcess(command, 0, output, b"")
        name, ext = command[-1].split(".")
        self.assertEqual(ext, hosts.EXTENSIONS[host])
        if host == "deno":
            self.assertEqual(command[1], "run")
            self.assertIn("--deny-net", command)
            self.assertFalse(any(arg.startswith("--allow") for arg in command))
        else:
            self.assertEqual(command[1:-1], ["run", "--interp"] if host == "verum" else [])
        self.assertEqual((cwd / command[-1]).read_bytes(), hosts.SOURCES[ext][name].encode())
        marker = cwd / "cache-marker"
        cached = marker.exists()
        if not cached:
            self.assertEqual(list(cwd.iterdir()), [cwd / command[-1]])
            marker.touch()
        self.launches.append((host, name, cached, cwd))
        route = "cached VBC" if cached else "interpreter"
        stderr = f"Running {name}.vr ({route})\n".encode() if host == "verum" else b""
        output = b"hello\n" if name == "hello" else b"534766 80000000\n"
        return subprocess.CompletedProcess(command, 0, output, stderr)

    def test_profiles_use_separate_processes_and_rotate_each_workload(self):
        injected = dict(VERUM_TRACE_WANTED="1", NODE_OPTIONS="--inspect", BUN_INSTALL="x", PYTHONPATH="x",
                        DENO_DIR="/outside", DENO_AUTH_TOKENS="x", DENO_NO_UPDATE_CHECK="0")
        with patch.dict(os.environ, injected), patch.object(hosts.platform, "platform", return_value="test"), \
                patch.object(subprocess, "run", self.launch), patch.object(hosts.bench, "resource", True), \
                patch.object(hosts.time, "perf_counter_ns", side_effect=itertools.count(0, 100_000_000)), \
                patch.object(hosts, "cpu_seconds", side_effect=itertools.count(0, 0.125)):
            report = hosts.run(self.args)
        self.assertEqual(report["steps"], 200_000)
        self.assertEqual(report["checksum"], 534766)
        self.assertEqual(len(self.launches), 55)
        self.assertEqual(set(report["hosts"]), {"verum", "node", "bun", "python", "deno"})
        for host in ("node", "bun", "deno"):
            self.assertEqual(report["hosts"][host]["extension"], "js")
        self.assertEqual(report["source"]["js"]["loop"].count("process.hrtime.bigint()"), 2)
        self.assertEqual([r[0] for r in self.launches], [h for row in report["order"] for h in row["hosts"]])
        leads = [row["hosts"][0] for row in report["order"]
                 if row["phase"] == "warm" and row["workload"] == "hello"]
        self.assertCountEqual(leads, hosts.EXTENSIONS)
        for host, result in report["hosts"].items():
            self.assertEqual(result["version"], "1.0")
            for name, count in (("hello", 5), ("loop", 2)):
                runs = [(cached, path) for h, n, cached, path in self.launches if (h, n) == (host, name)]
                self.assertNotEqual(runs[0][1], runs[1][1])
                self.assertEqual(runs[2:], [(True, runs[1][1])] * count)
                self.assertEqual(result[name]["cold"]["wall_ms"]["samples"], [100, 100])
                self.assertEqual(result[name]["warm"]["cpu_ms"]["samples"], [125] * count)
            self.assertEqual(result["loop"]["warm"]["ns_per_step"]["samples"], [400, 400])
            self.assertNotIn("ns_per_step", result["hello"]["cold"])
        self.assertEqual({p.name for p in self.root.iterdir()}, set(hosts.EXTENSIONS))
        json.dumps(report, allow_nan=False)

    def test_deno_is_opt_in_without_path_discovery(self):
        self.args.deno = None
        self.args.warm = 4
        with patch.object(hosts.platform, "platform", return_value="test"), \
                patch.object(subprocess, "run", self.launch):
            report = hosts.run(self.args)
        self.assertEqual(set(report["hosts"]), {"verum", "python", "node", "bun"})
        self.assertEqual(len(self.launches), 40)
        self.assertTrue(all("deno" not in row["hosts"] for row in report["order"]))

    def test_rejects_wrong_runtime_or_launcher(self):
        for expected, host, executable in (("node", "bun", self.args.node), ("node", "node", self.args.bun),
                                           ("deno", "node", self.args.deno), ("deno", "deno", self.args.node)):
            output = json.dumps([host, str(executable), "v1"]).encode()
            with patch.object(subprocess, "run", return_value=subprocess.CompletedProcess([], 0, output, b"")), \
                    self.assertRaises(ValueError):
                hosts.version(expected, getattr(self.args, expected), self.root, 1)
        self.args.node = self.args.bun
        with self.assertRaises(ValueError):
            hosts.run(self.args)

    def test_refuses_bad_checksum_route_output_and_process_failure(self):
        for host, status, out, err in [
            ("verum", 0, b"534766 100\n", b"Running loop.vr (interpreter)"),
            ("python", 0, b"534767 100\n", b""),
            ("node", 0, b"534766 100\nextra", b""),
            ("bun", 1, b"534766 100\n", b""),
            ("deno", 0, b"534766 100\n", b"warning\n"),
            ("deno", 0, b"534765 100\n", b""),
            ("deno", 0, b"534766 0\n", b""),
        ]:
            child = subprocess.CompletedProcess([], status, out, err)
            with self.subTest(host=host), patch.object(subprocess, "run", return_value=child), \
                    self.assertRaises(RuntimeError):
                hosts.sample([], host, self.root, "loop", True, 534766, 1)

    def test_all_sources_share_the_exact_iteration_bound(self):
        for source in hosts.SOURCES.values():
            self.assertIn(f"i < {hosts.bench.ITERATIONS}", source["loop"])
            self.assertIn("(value * 33 + i) % 1000003", source["loop"])
            self.assertIn("value = step(value, i)", source["loop"])


if __name__ == "__main__":
    unittest.main()
