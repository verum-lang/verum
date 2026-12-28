"""Native measurements must be attributable to the current invocation."""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import measure_native_project as native


TRACE = b"[verum-passes] running: globaldce,default<O3> (arity_collisions=0)\n"
HEADERS = """Idx Name Size VMA Type
 0 __text 00000010 00000000 TEXT
 1 .rodata 00000800 00000010 DATA
 2 .text.foo 0000000a 00000810 TEXT
 3 .bss 00000001 0000081a BSS
"""


class NativeProject(unittest.TestCase):
    def test_records_executed_pipeline_in_order(self):
        second = TRACE.replace(b"globaldce,default<O3>", b"always-inline,globaldce")
        self.assertEqual(native.pipeline(TRACE + second),
                         ["globaldce,default<O3>", "always-inline,globaldce"])
        with self.assertRaises(ValueError):
            native.pipeline(b"--release -O3\n")

    def test_all_code_sections_are_counted_once_in_hex(self):
        self.assertEqual(native.code_sections(HEADERS, 4096), [
            dict(index=0, name="__text", size=16),
            dict(index=2, name=".text.foo", size=10),
        ])
        for headers in ("", HEADERS + HEADERS, HEADERS.replace("TEXT", "DATA"),
                        HEADERS.replace("00000010", "Z"), HEADERS.replace("00000010", "ffff")):
            with self.subTest(headers=headers), self.assertRaises(ValueError):
                native.code_sections(headers, 4096)

    def test_override_must_match_the_observed_pipeline(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            output = subprocess.CompletedProcess([], 0, b"", TRACE)
            with patch.object(native.subprocess, "run", return_value=output) as run:
                with self.assertRaisesRegex(ValueError, "observed"):
                    native.build(root / "compiler", root, root, [], 1, "always-inline,globaldce")
                self.assertEqual(run.call_args.kwargs["env"]["VERUM_PASSES_OVERRIDE"], "always-inline,globaldce")
                native.build(root / "compiler", root, root, [], 1, None)
                self.assertNotIn("VERUM_PASSES_OVERRIDE", run.call_args.kwargs["env"])

    def test_rejects_partial_stale_or_modified_build(self):
        for case in ("stale", "missing", "ambiguous", "modified", "failed", "no_trace"):
            with self.subTest(case=case), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                compiler = root / "compiler"
                compiler.write_bytes(b"test")
                output = root / "app/target/release"
                if case == "stale":
                    output.mkdir(parents=True)
                    (output / "calibration.o").write_bytes(b"old")

                def run(cmd, cwd, env, **kwargs):
                    self.assertIn("--emit-obj", cmd)
                    self.assertEqual(env["VERUM_NO_OBJECT_CACHE"], "1")
                    output.mkdir(parents=True)
                    if case != "missing":
                        (output / "calibration.o").write_bytes(b"new")
                    if case == "ambiguous":
                        (output / "calibration.obj").write_bytes(b"other")
                    if case == "modified":
                        (cwd / "verum.toml").write_bytes(b"modified")
                    return subprocess.CompletedProcess(cmd, int(case == "failed"), b"",
                                                       b"" if case == "no_trace" else TRACE)

                with patch.object(native.subprocess, "run", side_effect=run), \
                        self.assertRaises((ValueError, RuntimeError)):
                    native.measure(compiler, root, {"verum.toml": "original"}, root, 10)

    def test_no_sample_for_failed_execution_or_changed_pipeline(self):
        for case in ("wrong_output", "error", "stderr", "different_passes", "missing_executable"):
            with self.subTest(case=case), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)

                def link(exe, project, *_):
                    if case != "missing_executable":
                        path = project / "target/release/calibration"
                        path.parent.mkdir(parents=True)
                        path.write_bytes(b"binary")
                    return 10, ["O0" if case == "different_passes" else "O3"]

                observation = ({"rc": int(case == "error")},
                               b"0\n" if case == "wrong_output" else b"42\n",
                               b"failure" if case == "stderr" else b"")
                with patch.object(native, "build", side_effect=link), \
                        patch.object(native.bench, "observe", return_value=observation), \
                        self.assertRaises(ValueError):
                    native.execute(root / "compiler", root, {}, b"42\n",
                                   {"pipelines": ["O3"], "override": None}, 10, 1)


    def test_machine_replay_shares_ir_and_separates_the_cli_from_the_backend(self):
        for mode in ("equal", "different_backend", "different_cli", "changed_import", "unstable",
                     "wrong_host", "no_dump", "two_dumps", "diagnostic", "empty"):
            with self.subTest(mode=mode), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                (root / "llc").write_bytes(b"tool")
                (root / "image.o").write_bytes(b"cli")
                build = root / "target/build"
                build.mkdir(parents=True)
                ir = b'target triple = "arm64-test"\n'
                if mode != "no_dump":
                    (build / "app.ll").write_bytes(ir)
                if mode == "two_dumps":
                    (build / "other.ll").write_bytes(ir)
                host = b"other" if mode == "wrong_host" else b"arm64-test"
                version = b"LLVM version test\n  Default target: " + host + b"\n"
                levels = []

                def run(cmd, input, **kwargs):
                    self.assertEqual(input, ir)
                    levels.append(cmd[1])
                    data = b"changed" if mode == "unstable" and len(levels) == 4 else cmd[1].encode()
                    return subprocess.CompletedProcess(
                        cmd, 0, b"" if mode == "empty" else data, b"warning" if mode == "diagnostic" else b"")

                def inspect(image, *_):
                    changed = (image == b"changed" or (mode == "different_cli" and image == b"cli")
                               or (mode == "different_backend" and image == b"-O3"))
                    return dict(listing_sha256="b" if changed else "a", sections=["text"],
                                undefined=["new"] if mode == "changed_import" and image == b"-O3" else [])

                with patch.object(native.subprocess, "run", side_effect=run), \
                        patch.object(native.subprocess, "check_output", return_value=version), \
                        patch.object(native, "machine_snapshot", side_effect=inspect):
                    def compare():
                        return native.replay_machine(root, root / "image.o", root, 5)
                    if mode in ("equal", "different_backend", "different_cli", "changed_import"):
                        row = compare()
                        self.assertEqual(levels, ["-O2", "-O3", "-O3", "-O2"])
                        self.assertEqual(row["default_matches_cli"], mode != "different_cli")
                        self.assertEqual(row["same_machine_output"], mode in ("equal", "different_cli"))
                    else:
                        with self.assertRaises((ValueError, RuntimeError)):
                            compare()

    def test_listing_needs_instructions_in_addition_to_text_headers(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for text in (b"no decoded instructions", b"  0: d65f03c0   ret"):
                with patch.object(native.subprocess, "check_output",
                                  side_effect=[HEADERS.encode(), text, b"entry\n"]):
                    if text.startswith(b"no"):
                        with self.assertRaises(ValueError):
                            native.machine_snapshot(bytes(100), root, root, 5)
                    else:
                        snap = native.machine_snapshot(bytes(100), root, root, 5)
                        self.assertEqual(snap["code_bytes"], 26)
                        self.assertEqual(snap["undefined"], ["entry"])


if __name__ == "__main__":
    unittest.main()
