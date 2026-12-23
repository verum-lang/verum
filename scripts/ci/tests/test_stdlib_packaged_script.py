#!/usr/bin/env python3
"""Exercise package selection and the script verdict without a native compiler."""

import io
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile
import unittest
from unittest.mock import patch
import zipfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import check_packaged_script as guard


class PackagedScriptTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.asset = Path(tmp.name) / "release.zip"
        with zipfile.ZipFile(self.asset, "w") as archive:
            archive.writestr("verum.exe", b"payload")
            archive.writestr("core/shadow.vr", b"unrelated")

    def tar(self, mode):
        asset = self.asset.with_suffix(".tar.gz")
        with tarfile.open(asset, "w:gz") as archive:
            entry = tarfile.TarInfo("verum")
            entry.mode, entry.size = mode, 7
            archive.addfile(entry, io.BytesIO(b"payload"))
        return asset

    @staticmethod
    def reply(argv):
        _, script, _ = argv
        lines = script.read_text().splitlines()
        if "typo" not in lines[-1]:
            return subprocess.CompletedProcess(argv, 0, "hello, script 6\n", "")
        pos = f"{script}:{len(lines)}:{lines[-1].index('typo') + 1}"
        return subprocess.CompletedProcess(argv, 1, "",
            f"error<E100>: unbound variable: typo\n  --> {pos}\nerror: compilation failed with 1 error\n")

    def test_uses_only_the_root_payload_and_edits_one_script_outside_cwd(self):
        for asset, name in [(self.asset, "verum.exe"), (self.tar(0o755), "verum")]:
            def invoke(argv, *, cwd, env, timeout, **kwargs):
                binary, script, argument = argv
                self.assertEqual(binary.name, name)
                self.assertEqual(binary.read_bytes(), b"payload")
                self.assertEqual(list(binary.parent.iterdir()), [binary])
                self.assertTrue(binary.is_absolute() and script.is_absolute())
                self.assertNotIn(cwd, (script.parent, binary.parent))
                self.assertEqual(env["PATH"], str(binary.parent))
                self.assertNotIn("VERUM_STDLIB_PATH", env)
                self.assertEqual(argument, "hello, script")
                self.assertGreater(timeout, 0)
                return self.reply(argv)

            with self.subTest(asset=asset), patch.dict(os.environ, VERUM_STDLIB_PATH="/poison"), \
                    patch.object(subprocess, "run", side_effect=invoke) as run:
                guard.check(asset)
                self.assertEqual(run.call_count, 2)
                self.assertEqual(run.call_args_list[0].args, run.call_args_list[1].args)

    def test_missing_unix_execute_bit_is_not_repaired(self):
        with patch.object(subprocess, "run") as run, self.assertRaises(guard.InspectionError):
            guard.check(self.tar(0o644))
        run.assert_not_called()

    def test_rejects_wrong_output_stale_success_crash_and_misreported_error(self):
        for case in ("wrong answer", "stale", "crash", "extra", "wrong code", "wrong line", "wrong column"):
            def invoke(argv, **kwargs):
                result = self.reply(argv)
                if result.returncode == 0:
                    if case == "wrong answer":
                        result.stdout = "hello, script 7\n"
                elif case == "stale":
                    result.returncode, result.stdout, result.stderr = 0, "hello, script 6\n", ""
                elif case == "crash":
                    result.returncode = -11
                elif case == "extra":
                    result.stderr += "error<E200>: another error\n"
                elif case == "wrong code":
                    result.stderr = result.stderr.replace("E100", "E200")
                elif case == "wrong line":
                    result.stderr = result.stderr.replace(":6:23", ":5:23")
                elif case == "wrong column":
                    result.stderr = result.stderr.replace(":6:23", ":6:22")
                return result

            with self.subTest(case=case), patch.object(subprocess, "run", side_effect=invoke), \
                    self.assertRaises(RuntimeError):
                guard.check(self.asset)


if __name__ == "__main__":
    unittest.main()
