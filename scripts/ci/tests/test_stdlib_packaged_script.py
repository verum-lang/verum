#!/usr/bin/env python3
"""Exercise package selection and the script verdict without a native compiler."""

import hashlib
import io
import json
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


def script_only(asset):
    with guard.packaged_binary(asset, runnable=True) as binary, tempfile.TemporaryDirectory() as scratch:
        guard.check_script(binary, scratch)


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
        if argv[1:] == ["--version"]:
            return subprocess.CompletedProcess(argv, 0, "verum 1.0.0\n", "")
        _, script, _ = argv
        lines = script.read_text().splitlines()
        if "typo" not in lines[-1]:
            return subprocess.CompletedProcess(argv, 0, "hello, script 6\n", "")
        pos = f"{script}:{len(lines)}:{lines[-1].index('typo') + 1}"
        return subprocess.CompletedProcess(argv, 101, "",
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
                script_only(asset)
                self.assertEqual(run.call_count, 2)
                self.assertEqual(run.call_args_list[0].args, run.call_args_list[1].args)

    def test_missing_unix_execute_bit_is_not_repaired(self):
        with patch.object(subprocess, "run") as run, self.assertRaises(guard.InspectionError):
            script_only(self.tar(0o644))
        run.assert_not_called()

    def test_rejects_wrong_output_stale_success_crash_and_misreported_error(self):
        for case in ("wrong answer", "stale", "crash", "generic failure", "panic", "trailing failure",
                     "extra", "wrong code", "wrong line", "wrong column"):
            def invoke(argv, **kwargs):
                result = self.reply(argv)
                if result.returncode == 0:
                    if case == "wrong answer":
                        result.stdout = "hello, script 7\n"
                elif case == "stale":
                    result.returncode, result.stdout, result.stderr = 0, "hello, script 6\n", ""
                elif case == "crash":
                    result.returncode = -11
                elif case == "generic failure":
                    result.returncode = 1
                elif case == "panic":
                    result.stderr = "thread 'main' panicked at src/main.rs:1:1\n" + result.stderr
                elif case == "trailing failure":
                    result.stderr += "fatal runtime error\n"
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
                script_only(self.asset)

    def production_inputs(self, asset):
        asset = asset.rename(asset.with_name("verum-v1.0.0-host" + "".join(asset.suffixes)))
        archive = asset.parent / "runtime.vbca"
        archive.write_bytes(b"ayloa")
        expected = "a" * 64
        receipt = archive.with_suffix(".vbca.receipt")
        receipt.write_text(f"verum-stdlib-bake-v2\ntarget=host\narchive={expected}\n")
        log = asset.parent / "build.log"
        log.write_text(f"warning: verum_compiler@1.0: Stdlib availability archive={expected} "
                       "unavailable_operations=0 affected_modules=0\n"
                       "    Finished `release` profile [optimized] target(s) in 24s\n")
        return asset, archive, log

    def test_exact_payload_is_inspected_by_the_packaged_decoder_on_both_hosts(self):
        for asset, name in [(self.asset, "verum.exe"), (self.tar(0o755), "verum")]:
            asset, archive, log = self.production_inputs(asset)

            def inspect(path, decoder, **kwargs):
                self.assertEqual(kwargs["expected_archive"], "a" * 64)
                self.assertEqual(Path(decoder).name, name)
                self.assertEqual(Path(decoder).read_bytes(), b"payload")
                self.assertNotEqual(path, archive)
                self.assertEqual(path.read_bytes(), archive.read_bytes())
                return 5, []

            with self.subTest(name=name), patch.object(guard, "check_size", return_value=0), \
                    patch.object(guard, "inspect_archive", side_effect=inspect) as inspect_mock, \
                    patch.object(subprocess, "run", side_effect=lambda argv, **kw: self.reply(argv)):
                report = guard.check(asset, archive, log)
                self.assertEqual(inspect_mock.call_count, 2)
                self.assertEqual(inspect_mock.call_args.kwargs["marker"], guard.RUNTIME_MARKER)
                self.assertEqual(report["asset_sha256"], guard.digest(asset))
                self.assertEqual(report["binary_sha256"], hashlib.sha256(b"payload").hexdigest())
                self.assertEqual(report["archive_sha256"], guard.digest(archive))
                self.assertEqual((report["archive_offset"], report["archive_bytes"]), (1, 5))
                self.assertEqual((report["script"], report["diagnostic"]), ("pass", "E100"))

    def test_extracted_version_must_match_even_when_binary_and_bake_match(self):
        asset, archive, log = self.production_inputs(self.asset)
        asset = asset.rename(asset.with_name("verum-v1.0.0-rc.1-host.zip"))
        with patch.object(subprocess, "run", side_effect=lambda argv, **kw: self.reply(argv)) as run, \
                self.assertRaisesRegex(RuntimeError, "does not match version 1.0.0-rc.1"):
            guard.check(asset, archive, log)
        self.assertEqual(run.call_count, 1)
        self.assertEqual(run.call_args.args[0][1:], ["--version"])

    def test_clean_receipt_from_another_archive_cannot_certify_a_complete_scan(self):
        asset, archive, log = self.production_inputs(self.asset)
        report = dict(is_stdlib=True, module_count=1, modules_scanned=1,
                      string_count=1, match_count=0, matches=[])
        for field in ({}, {"archive_blake3": "b" * 64}, {"archive_blake3": None}):
            result = subprocess.CompletedProcess([], 0, json.dumps({**report, **field}).encode(), b"")
            with self.subTest(field=field), patch.object(guard, "check_size", return_value=0), \
                    patch.object(guard, "check_script"), patch.object(subprocess, "run", return_value=result), \
                    self.assertRaisesRegex(ValueError, "producer receipt"):
                guard.check(asset, archive, log)

    def test_receipt_target_counts_and_archive_must_match_before_running(self):
        asset, archive, log = self.production_inputs(self.asset)
        original = log.read_text()
        with patch.object(guard, "check_script") as run:
            for changed in ["", original * 2, original.replace("a" * 64, "b" * 64),
                            original.replace("=0", "=1")]:
                log.write_text(changed)
                with self.assertRaises(ValueError):
                    guard.check(asset, archive, log)
            log.write_text(original)
            with self.assertRaisesRegex(ValueError, "wrong target"):
                guard.check(asset.with_name("verum-v1-other.zip"), archive, log)
            run.assert_not_called()

    def test_absent_payload_and_failed_decodes_cannot_pass(self):
        asset, archive, log = self.production_inputs(self.asset)
        with patch.object(guard, "check_script"), patch.object(guard, "inspect_archive") as scan:
            with self.assertRaisesRegex(ValueError, "size limits"):
                guard.check(asset, archive, log)
            with patch.object(guard, "check_size", return_value=0):
                archive.write_bytes(b"other")
                with self.assertRaisesRegex(ValueError, "does not embed"):
                    guard.check(asset, archive, log)
                scan.assert_not_called()
                archive.write_bytes(b"ayloa")
                for results, message in [
                    ([ValueError("partial decode")], "partial decode"),
                    ([(5, [("a", 1, "[lenient] f compiled to panic-stub: failed")])], "panic stubs"),
                    ([(5, []), (5, [("b", 2, "F() is not implemented")])], "unavailable runtime"),
                ]:
                    scan.side_effect = results
                    with self.assertRaisesRegex(ValueError, message):
                        guard.check(asset, archive, log)


if __name__ == "__main__":
    unittest.main()
