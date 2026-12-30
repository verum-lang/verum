"""Synthetic file and receipt controls only. Never execute a proof worker."""

from copy import deepcopy
import os
from pathlib import Path
import struct
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "gst"))
import check_linux_pair as pair


CHECKER, ELABORATOR = "a" * 64, "b" * 64
READELF = """ELF Header:
  Type: DYN (Position-Independent Executable file)
Program Headers:
  LOAD  0x0
  INTERP  0x0
  [Requesting program interpreter: /lib64/ld-linux-x86-64.so.2]
  (NEEDED) Shared library: [libc.so.6]
  (NEEDED) Shared library: [libgcc_s.so.1]
  (VERNEED) 0x1234
  (VERNEEDNUM) 2
Version needs section '.gnu.version_r' contains 2 entries:
  000000: Version: 1  File: libgcc_s.so.1  Cnt: 1
  0x0010:   Name: GCC_3.0  Flags: none  Version: 3
  0x0020: Version: 1  File: libc.so.6  Cnt: 2
  0x0030:   Name: GLIBC_2.9  Flags: none  Version: 4
  0x0040:   Name: GLIBC_2.34  Flags: none  Version: 2
"""


def fake_header(machine=62, abi=0):
    header = bytearray(64)
    header[:8] = b"\x7fELF\x02\x01\x01" + bytes([abi])
    struct.pack_into("<HHIQ", header, 16, 3, machine, 1, 0x1000)
    struct.pack_into("<H", header, 52, 64)
    return bytes(header)


class LinuxPairInputs(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.source = self.root / pair.SOURCE
        self.native = self.root / pair.NATIVE
        for path in (self.source, self.native):
            path.write_bytes(fake_header() + path.name.encode())
            path.chmod(0o700)
        self.pin = dict(schema="gst-verum-toolchain/1", profile="verum-native/1",
                        checker=CHECKER, source_sha256=pair.sha(self.source.read_bytes()),
                        native_sha256=pair.sha(self.native.read_bytes()))
        self.manifest = self.root / "linux.json"
        self.digest = self.save_pin(self.pin)

    def save_pin(self, policy):
        data = pair.encode(policy) + b"\n"
        self.manifest.write_bytes(data)
        return pair.sha(data)

    def qualify(self, stage=None, gst=None):
        return pair.qualify(self.root, self.manifest, self.digest, ELABORATOR, stage, gst)

    def test_raw_pin_precedes_decode_and_a_consistent_replacement_cannot_authorize_itself(self):
        self.assertEqual(pair.load_pin(self.manifest, self.digest), self.pin)
        with patch.object(pair.gate, "decode") as decode, patch.object(pair.gate, "invoke") as invoke:
            self.manifest.write_bytes(pair.encode(self.pin))  # Same object, missing final LF.
            with self.assertRaisesRegex(ValueError, "manifest SHA-256 mismatch"):
                self.qualify()
            for exe in (self.source, self.native):
                exe.write_bytes(exe.read_bytes() + b"other")
            replacement = dict(self.pin, source_sha256=pair.sha(self.source.read_bytes()),
                               native_sha256=pair.sha(self.native.read_bytes()))
            self.save_pin(replacement)
            pair.check_inputs(self.root, replacement, ELABORATOR)
            with self.assertRaisesRegex(ValueError, "manifest SHA-256 mismatch"):
                self.qualify()
            decode.assert_not_called()
            invoke.assert_not_called()

    def test_bounded_manifest_and_duplicate_fields(self):
        raw = pair.encode(self.pin)
        for data, reason in ((raw + b" " * (65537 - len(raw)), "64 KiB"),
                             (b'{"schema":"unknown",' + raw[1:], "duplicate JSON field")):
            self.manifest.write_bytes(data)
            with self.assertRaisesRegex(ValueError, reason):
                pair.load_pin(self.manifest, pair.sha(data))
        self.manifest.write_bytes(raw.ljust(65536))
        self.assertEqual(pair.load_pin(self.manifest, pair.sha(raw.ljust(65536))), self.pin)

    def test_noesis_limits_each_executable_before_hashing_or_copying(self):
        self.assertEqual(pair.MAX_WORKER_BYTES, 32 << 20)
        with patch.object(pair.gate, "verify_pair") as verify:
            for exe in (self.source, self.native):
                # Sparse files, no 32 MiB read or copy in this test.
                with exe.open("r+b") as stream:
                    stream.truncate(pair.MAX_WORKER_BYTES)
                    pair.check_inputs(self.root, self.pin, ELABORATOR)
                    verify.assert_called_once()
                    verify.reset_mock()
                    for size in (pair.MAX_WORKER_BYTES + 1, 0):
                        stream.truncate(size)
                        with self.assertRaisesRegex(ValueError, "32 MiB"):
                            pair.check_inputs(self.root, self.pin, ELABORATOR)
                        verify.assert_not_called()
                    stream.truncate(64)

    def test_gst_policy_compares_checker_and_elaborator_before_reading_cases(self):
        canonical = self.root / "canon" / "verum-toolchain.json"
        canonical.parent.mkdir()
        canonical.write_bytes(self.manifest.read_bytes())
        with patch.object(pair.gate, "read", return_value=canonical.read_bytes()) as read:
            for change, identity, message in ((dict(checker="c" * 64), pair.gate.GST_ELABORATOR, "checker"),
                                               ({}, ELABORATOR, "elaborator")):
                with self.assertRaisesRegex(ValueError, message):
                    pair.gst_controls(self.root, self.manifest, dict(self.pin, **change), identity)
                read.assert_called_once_with(self.root, "canon/verum-toolchain.json", pair.gate.MODULE_GST)
                read.reset_mock()
            with self.assertRaisesRegex(ValueError, "separate"):
                pair.gst_controls(self.root, canonical, self.pin, pair.gate.GST_ELABORATOR)
            read.assert_not_called()

    def test_direct_mode_checks_the_whole_fixture_before_native_replay(self):
        query = dict(profile=pair.gate.PI, declaration="probe")
        expected = dict(status="verified", judgment=pair.judgment())
        forged = dict(expected, judgment=pair.judgment(importing=True))
        with patch.object(pair.gate, "invoke", return_value=(0, forged, "synthetic")) as invoke, \
                patch.object(pair.gate, "replay") as replay:
            with self.assertRaisesRegex(ValueError, "direct report mismatch"):
                pair.check_legacy(self.source, CHECKER, [(query, expected, True)])
            self.assertEqual(invoke.call_args.args[0], [self.source, "--worker"])
            replay.assert_not_called()

    def test_both_identities_are_required_before_inspection_or_execution(self):
        pair.check_inputs(self.root, self.pin, ELABORATOR)
        with patch.object(pair, "host_version", return_value="2.39"), \
                patch.object(pair, "inspect") as inspect, patch.object(pair.gate, "invoke") as invoke:
            for path in (self.source, self.native):
                original = path.read_bytes()
                path.write_bytes(original + b"changed")
                with self.subTest(path=path), self.assertRaisesRegex(ValueError, "incompatible_toolchain"):
                    self.qualify()
                path.write_bytes(original)
            for change in (dict(native_sha256=self.pin["source_sha256"]), dict(checker=""),
                           dict(profile="verum-native/2"), dict(extra=True)):
                with self.subTest(change=change), self.assertRaises(ValueError):
                    self.digest = self.save_pin(dict(self.pin, **change))
                    self.qualify()
            self.digest = self.save_pin(self.pin)
            with self.assertRaises(ValueError):
                self.qualify(self.root)
            inspect.assert_not_called()
            invoke.assert_not_called()

    def test_non_executable_and_linked_files_are_not_delivery_inputs(self):
        self.native.chmod(0o600)
        with self.assertRaisesRegex(ValueError, "regular executable"):
            pair.check_inputs(self.root, self.pin, ELABORATOR)
        other = self.native.rename(self.root / "other")
        other.chmod(0o700)
        self.native.symlink_to(other)
        with self.assertRaisesRegex(ValueError, "regular executable"):
            pair.check_inputs(self.root, self.pin, ELABORATOR)

    def test_linux_host_architecture_and_gnu_runtime_are_required(self):
        with patch.object(sys, "platform", "linux"), patch.dict(os.environ, clear=True), \
                patch.object(pair.platform, "machine", return_value="x86_64") as arch, \
                patch.object(pair.platform, "freedesktop_os_release",
                             return_value=dict(ID="ubuntu", VERSION_ID="24.04")) as release, \
                patch.object(os, "confstr", return_value="glibc 2.39") as libc:
            self.assertEqual(pair.host_version(), "2.39")
            arch.return_value = "aarch64"
            with self.assertRaises(ValueError):
                pair.host_version()
            arch.return_value = "x86_64"
            libc.return_value = "musl"
            with self.assertRaises(ValueError):
                pair.host_version()
            libc.return_value = "glibc 2.40"
            with self.assertRaises(ValueError):
                pair.host_version()
            libc.return_value = "glibc 2.39"
            release.return_value = dict(ID="ubuntu", VERSION_ID="24.10")
            with self.assertRaises(ValueError):
                pair.host_version()

    def test_synthetic_header_and_inspector_output_must_both_match(self):
        with patch.object(pair, "run_inspector", return_value=READELF) as inspector:
            self.assertEqual(pair.inspect(self.source, "2.34")["interpreters"], [pair.LOADER])
            with self.assertRaisesRegex(ValueError, "newer glibc"):
                pair.inspect(self.source, "2.33")
            for other in (READELF.replace(pair.LOADER, "/lib/ld-musl-x86_64.so.1"),
                          READELF.replace("libgcc_s.so.1", "libLLVM.so"),
                          READELF + "  (RUNPATH) Library runpath: [./deps]\n"):
                inspector.return_value = other
                with self.subTest(other=other), self.assertRaises(ValueError):
                    pair.inspect(self.source, "2.39")
            inspector.reset_mock()
            for header in (fake_header(183), fake_header(abi=9), b"\x7fELF", b"#!/bin/sh"):
                self.source.write_bytes(header)
                with self.assertRaises(ValueError):
                    pair.inspect(self.source, "2.39")
            inspector.assert_not_called()

    def test_changed_snapshot_cannot_reach_replay_or_staging(self):
        def changed(src, dst):
            dst.write_bytes(src.read_bytes() + b"changed")

        stage = self.root / "stage"
        with patch.object(pair, "host_version", return_value="2.39"), \
                patch.object(pair.shutil, "copyfile", side_effect=changed), \
                patch.object(pair.gate, "invoke") as invoke:
            with self.assertRaisesRegex(ValueError, "incompatible_toolchain"):
                self.qualify(stage)
            invoke.assert_not_called()
        self.assertFalse(stage.exists())

    def test_abi_needs_must_be_complete_and_compatible_even_on_a_newer_runner(self):
        with patch.object(pair, "run_inspector") as inspector:
            inspector.return_value = READELF.replace("GLIBC_2.34", "GLIBC_2.39")
            self.assertEqual(pair.inspect(self.source, "2.39")["required_glibc"], "2.39")
            for text in (READELF.replace("GLIBC_2.34", "GLIBC_2.40"),
                         READELF.replace("GLIBC_2.34", "GLIBC_PRIVATE"),
                         READELF.replace("Cnt: 2", "Cnt: 3"),
                         READELF.replace("(VERNEEDNUM) 2", "(VERNEEDNUM) 1"),
                         READELF.replace("File: libgcc_s.so.1", "File: libdl.so.2"),
                         READELF.replace("Version needs section", "Version symbols section")):
                inspector.return_value = text
                with self.subTest(text=text), self.assertRaises(ValueError):
                    pair.inspect(self.source, "2.40")

    def test_unavailable_inspector_blocks_workers_and_stage(self):
        stage = self.root / "stage"
        with patch.object(pair, "host_version", return_value="2.39"), \
                patch.object(pair, "run_inspector", side_effect=[READELF, pair.InspectionError("missing")]), \
                patch.object(pair.gate, "invoke") as invoke:
            with self.assertRaises(pair.InspectionError):
                self.qualify(stage)
            invoke.assert_not_called()
        self.assertFalse(stage.exists())

    def test_manifest_change_during_probes_blocks_stage(self):
        def changed(*_args):
            self.manifest.write_bytes(pair.encode(self.pin))

        stage = self.root / "stage"
        with patch.object(pair, "host_version", return_value="2.39"), \
                patch.object(pair, "run_inspector", return_value=READELF), \
                patch.object(pair, "check_source"), patch.object(pair.gate, "replay"), \
                patch.object(pair, "check_modules", side_effect=changed), \
                patch.object(pair.gate, "invoke") as invoke:
            with self.assertRaisesRegex(ValueError, "manifest SHA-256 mismatch"):
                self.qualify(stage)
            invoke.assert_not_called()
        self.assertFalse(stage.exists())

    def test_source_receipt_must_match_request_limits_identities_and_full_type(self):
        request = dict(profile=pair.gate.PI, source=pair.BASE, declaration="identity")
        inner = dict(profile=pair.gate.PI, source=pair.binding(pair.BASE.encode(), "identity"),
                     telescope=[pair.binder(0, "a", pair.TYPE), pair.binder(1, "x", 0)],
                     conclusion=pair.term(1), judgment=pair.judgment(), elaborator=ELABORATOR,
                     diagnostic=None)
        fixture = dict(schema="verum-source-supervised/1", check_requires=False,
                       request_sha256=pair.sha(pair.encode(request)), outcome="accepted",
                       diagnostic=None, checker=CHECKER, elaborator=ELABORATOR,
                       worker=pair.worker(), report=inner)
        for change in (dict(checker="c" * 64), dict(elaborator="d" * 64),
                       dict(request_sha256="e" * 64), dict(worker=None),
                       dict(report=dict(inner, judgment=pair.judgment(importing=True)))):
            wrong = dict(fixture, **change)
            with self.subTest(fields=list(change)), self.assertRaisesRegex(ValueError, "mismatch"), \
                    patch.object(pair.gate, "invoke", return_value=(0, wrong, "synthetic")):
                pair.check_source(self.source, CHECKER, ELABORATOR)

    def test_a_zero_exit_cannot_approve_a_changed_goal_or_missing_native_report(self):
        request, expected = pair.module_fixture(CHECKER, ELABORATOR)
        key = pair.sha(pair.encode(request))
        for changed in ("term", "scope", "worker"):
            review = deepcopy(expected)
            if changed == "term":
                review["evidence"][1]["judgment"]["certificate"]["term"] = pair.TYPE
            if changed == "scope":
                review["goal"]["nodes"].pop(0)
            receipt = dict(schema="verum-module-replay/1", request_sha256=key, worker=pair.worker(),
                           review=review, native=[], outcome="accepted", failure=None)
            error = "incomplete native" if changed == "worker" else "full module closure"
            with tempfile.TemporaryDirectory(dir=self.root) as scratch, \
                    patch.object(pair.gate, "invoke", return_value=(0, receipt, "synthetic")), \
                    self.subTest(changed=changed), self.assertRaisesRegex(ValueError, error):
                pair.check_modules(self.source, CHECKER, ELABORATOR, Path(scratch))


if __name__ == "__main__":
    unittest.main()
