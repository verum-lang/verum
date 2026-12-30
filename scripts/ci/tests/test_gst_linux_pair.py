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
  Name: GLIBC_2.9
  Name: GLIBC_2.34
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

    def test_both_identities_are_required_before_inspection_or_execution(self):
        pair.check_inputs(self.root, self.pin, ELABORATOR)
        with patch.object(pair, "host_version", return_value="2.39"), \
                patch.object(pair, "inspect") as inspect, patch.object(pair.gate, "invoke") as invoke:
            for path in (self.source, self.native):
                original = path.read_bytes()
                path.write_bytes(original + b"changed")
                with self.subTest(path=path), self.assertRaisesRegex(ValueError, "incompatible_toolchain"):
                    pair.qualify(self.root, self.pin, ELABORATOR)
                path.write_bytes(original)
            for change in (dict(native_sha256=self.pin["source_sha256"]), dict(checker=""),
                           dict(profile="verum-native/2"), dict(extra=True)):
                with self.subTest(change=change), self.assertRaises(ValueError):
                    pair.qualify(self.root, dict(self.pin, **change), ELABORATOR)
            with self.assertRaises(ValueError):
                pair.qualify(self.root, self.pin, ELABORATOR, self.root)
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
                patch.object(os, "confstr", return_value="glibc 2.39") as libc:
            self.assertEqual(pair.host_version(), "2.39")
            arch.return_value = "aarch64"
            with self.assertRaises(ValueError):
                pair.host_version()
            arch.return_value = "x86_64"
            libc.return_value = "musl"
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
                pair.qualify(self.root, self.pin, ELABORATOR, stage)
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
