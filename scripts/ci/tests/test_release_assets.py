#!/usr/bin/env python3
"""Exercise versioned collection locally with small tar.gz and ZIP payloads."""

import hashlib
import io
import json
from pathlib import Path
import struct
import subprocess
import sys
import tarfile
import tempfile
import unittest
import zipfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import check_release_assets as gate

TAG = "v0.1.0-rc.1"


def executable(platform, arch):
    """Small native header fixtures. Only header identity is under test."""
    if platform == "windows":
        cpu = {"x86_64": 0x8664, "aarch64": 0xAA64}[arch]
        header = bytearray(0x80 + 24 + 240)
        header[:2] = b"MZ"
        header[0x3C] = 0x80
        struct.pack_into("<4sHHIIIHHH", header, 0x80, b"PE\0\0", cpu, 1, 0, 0, 0, 240, 0x22, 0x20B)
        return bytes(header)
    if platform == "macos":
        cpu = {"x86_64": 0x01000007, "aarch64": 0x0100000C}[arch]
        return struct.pack("<8I", 0xFEEDFACF, cpu, 0, 2, 0, 0, 0, 0)
    cpu = {"x86_64": 62, "aarch64": 183}[arch]
    return struct.pack("<16sHHIQQQIHHHHHH", b"\x7fELF\2\1\1", 3, cpu, 1, 0x1000,
                       64, 0, 0, 64, 56, 1, 0, 0, 0)


class ReleaseAssets(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.artifacts, self.out = self.root / "_artifacts", self.root / "dist"
        self.assets = []
        self.rows = json.loads(gate.MATRIX.read_text())["include"]
        for host in self.rows:
            triple = host["triple"]
            directory = self.artifacts / f"verum-{triple}"
            directory.mkdir(parents=True)
            platform = host["runner"].split("-")[0]
            suffix = "zip" if platform == "windows" else "tar.gz"
            asset = directory / f"verum-{TAG}-{triple}.{suffix}"
            self.write_package(asset, platform, executable(platform, triple.partition("-")[0]))
            self.assets.append(asset)

    @staticmethod
    def write_package(asset, platform, binary):
        if platform == "windows":
            with zipfile.ZipFile(asset, "w") as archive:
                archive.writestr("verum.exe", binary)
        else:
            with tarfile.open(asset, "w:gz") as archive:
                member = tarfile.TarInfo("verum")
                member.size, member.mode = len(binary), 0o755
                archive.addfile(member, io.BytesIO(binary))
        digest = hashlib.sha256(asset.read_bytes()).hexdigest()
        marker = " *" if platform == "windows" else "  "
        Path(f"{asset}.sha256").write_bytes(f"{digest}{marker}{asset.name}\r\n".encode())
        report = dict(status="PASS", asset=asset.name, asset_sha256=digest,
                      binary_sha256=hashlib.sha256(binary).hexdigest(), forbidden=[], dependencies=[],
                      format={"windows": "PE", "macos": "Mach-O", "ubuntu": "ELF"}[platform])
        Path(f"{asset}.host-dependencies.json").write_text(json.dumps(report))

    def reject(self, tag=TAG):
        with self.assertRaises(ValueError):
            gate.collect(tag, self.artifacts, self.out)
        self.assertFalse(self.out.exists())

    def test_complete_release_has_one_verified_checksum_per_host(self):
        self.assertGreaterEqual(len(self.assets), 6)
        subprocess.run([sys.executable, "-B", gate.__file__, TAG, self.artifacts, self.out],
                       cwd=self.root, check=True, timeout=15)
        self.assertEqual(len(list(self.out.iterdir())), 3 * len(self.assets) + 1)
        lines = []
        for source in sorted(self.assets, key=lambda item: item.name):
            data = (self.out / source.name).read_bytes()
            self.assertEqual(data, source.read_bytes())
            lines.append(f"{hashlib.sha256(data).hexdigest()}  {source.name}")
        self.assertEqual((self.out / "SHA256SUMS").read_text().splitlines(), lines)

    def test_relabelled_architecture_fails_even_with_consistent_hashes(self):
        for row, asset in zip(self.rows, self.assets):
            platform = row["runner"].split("-")[0]
            arch = row["triple"].partition("-")[0]
            other = {"x86_64": "aarch64", "aarch64": "x86_64"}[arch]
            with self.subTest(triple=row["triple"]):
                self.write_package(asset, platform, executable(platform, other))
                with self.assertRaisesRegex(ValueError, f"expected .* {arch}, found .* {other}"):
                    gate.collect(TAG, self.artifacts, self.out)
                self.assertFalse(self.out.exists())
                self.write_package(asset, platform, executable(platform, arch))

    def test_missing_truncated_and_incompatible_headers_fail(self):
        elf = executable("ubuntu", "x86_64")
        macho = executable("macos", "aarch64")
        pe = executable("windows", "aarch64")
        path = self.root / "payload"
        for broken in [b"", elf[:19], elf[:4] + b"\1" + elf[5:],  # ELF32
                       macho[:12], macho[:12] + b"\x06" + macho[13:],  # dylib
                       pe[:0x90], pe[:0x3C] + b"\xff" * 4 + pe[0x40:],  # bad e_lfanew
                       pe[:0x97] + b"\x20" + pe[0x98:],  # DLL
                       pe[:0x99] + b"\x01" + pe[0x9A:]]:  # PE32
            path.write_bytes(broken)
            with self.assertRaises(ValueError):
                gate.binary_identity(path)

    def test_each_host_is_required_even_if_experimental(self):
        for asset in self.assets:
            with self.subTest(name=asset.name):
                saved = asset.parent.rename(self.root / "missing")
                self.reject()
                saved.rename(asset.parent)

    def test_duplicate_or_empty_matrix_is_rejected(self):
        for rows in [[], self.rows + [self.rows[0]]]:
            with self.assertRaises(ValueError):
                gate.hosts({"include": rows})

    def test_unexpected_or_linked_artifact_fails_closed(self):
        extra = self.artifacts / "verum-unknown"
        extra.mkdir()
        self.reject()
        extra.rmdir()
        original = self.assets[0].parent
        moved = original.rename(self.root / "moved")
        original.symlink_to(moved, target_is_directory=True)
        self.reject()

    def test_missing_member_wrong_version_and_unexpected_asset(self):
        self.reject("v0.2.0")
        self.reject("dev")
        for member in list(self.assets[-1].parent.iterdir()):
            with self.subTest(member=member.name):
                saved = member.rename(self.root / "missing")
                self.reject()
                saved.rename(member)
        # Flattening would overwrite a different host's legitimately named file.
        self.assets[0].parent.joinpath(self.assets[-1].name).touch()
        self.reject()

    def test_archive_and_checksum_must_match_exactly(self):
        asset = self.assets[-1]
        sidecar = Path(f"{asset}.sha256")
        original = sidecar.read_bytes()
        for data in [original * 2, original.replace(asset.name.encode(), b"elsewhere"), b""]:
            sidecar.write_bytes(data)
            self.reject()
        sidecar.write_bytes(original)
        asset.write_bytes(asset.read_bytes() + b"changed")
        self.reject()

    def test_rejects_failed_stale_or_contradictory_host_report(self):
        path = Path(f"{self.assets[-1]}.host-dependencies.json")
        report = json.loads(path.read_text())
        for key, value in [("asset", self.assets[0].name), ("asset_sha256", "0" * 64),
                           ("binary_sha256", "1" * 64), ("status", "FAIL"), ("format", "unknown"),
                           ("forbidden", ["libssl"]), ("dependencies", ["libssl.so.3"])]:
            with self.subTest(key=key):
                path.write_text(json.dumps({**report, key: value}))
                self.reject()

    def test_duplicate_status_cannot_hide_a_failed_report(self):
        path = Path(f"{self.assets[0]}.host-dependencies.json")
        path.write_text('{"status":"FAIL",' + path.read_text()[1:])
        self.reject()

    def test_never_publishes_into_a_stale_directory(self):
        self.out.mkdir()
        (self.out / "stale").touch()
        with self.assertRaises(ValueError):
            gate.collect(TAG, self.artifacts, self.out)
        self.assertEqual(list(self.out.iterdir()), [self.out / "stale"])


if __name__ == "__main__":
    unittest.main()
