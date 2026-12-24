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
from unittest.mock import patch
import zipfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import check_release_assets as gate

TAG = "v0.1.0-rc.1"
STDLIB = b"tiny embedded stdlib\x00\xff"


def executable(platform, arch):
    """Small native headers. write_package adds the embedded payload."""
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
        self.rows = json.loads(gate.MATRIX.read_text())["include"]
        self.assets = self.make_assets(self.artifacts, TAG)

    def make_assets(self, artifacts, tag):
        assets = []
        for host in self.rows:
            triple = host["triple"]
            directory = artifacts / f"verum-{triple}"
            directory.mkdir(parents=True)
            platform = host["runner"].split("-")[0]
            suffix = "zip" if platform == "windows" else "tar.gz"
            asset = directory / f"verum-{tag}-{triple}.{suffix}"
            self.write_package(asset, platform, executable(platform, triple.partition("-")[0]))
            assets.append(asset)
        return assets

    @staticmethod
    def write_package(asset, platform, header, stdlib=STDLIB):
        binary = header + stdlib + b"trailing bytes outside the archive"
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
        evidence = dict(schema=1, asset=asset.name, asset_sha256=digest,
                        binary_sha256=report["binary_sha256"], archive_offset=len(header),
                        archive_bytes=len(stdlib), archive_sha256=hashlib.sha256(stdlib).hexdigest(),
                        unavailable_operations=0, affected_modules=0, panic_stubs=0, runtime_gaps=0,
                        script="pass", diagnostic="E100")
        Path(f"{asset}.stdlib.json").write_text(json.dumps(evidence))

    def reject(self, tag=TAG):
        with self.assertRaises(ValueError):
            gate.collect(tag, self.artifacts, self.out)
        self.assertFalse(self.out.exists())

    def test_complete_release_has_one_verified_checksum_per_host(self):
        self.assertGreaterEqual(len(self.assets), 6)
        subprocess.run([sys.executable, "-B", gate.__file__, TAG, self.artifacts, self.out],
                       cwd=self.root, check=True, timeout=15)
        self.assertEqual(len(list(self.out.iterdir())), 4 * len(self.assets) + 2)
        lines = []
        for source in sorted(self.assets, key=lambda item: item.name):
            data = (self.out / source.name).read_bytes()
            self.assertEqual(data, source.read_bytes())
            evidence = Path(f"{source}.stdlib.json")
            self.assertEqual((self.out / evidence.name).read_bytes(), evidence.read_bytes())
            lines.append(f"{hashlib.sha256(data).hexdigest()}  {source.name}")
        self.assertEqual((self.out / "SHA256SUMS").read_text().splitlines(), lines)

    def test_verify_keeps_single_checksum_line_contract(self):
        for host, asset in zip(self.rows, self.assets):
            platform = host["runner"].split("-")[0]
            kind = {"windows": "PE", "macos": "Mach-O", "ubuntu": "ELF"}[platform]
            line = gate.verify(asset, kind, host["triple"].partition("-")[0])
            self.assertEqual(line, f"{hashlib.sha256(asset.read_bytes()).hexdigest()}  {asset.name}\n")

    def test_download_index_uses_verified_host_payloads_and_channel(self):
        for tag, channel in [(TAG, "prerelease"), ("v12.0.3", "stable")]:
            with self.subTest(tag=tag):
                artifacts, out = self.root / tag, self.root / (tag + "-dist")
                assets = self.make_assets(artifacts, tag)
                expected = []
                for row, asset in zip(self.rows, assets):
                    triple = row["triple"]
                    # Distinct archive identities keep a swapped host's digest observable.
                    payload = STDLIB + triple.encode("ascii")
                    platform = row["runner"].split("-")[0]
                    self.write_package(asset, platform, executable(platform, triple.partition("-")[0]), payload)
                    expected.append({
                        "triple": triple, "experimental": row["experimental"], "filename": asset.name,
                        "bytes": len(asset.read_bytes()), "sha256": hashlib.sha256(asset.read_bytes()).hexdigest(),
                        "stdlib_sha256": hashlib.sha256(payload).hexdigest(),
                    })
                gate.collect(tag, artifacts, out)
                index = json.loads((out / "downloads.json").read_bytes())
                self.assertEqual(index, {"schema": 1, "tag": tag, "channel": channel,
                                         "downloads": sorted(expected, key=lambda row: row["triple"])})

    def test_index_is_byte_identical_with_reversed_host_order(self):
        gate.collect(TAG, self.artifacts, self.out)
        reversed_matrix = self.root / "reversed.json"
        reversed_matrix.write_text(json.dumps({"include": self.rows[::-1]}))
        second = self.root / "reordered"
        with patch.object(gate, "MATRIX", reversed_matrix):
            gate.collect(TAG, self.artifacts, second)
        self.assertEqual((self.out / "downloads.json").read_bytes(), (second / "downloads.json").read_bytes())

    def test_noncanonical_tags_are_rejected_before_consulting_the_artifacts(self):
        for tag in ("dev", "vdev", "1.2.3", "V1.2.3", "v1", "v1.2", "v1.2.3.4", "v01.2.3",
                    "v1.02.3", "v1.2.03", "v1.2.3-", "v1.2.3-rc.", "v1.2.3-.rc", "v1.2.3-a..b",
                    "v1.2.3-rc.01", "v1.2.3-00", "v1.2.3+build", "v1.2.3-a+build", "v1.2.3-rc_1",
                    "v1.2.3/", "v1.2.3\n", "v1.2.３", None):
            with self.subTest(tag=tag), self.assertRaises(ValueError):
                gate.collect(tag, self.root / "unreadable", self.out)
        for tag in ("v0.0.0-beta", "v0.1.0-rc.0", "v1.2.3-0test.2", "v10.20.30-a-B.0"):
            self.assertEqual(gate.release_channel(tag), "prerelease")

    def test_experimental_flag_must_be_an_explicit_boolean(self):
        row = self.rows[0].copy()
        del row["experimental"]
        for host in [row, *({**row, "experimental": value} for value in (None, "false", 0, 1))]:
            with self.subTest(host=host), self.assertRaises(ValueError):
                gate.hosts({"include": [host]})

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

    def test_every_host_requires_its_own_stdlib_evidence(self):
        for index, asset in enumerate(self.assets):
            with self.subTest(asset=asset.name):
                path = Path(f"{asset}.stdlib.json")
                original = path.read_bytes()
                path.unlink()
                self.reject()
                path.write_bytes(Path(f"{self.assets[index - 1]}.stdlib.json").read_bytes())
                self.reject()
                path.write_bytes(original)

    def test_stdlib_evidence_requires_exact_fields_types_and_results(self):
        path = Path(f"{self.assets[0]}.stdlib.json")
        report = json.loads(path.read_text())
        for key in report:
            with self.subTest(missing=key):
                path.write_text(json.dumps({k: v for k, v in report.items() if k != key}))
                self.reject()
        invalid = {
            "schema": [0, 2, True, 1.0], "extra": [None], "asset": ["elsewhere"],
            "asset_sha256": ["0" * 64], "binary_sha256": ["1" * 64],
            "archive_sha256": [None, "x", "0" * 64, report["archive_sha256"].upper()],
            "archive_offset": [True, -1, 10**80, report["archive_offset"] + 1],
            "archive_bytes": [False, 0, -1, len(STDLIB) - 1, 10**80],
            "script": ["fail", True], "diagnostic": ["E101", None],
        }
        for count in ("unavailable_operations", "affected_modules", "panic_stubs", "runtime_gaps"):
            invalid[count] = [1, False, 0.0, "0"]
        for key, values in invalid.items():
            for value in values:
                with self.subTest(key=key, value=value):
                    path.write_text(json.dumps({**report, key: value}))
                    self.reject()
        path.write_text('{"panic_stubs":1,' + json.dumps(report)[1:])
        self.reject()

    def test_repacked_binary_cannot_keep_the_previous_archive_digest(self):
        for host, asset in zip(self.rows, self.assets):
            with self.subTest(triple=host["triple"]):
                path = Path(f"{asset}.stdlib.json")
                original = json.loads(path.read_text())
                platform = host["runner"].split("-")[0]
                header = executable(platform, host["triple"].partition("-")[0])
                self.write_package(asset, platform, header, STDLIB[:-1] + b"?")
                current = path.read_bytes()
                # All outer digests and the offset/length are valid.
                report = json.loads(current)
                report["archive_sha256"] = original["archive_sha256"]
                path.write_text(json.dumps(report))
                with self.assertRaisesRegex(ValueError, "embedded stdlib"):
                    gate.collect(TAG, self.artifacts, self.out)
                self.assertFalse(self.out.exists())
                path.write_bytes(current)

    def test_archive_digest_covers_the_last_partial_block(self):
        asset = self.assets[0]
        host = self.rows[0]
        platform = host["runner"].split("-")[0]
        header = executable(platform, host["triple"].partition("-")[0])
        prefix = bytes(1024 * 1024)
        self.write_package(asset, platform, header, prefix + STDLIB)
        path = Path(f"{asset}.stdlib.json")
        original = path.read_bytes()
        report = json.loads(original)
        report["archive_sha256"] = hashlib.sha256(prefix).hexdigest()
        path.write_text(json.dumps(report))
        self.reject()
        path.write_bytes(original)
        self.assertEqual(gate.collect(TAG, self.artifacts, self.out), len(self.assets))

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
                           ("forbidden", ["libssl"]), ("dependencies", ["libssl.so.3"]),
                           ("dependencies", ["libz3.so.5.5"]), ("dependencies", ["libcvc5.so.1"])]:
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
