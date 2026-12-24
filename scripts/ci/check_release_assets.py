#!/usr/bin/env python3
"""Collect a complete versioned Verum release from unmerged build artifacts."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import struct
import sys
import tarfile
import tempfile
import zipfile

from check_host_tls_dependencies import InspectionError, digest, forbidden_host_imports, packaged_binary

MATRIX = Path(__file__).resolve().parents[2] / ".github/verum-hosts.json"
NUMBER = r"(?:0|[1-9][0-9]*)"
VERSION = re.compile(rf"v{NUMBER}\.{NUMBER}\.{NUMBER}(?:-([0-9A-Za-z-]+(?:\.[0-9A-Za-z-]+)*))?")


def release_channel(tag):
    """One canonical tag per release version. Build metadata is not a distribution channel."""
    match = VERSION.fullmatch(tag) if isinstance(tag, str) else None
    if not match:
        raise ValueError(f"expected a canonical version tag: {tag!r}")
    prerelease = match[1]
    if prerelease is None:
        return "stable"
    if any(part.startswith("0") and len(part) > 1 and part.isdecimal() for part in prerelease.split(".")):
        raise ValueError(f"leading zero in numeric prerelease identifier: {tag!r}")
    return "prerelease"


def read_json(path):
    def unique(pairs):
        obj = dict(pairs)
        if len(obj) != len(pairs):
            raise ValueError(f"{path}: duplicate JSON key")
        return obj

    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique)


def hosts(matrix):
    if not isinstance(matrix, dict) or matrix.keys() != {"include"} or not isinstance(matrix["include"], list):
        raise ValueError("expected an include-only host matrix")
    result = {}
    for row in matrix["include"]:
        triple = row.get("triple") if isinstance(row, dict) else None
        if not isinstance(triple, str) or not re.fullmatch(r"[a-z0-9_]+(?:-[a-z0-9_]+)+", triple):
            raise ValueError(f"invalid host declaration: {row}")
        if triple in result:
            raise ValueError(f"duplicate host: {triple}")
        if type(row.get("experimental")) is not bool:
            raise ValueError(f"expected a boolean experimental flag for {triple}")
        if "-windows-" in triple:
            suffix, kind = "zip", "PE"
        elif triple.endswith("-darwin"):
            suffix, kind = "tar.gz", "Mach-O"
        elif "-linux-" in triple:
            suffix, kind = "tar.gz", "ELF"
        else:
            raise ValueError(f"unknown host package format: {triple}")
        result[triple] = (suffix, kind, row["experimental"])
    if not result:
        raise ValueError("empty host matrix")
    return result


def exact_entries(directory, expected, *, directories=False):
    if directory.is_symlink():
        raise ValueError(f"linked artifact directory: {directory}")
    entries = list(directory.iterdir())
    actual = {entry.name for entry in entries}
    if actual != expected:
        raise ValueError(f"{directory}: missing {sorted(expected - actual)}, unexpected {sorted(actual - expected)}")
    for entry in entries:
        if entry.is_symlink() or not (entry.is_dir() if directories else entry.is_file()):
            raise ValueError(f"unexpected file type: {entry}")


def binary_identity(binary):
    """Read the native machine from a thin 64-bit CLI without executing it."""
    size = binary.stat().st_size
    with binary.open("rb") as stream:
        header = stream.read(64)
        if len(header) == 64 and header.startswith(b"\x7fELF\x02\x01\x01"):
            # ELF64 little endian, ET_EXEC or PIE (ET_DYN).
            kind, machine, version, entry = struct.unpack_from("<HHIQ", header, 16)
            arch = {62: "x86_64", 183: "aarch64"}.get(machine)
            if arch and kind in (2, 3) and version == 1 and entry and header[52:54] == b"\x40\x00":
                return "ELF", arch
        elif len(header) >= 32 and header.startswith(b"\xcf\xfa\xed\xfe"):
            # MH_MAGIC_64, CPU type including the ABI64 bit, MH_EXECUTE.
            cpu, _, kind = struct.unpack_from("<III", header, 4)
            arch = {0x01000007: "x86_64", 0x0100000C: "aarch64"}.get(cpu)
            if arch and kind == 2:
                return "Mach-O", arch
        elif len(header) == 64 and header.startswith(b"MZ"):
            # e_lfanew points past the DOS stub to the PE signature and COFF
            # header. Require PE32+ and an executable image, excluding DLLs.
            offset, = struct.unpack_from("<I", header, 0x3C)
            if 64 <= offset <= size - 26:
                stream.seek(offset)
                sig, machine, sections, optional, flags, magic = struct.unpack("<4sHH12xHHH", stream.read(26))
                arch = {0x8664: "x86_64", 0xAA64: "aarch64"}.get(machine)
                if (arch and sig == b"PE\0\0" and sections and 112 <= optional <= size - offset - 24
                        and magic == 0x20B and flags & 0x2 and not flags & 0x2100):
                    return "PE", arch
    raise ValueError("missing or unsupported native 64-bit executable header")


def verify_stdlib(asset, checksum, binary, binary_checksum):
    """Bind a host's qualification to the exact archive inside the delivered CLI."""
    report = read_json(asset.with_name(asset.name + ".stdlib.json"))
    required = {
        "schema": 1, "asset": asset.name, "asset_sha256": checksum, "binary_sha256": binary_checksum,
        "unavailable_operations": 0, "affected_modules": 0, "panic_stubs": 0, "runtime_gaps": 0,
        "script": "pass", "diagnostic": "E100",
    }
    fields = required.keys() | {"archive_offset", "archive_bytes", "archive_sha256"}
    if not isinstance(report, dict) or report.keys() != fields:
        raise ValueError(f"{asset.name}: unexpected or missing stdlib report fields")
    for field, expected in required.items():
        # JSON true and false must never stand in for a schema number or a count.
        if type(report[field]) is not type(expected) or report[field] != expected:
            raise ValueError(f"{asset.name}: invalid stdlib report field {field}")

    offset, length = report["archive_offset"], report["archive_bytes"]
    if (type(offset) is not int or type(length) is not int or offset < 0 or length <= 0
            or offset + length > binary.stat().st_size):
        raise ValueError(f"{asset.name}: invalid embedded stdlib range")
    archive = hashlib.sha256()
    with binary.open("rb") as stream:
        stream.seek(offset)
        remaining = length
        while remaining:
            chunk = stream.read(min(remaining, 1024 * 1024))
            if not chunk:
                raise ValueError(f"{asset.name}: truncated embedded stdlib")
            archive.update(chunk)
            remaining -= len(chunk)
    embedded = archive.hexdigest()
    if embedded != report["archive_sha256"]:
        raise ValueError(f"{asset.name}: embedded stdlib does not match qualification report")
    return embedded


def verified_package(asset, expected_format, expected_arch):
    checksum = digest(asset)
    # The Windows checksum tool may use the GNU binary marker.
    sidecar = asset.with_name(asset.name + ".sha256").read_text(encoding="utf-8")
    if sidecar not in (f"{checksum}  {asset.name}\n", f"{checksum} *{asset.name}\n"):
        raise ValueError(f"{asset.name}: invalid checksum or filename")
    report = read_json(asset.with_name(asset.name + ".host-dependencies.json"))
    if (not isinstance(report, dict) or report.get("status") != "PASS"
            or report.get("asset") != asset.name or report.get("asset_sha256") != checksum
            or report.get("format") != expected_format or report.get("forbidden") != []
            or not isinstance(report.get("dependencies"), list)
            or not all(isinstance(dep, str) for dep in report["dependencies"])
            or forbidden_host_imports(report)):
        raise ValueError(f"{asset.name}: failed or inconsistent host report")
    with packaged_binary(asset) as binary:
        if not binary.stat().st_size or report.get("binary_sha256") != digest(binary):
            raise ValueError(f"{asset.name}: binary does not match host report")
        try:
            kind, arch = binary_identity(binary)
        except ValueError as error:
            raise ValueError(f"{asset.name}: {error}") from error
        if (kind, arch) != (expected_format, expected_arch):
            raise ValueError(f"{asset.name}: expected {expected_format} {expected_arch}, found {kind} {arch}")
        embedded = verify_stdlib(asset, checksum, binary, report["binary_sha256"])
    return {"filename": asset.name, "bytes": asset.stat().st_size,
            "sha256": checksum, "stdlib_sha256": embedded}


def checksum_line(package):
    return f"{package['sha256']}  {package['filename']}\n"


def verify(asset, expected_format, expected_arch):
    return checksum_line(verified_package(asset, expected_format, expected_arch))


def collect(tag, artifacts, output):
    channel = release_channel(tag)
    targets = hosts(read_json(MATRIX))
    exact_entries(artifacts, {f"verum-{triple}" for triple in targets}, directories=True)
    if output.exists() or output.is_symlink():
        raise ValueError(f"refusing to mix release assets with an existing {output}")
    with tempfile.TemporaryDirectory(dir=output.parent) as tmp:
        stage = Path(tmp) / "complete"
        stage.mkdir()
        downloads = []
        for triple, (suffix, expected_format, experimental) in sorted(targets.items()):
            src = artifacts / f"verum-{triple}"
            name = f"verum-{tag}-{triple}.{suffix}"
            names = {name, name + ".sha256", name + ".host-dependencies.json", name + ".stdlib.json"}
            exact_entries(src, names)
            for item in names:
                shutil.copyfile(src / item, stage / item)
            package = verified_package(stage / name, expected_format, triple.partition("-")[0])
            downloads.append({"triple": triple, "experimental": experimental, **package})
        index = {"schema": 1, "tag": tag, "channel": channel, "downloads": downloads}
        (stage / "downloads.json").write_bytes((json.dumps(index, indent=2, sort_keys=True) + "\n").encode("utf-8"))
        (stage / "SHA256SUMS").write_text("".join(map(checksum_line, downloads)), encoding="utf-8")
        stage.rename(output)
    return len(targets)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tag")
    parser.add_argument("artifacts", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    try:
        count = collect(args.tag, args.artifacts, args.output)
    except (InspectionError, OSError, ValueError, tarfile.TarError, zipfile.BadZipFile) as error:
        sys.exit(f"cannot publish {args.tag}: {error}")
    print(f"Verified {count} host archives, architectures, embedded stdlib reports and SHA-256 checksums for {args.tag}")


if __name__ == "__main__":
    main()
