"""Shared selection and full-member verification for the built stdlib gates."""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import subprocess

REPO = Path(__file__).resolve().parents[2]
MIB = 1024 * 1024
MIN_MB = 5.0
MARKER = "compiled to panic-stub:"


def parse_archive_arguments(parser: argparse.ArgumentParser) -> argparse.Namespace:
    parser.add_argument(
        "archive", nargs="?", type=Path,
        help="default: precompiled-stdlib/runtime.vbca in CARGO_TARGET_DIR "
             "or in the target directory of the selected release/debug CLI",
    )
    parser.add_argument("--verum", default=os.environ.get("VERUM_BIN"),
                        help="verum executable (overrides VERUM_BIN)")
    args = parser.parse_args()
    if args.archive is not None or getattr(args, "self_test", False):
        return args
    if target := os.environ.get("CARGO_TARGET_DIR"):
        base = Path(target)
    elif args.verum:
        # Preserve the selected build's location even if the binary is a link.
        binary = Path(args.verum).absolute()
        if binary.name not in ("verum", "verum.exe") or binary.parent.name not in ("release", "debug"):
            parser.error("pass an explicit archive path or CARGO_TARGET_DIR for a "
                         "decoder outside a Cargo release/debug profile")
        base = binary.parent.parent
    else:
        parser.error("pass --verum, set VERUM_BIN or use a private CARGO_TARGET_DIR")
    args.archive = base / "precompiled-stdlib" / "runtime.vbca"
    return args


def decoder(override: str | None) -> str:
    if override:
        binary = Path(override)
        if not binary.is_file():
            raise ValueError(f"verum decoder not found: {binary}")
        return str(binary.absolute())
    # Never substitute an installed CLI or implicitly execute a shared build.
    target = os.environ.get("CARGO_TARGET_DIR")
    if target and Path(target).resolve() != (REPO / "target").resolve():
        for profile in ("release", "debug"):
            binary = Path(target) / profile / ("verum.exe" if os.name == "nt" else "verum")
            if binary.is_file():
                return str(binary.absolute())
    raise ValueError("pass --verum or set VERUM_BIN to the matching binary, "
                     "or build verum in a private CARGO_TARGET_DIR")


def validate_report(report: object, *, marker: str = MARKER) -> list[tuple[str, int, str]]:
    """Reject partial scans even when the decoder exited successfully."""
    if not marker:
        raise ValueError("empty string search")
    if not isinstance(report, dict) or report.get("is_stdlib") is not True:
        raise ValueError("decoder did not report a stdlib archive")
    modules = report.get("module_count")
    scanned = report.get("modules_scanned")
    strings = report.get("string_count")
    matches = report.get("matches")
    if type(modules) is not int or modules <= 0 or type(strings) is not int or strings < modules:
        raise ValueError("missing or empty module/string counts")
    if type(scanned) is not int or scanned != modules:
        raise ValueError(f"incomplete scan: decoded {scanned} of {modules} modules")
    count = report.get("match_count")
    # Every member reserves StringId(0) for the empty string. A nonempty
    # needle cannot match that entry, which occupies four bytes on the wire.
    if (not isinstance(matches, list) or type(count) is not int
            or count != len(matches) or count > strings - modules):
        raise ValueError("missing or inconsistent string matches")

    rows = []
    seen: set[tuple[str, int]] = set()
    for row in matches:
        if not isinstance(row, dict):
            raise ValueError("invalid string match")
        owner, sid, text = row.get("module"), row.get("id"), row.get("text")
        if (not isinstance(owner, str) or not owner or type(sid) is not int
                or sid < 4 or not isinstance(text, str) or marker not in text
                or sid + 4 + len(text.encode("utf-8")) > 0xFFFFFFFF):
            raise ValueError("incomplete or unrelated string match")
        if (owner, sid) in seen:
            raise ValueError(f"duplicate string match in {owner} at {sid}")
        seen.add((owner, sid))
        rows.append((owner, sid, text))
    if len({owner for owner, _ in seen}) > modules:
        raise ValueError("string matches reference too many modules")
    return rows


def inspect_archive(
    path: Path, verum: str | None, *, marker: str = MARKER, expected_archive: str | None = None,
) -> tuple[int, list[tuple[str, int, str]]]:
    """Validate one complete search, including the requested marker."""
    if not marker:
        raise ValueError("empty string search")
    path = path.resolve()
    if not path.is_file():
        raise ValueError("archive not found")
    before = path.stat()
    result = subprocess.run(
        [decoder(verum), "vbc-version", str(path), "--find-strings", marker],
        capture_output=True,
    )
    if result.returncode:
        reason = result.stderr.decode("utf-8", errors="replace").strip()
        raise ValueError(f"archive decoder exited with {result.returncode}: {reason}")
    report = json.loads(result.stdout)
    rows = validate_report(report, marker=marker)
    if expected_archive is not None and report.get("archive_blake3") != expected_archive:
        raise ValueError("decoded archive differs from the producer receipt")
    after = path.stat()
    if (not os.path.samestat(before, after) or before.st_size != after.st_size
            or before.st_mtime_ns != after.st_mtime_ns):
        raise ValueError("archive changed during inspection")
    print(f"decoded {report['modules_scanned']}/{report['module_count']} modules, "
          f"searched {report['string_count']} strings in {path}")
    return before.st_size, rows
