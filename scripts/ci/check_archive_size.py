#!/usr/bin/env python3
"""Ratchet: the size of the embedded stdlib archive.

The archive ships inside every `verum` binary, so its size is a product
property, not a build detail — and nothing measured it. A single commit took
it from 20.9 MB to 474.5 MB and every gate stayed green; it surfaced because a
line in a bake log happened to be read for another reason.

The cause is worth stating, because the shape recurs: two module-level tables
(`field_id_to_name`, `type_field_layouts`) are built from the codegen context,
which during a stdlib bake has accumulated EVERY type in the program. Written
per module, they were duplicated across all 574 archive members. Anything else
that is global-in-a-per-module-slot will blow up the same way.

Use --verum, VERUM_BIN or a private CARGO_TARGET_DIR to select the decoder.
The default archive is precompiled-stdlib/runtime.vbca under CARGO_TARGET_DIR
or the target directory of the selected release/debug CLI.

Usage:
    check_archive_size.py <path-to-runtime.vbca>           # report
    check_archive_size.py <path-to-runtime.vbca> --check   # ratchet
"""

from __future__ import annotations

import argparse
import sys

from archive_inspection import MIB, MIN_MB, inspect_archive, parse_archive_arguments

# Measured 2026-08-14 after the per-module duplication was removed:
# 21398.2 KB. The ceiling leaves room for genuine stdlib growth while still
# catching a duplication bug, which shows up as a MULTIPLE, not a percentage.
MAX_MB = 30.0


def check_size(size: int, check: bool = True) -> int:
    measured = f"{size / MIB:.1f} MiB ({size} bytes)"
    print(f"embedded stdlib archive: {measured} (ceiling {MAX_MB}, floor {MIN_MB})")
    if not check:
        return 0

    if size > MAX_MB * MIB:
        print(
            f"RATCHET: the archive is {measured}, over the {MAX_MB} MiB ceiling. "
            "Check the serializer for program-wide data repeated in each module.",
            file=sys.stderr,
        )
        return 1
    if size < MIN_MB * MIB:
        print(
            f"RATCHET: the archive is {measured}, under the {MIN_MB} MiB floor. "
            "Check for missing modules or a placeholder.",
            file=sys.stderr,
        )
        return 1
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="enforce the size limits")
    args = parse_archive_arguments(parser)
    try:
        size, _ = inspect_archive(args.archive, args.verum)
    except (OSError, ValueError) as error:
        print(f"check-archive-size: {args.archive}: {error}", file=sys.stderr)
        return 2
    return check_size(size, args.check)


if __name__ == "__main__":
    raise SystemExit(main())
