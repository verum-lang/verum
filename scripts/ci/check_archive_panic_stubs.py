#!/usr/bin/env python3
"""Check the exact panic-stub roster in a built standard-library archive.

The lenient compiler interns a diagnostic for each generated panic stub.
Use the archive decoder in VERUM_BIN to inspect every member's string pool,
including diagnostics which are absent from descriptor names. No bake log
is needed. A missing decoder, partial scan or unreadable archive fails closed.

    VERUM_BIN=/path/to/verum make check-archive-panic-stubs ARCHIVE=/path/to/runtime.vbca
"""
from __future__ import annotations

import argparse
import re
import sys

from archive_inspection import MARKER, MIB, MIN_MB, inspect_archive, parse_archive_arguments, validate_report
from check_archive_size import check_size

STUB = re.compile(r"\[lenient\] (.+?) " + re.escape(MARKER) + r"\s*(.+)", re.DOTALL)

# No panic stub is permitted in a shipped archive.
KNOWN: dict[str, str] = {}


def stubs(rows: list[tuple[str, int, str]]) -> dict[str, str]:
    found: dict[str, str] = {}
    for owner, sid, text in rows:
        if "[lenient]" not in text:
            continue  # ordinary prose mentioning the marker
        match = STUB.search(text)
        if not match or not match[1].strip() or not match[2].strip():
            raise ValueError(f"malformed panic-stub diagnostic in {owner} at {sid}")
        name, why = match.groups()
        found.setdefault(name, f"{owner}: {why.strip()}")
    return found


def self_test() -> int:
    def parse_report(data: object) -> dict[str, str]:
        return stubs(validate_report(data))

    line = "[lenient] math.Functor.apply compiled to panic-stub: undefined function: compose\nnext line"
    row = {"module": "math", "id": 8, "text": line}
    prose = {"module": "other", "id": 8, "text": f"a note about {MARKER}"}
    report = {"is_stdlib": True, "module_count": 2, "modules_scanned": 2,
              "string_count": 9, "match_count": 2, "matches": [row, prose]}
    if parse_report(report) != {"math.Functor.apply": "math: undefined function: compose\nnext line"}:
        print("self-test: qualified diagnostic or reason lost", file=sys.stderr)
        return 1
    if parse_report({**report, "match_count": 0, "matches": []}):
        print("self-test: clean scan produced a stub", file=sys.stderr)
        return 1
    invalid = [
        None, {}, {**report, "is_stdlib": False}, {**report, "module_count": 0},
        {**report, "modules_scanned": 1}, {**report, "matches": []},
        {**report, "string_count": 1}, {**report, "matches": [row, row]},
        {**report, "string_count": 3},
        *({**report, "matches": [prose, {**row, "id": sid}]} for sid in (0, 1, 2, 3, 0xFFFFFFFF)),
        {**report, "matches": [prose, {**row, "text": f"[lenient] malformed {MARKER}"}]},
        *({k: v for k, v in report.items() if k != field} for field in report),
        *({**report, "matches": [prose, {k: v for k, v in row.items() if k != field}]} for field in row),
    ]
    for broken in invalid:
        try:
            parse_report(broken)
        except ValueError:
            continue
        print(f"self-test: bad report accepted: {broken!r}", file=sys.stderr)
        return 1
    print(f"self-test: qualified diagnostics and clean scans checked, {len(invalid)} bad reports rejected")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--check-size", action="store_true", help="also enforce the archive size limits")
    args = parse_archive_arguments(parser)
    if args.self_test:
        return self_test()
    path = args.archive

    try:
        size, rows = inspect_archive(path, args.verum)
        size_status = check_size(size) if args.check_size else 0
        if size < MIN_MB * MIB:
            raise ValueError(f"{size} bytes is below the {MIN_MB} MiB stdlib floor")
        found = stubs(rows)
    except (OSError, ValueError) as error:
        print(f"check-archive-panic-stubs: {path}: {error}", file=sys.stderr)
        return 2
    print(f"check-archive-panic-stubs: {len(found)} panic-stub(s) in "
          f"{path.name} ({size / MIB:.1f} MiB), roster holds {len(KNOWN)}")
    print("This scan covers lenient compiler stubs only. Check the producer's unavailable "
          "operations separately with make check-bake-diagnostics BAKE_LOG=<precompiler-log>.")
    for n in sorted(found):
        mark = "    " if n in KNOWN else "NEW "
        print(f"    {mark} {n}: {found[n]}")

    new = sorted(set(found) - set(KNOWN))
    gone = sorted(set(KNOWN) - set(found))
    rc = size_status
    if new:
        rc = 1
        print(f"\n{len(new)} function(s) now ship as a panic-stub and are not on "
              f"the roster: {', '.join(new)}\nA stub is in the archive and "
              f"callable; calling it panics. Correct the reported compilation "
              f"failure and rebuild the archive.",
              file=sys.stderr)
    if gone:
        rc = 1
        print(f"\n{len(gone)} roster entry(ies) no longer stubbed: "
              f"{', '.join(gone)}\nRemove them from KNOWN so the ratchet holds "
              f"the ground gained — by NAME, not by a smaller number.",
              file=sys.stderr)
    return rc


if __name__ == "__main__":
    sys.exit(main())
