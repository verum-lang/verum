#!/usr/bin/env python3
"""Report the scope of a single successful Cargo release build.

Check the compiler's publication mode and receipt-bound summary, including a cache
hit, where the precompiler's full per-operation report may be absent.
"""

import argparse
from pathlib import Path
import re
import sys


COMPILER = re.compile(r"^warning: verum_compiler@[\w.+-]+: ")
PREFIX = re.compile(r"Stdlib availability\b")
COUNTS = re.compile(
    r" archive=([0-9a-f]{64}) unavailable_operations=(0|[1-9][0-9]{0,19})"
    r" affected_modules=(0|[1-9][0-9]{0,19})"
)
FINISH = re.compile(r"^\s*Finished `release` profile \[.*\] target\(s\) in .+$")


def summarize(lines, *, expected_archive=None):
    reports = []
    finishes = []
    for line_number, line in enumerate(lines):
        line = line.rstrip("\r\n")
        if compiler := COMPILER.match(line):
            notice = line[compiler.end():]
            # An explicit development override can package a verified previous
            # bake after refresh fails. Its receipt describes different inputs.
            if "Using STALE stdlib" in notice:
                return 2, "Unknown. The compiler used a previous stdlib after refresh failed."
            if notice.startswith(("Source-only stdlib bootstrap:", "core/ directory not found — embedded stdlib disabled")):
                return 2, "Unknown. The compiler reported no embedded archive for this build."
            if match := PREFIX.match(notice):
                reports.append((line_number, COUNTS.fullmatch(notice, match.end())))
        if FINISH.fullmatch(line):
            finishes.append(line_number)
    unknown = "Unknown. Expected a single complete, consistent stdlib report before the release build finished."
    if len(reports) != 1 or len(finishes) != 1:
        return 2, unknown
    index, report = reports[0]
    if index >= finishes[0] or report is None:
        return 2, unknown
    archive, operations, modules = report.groups()
    if expected_archive is not None and archive != expected_archive:
        return 2, "Unknown. The archive in the build log differs from the bake receipt."
    operations, modules = int(operations), int(modules)
    if modules > operations or operations >= 2**64 or bool(operations) != bool(modules):
        return 2, unknown
    if modules:
        result = f"Incomplete. The producer recorded {operations} unavailable operations in {modules} modules."
    else:
        result = "The producer recorded zero unavailable operations."
    return int(bool(modules)), f"{result}\n\nArchive {archive}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("log", type=Path)
    parser.add_argument("--check", action="store_true",
                        help="Exit 1 for unavailable operations or 2 for an unknown result.")
    parser.add_argument("--summary", type=Path, help="Append Markdown to a CI step summary.")
    args = parser.parse_args()
    try:
        with args.log.open(encoding="utf-8", errors="replace") as log:
            status, report = summarize(log)
    except OSError as error:
        print(f"Cannot read build log ({error})", file=sys.stderr)
        status, report = 2, "Unknown. The release build log is unavailable."
    heading = "Standard library availability"
    scope = ("The count covers operations reported by the precompiler. "
             "Run `make report-archive-runtime-gaps` on this archive to find explicit "
             "runtime-unavailable messages. Backend refusals and incorrect results "
             "require separate client tests.")
    print(f"{heading}\n{report}\n{scope}")
    if args.summary:
        with args.summary.open("a", encoding="utf-8") as summary:
            print(f"### {heading}\n\n{report}\n\n{scope}\n", file=summary)
        if status:
            print("::warning::" + report.splitlines()[0])
    return status if args.check else 0


if __name__ == "__main__":
    sys.exit(main())
