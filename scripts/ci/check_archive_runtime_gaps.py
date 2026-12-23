#!/usr/bin/env python3
"""Report explicit runtime-unavailable literals independently of compiler stubs.

The producer's receipt describes lowering. A source function can lower
successfully while its body explicitly reports an unavailable operation.
Count distinct operation names in the archive. Members can share strings,
and several source sites can use one operation. Optional source locations
are navigation hints only, never evidence of reachability or scan coverage.
Report other implementation notices separately. A fragment of a formatted
error or a system error description alone does not establish a missing op.
"""

from __future__ import annotations

import argparse
from collections import defaultdict
from pathlib import Path
import re
import sys

from archive_inspection import MIB, MIN_MB, inspect_archive, parse_archive_arguments

# One full decode includes both named runtime operations and source
# functions. Reject surrounding prose and do not infer gaps from comments.
MARKER = "implemented"
MESSAGE = re.compile(
    r"((?:[a-zA-Z_]\w*\.)*[A-Z][A-Z0-9_]*|[\w.-]+(?: [\w.-]+)*\(\)) is not (?:yet )?implemented"
    r"(?: in this runtime)?(?: [—-] [^\"\r\n]+)?"
)
NOTICE = re.compile(r"\bnot (?:yet )?implemented\b")
SITE = re.compile(r'^\s*panic\s*\(\s*"([^"]+)"\s*\)\s*;?\s*$')


def source_sites(root: Path, messages: dict[str, str]) -> dict[str, list[str]]:
    if not root.is_dir():
        raise ValueError(f"source directory not found: {root}")
    sites = defaultdict(list)
    for path in sorted(root.rglob("*.vr")):
        with path.open(encoding="utf-8") as source:
            for number, line in enumerate(source, 1):
                match = SITE.fullmatch(line)
                if match and match[1] in messages:
                    sites[messages[match[1]]].append(f"{path.relative_to(root)}:{number}")
    return sites


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="fail on any runtime marker")
    parser.add_argument("--source", type=Path, help="also locate matching panic literals in core/")
    args = parse_archive_arguments(parser)
    try:
        size, rows = inspect_archive(args.archive, args.verum, marker=MARKER)
        if size < MIN_MB * MIB:
            raise ValueError("archive below the stdlib size floor")
        members = defaultdict(set)
        messages = {}
        notices = []
        for owner, sid, text in rows:
            match = MESSAGE.fullmatch(text)
            if match:
                members[match[1]].add(owner)
                messages[text] = match[1]
            elif NOTICE.search(text):
                notices.append((owner, sid, text))
        sites = source_sites(args.source, messages) if args.source and members else {}
    except (OSError, ValueError) as error:
        print(f"cannot verify runtime markers ({error})", file=sys.stderr)
        return 2

    count = len(members)
    owners = {owner for group in members.values() for owner in group}
    prefix = "::warning::" if count else ""
    print(f"{prefix}Explicit runtime-unavailable markers: distinct operations={count}, "
          f"archive members={len(owners)}")
    if args.source:
        files = {s.rsplit(':', 1)[0] for lines in sites.values() for s in lines}
        print(f"Matching source lines: {sum(map(len, sites.values()))} in {len(files)} files")
    for op in sorted(members):
        print(f"  {op} [{', '.join(sorted(members[op]))}]")
        if args.source:
            print("    " + ", ".join(sites.get(op, ["no matching source line"])))
    if notices:
        print(f"Other implementation notices for manual review ({len(notices)} strings)")
        for owner, sid, text in sorted(notices):
            print(f"  {owner!r} string {sid}  {text[:240]!r}")
    return int(args.check and count > 0)


if __name__ == "__main__":
    sys.exit(main())
