#!/usr/bin/env python3
"""Verify diagnostics from one completed standard library build.

FIELD-GUESS-HARD-1 reports inferred field positions. The lenient compiler
logs SKIP when it replaces a function with a runtime panic. Capture stdout
and stderr together with warnings enabled. Check the producer's unavailable
operations separately. These sites remain in otherwise valid function bodies,
so neither an empty SKIP roster nor a successful archive proves availability.

    check_bake_diagnostics.py <bake-log>            # report
    check_bake_diagnostics.py <bake-log> --check    # reject changes
"""

from __future__ import annotations

import json
import pathlib
import re
import sys

# These limits describe the last verified warning-enabled log. The separate
# archive check verifies the string pools of the exact artifact being tested.
BASELINE_FIELD_GUESS = 0
BASELINE_PANIC_STUBS = 0
OBSERVED: dict[str, str] = {}

# TWO SPELLINGS, and reading only one made the pattern miss half a
# `--verbose` log (measured 2026-09-09):
#
#   WARN   [lenient] SKIP top-level fn verify_cog (bug-class): …
#   DEBUG  [lenient] SKIP top-level fn verify_cog: …
#
# Inherited bodies use "default-body Type.method". Strip the kind
# prefix and optional error class before comparing names.
SKIP_NAME = re.compile(r"\[lenient\] SKIP (?:top-level fn |default-body )?([^\s:(]+)[ \t]*(?:\([^)\n]+\))?:")


BOOTSTRAP = re.compile(
    r"^verum_stdlib_precompiler: [1-9]\d* modules, [1-9]\d* functions in [^,\n]+, [1-9]\d* bytes[ \t]*$",
    re.MULTILINE,
)
CLI_BANNER = "Precompiling stdlib to VBC archive"
CLI_TOTALS = re.compile(
    r"^[ \t]*Modules compiled\s+[1-9]\d*\s+Functions compiled\s+[1-9]\d*\s+Archive size\s+[1-9]\d* bytes[ \t]*$",
    re.MULTILINE,
)
SUMMARY = "Modules with unavailable operations"
REPORT = "[stdlib-unavailable]"


def completed_bake(text: str) -> bool:
    """One completed producer, including coloured CLI output."""
    plain = re.sub(r"\x1b\[[\d;]*m", "", text)
    if re.search(r"\b(?:precompile_stdlib|stdlib precompile) failed\b", plain, re.IGNORECASE):
        return False
    # A CLI bake of an ordinary package also prints these three totals.
    bootstrap = list(BOOTSTRAP.finditer(plain))
    cli = list(CLI_TOTALS.finditer(plain))
    if bootstrap:
        return len(bootstrap) == 1 and not cli and CLI_BANNER not in plain
    return len(cli) == 1 and plain.count(CLI_BANNER) == 1 and plain.index(CLI_BANNER) < cli[0].start()


def unique_fields(pairs: list[tuple]) -> dict:
    fields = dict(pairs)
    if len(fields) != len(pairs):
        raise ValueError("duplicate JSON field")
    return fields


def availability(text: str) -> tuple[int, dict[str, int] | None]:
    """Validate the producer's source counts without re-reading the archive."""
    # Strip terminal colour from human output only. Do not repair malformed JSON.
    rows = [line for line in text.split("\n") if REPORT in line]
    plain = re.sub(r"\x1b\[[\d;]*m", "", text)
    summaries = [line.strip() for line in plain.split("\n") if SUMMARY in line]
    bootstrap = BOOTSTRAP.search(plain)
    if len(rows) > 1 or len(summaries) > 1:
        raise ValueError("multiple availability reports")
    stated = None
    if bootstrap:
        if summaries or not rows or plain.index(REPORT) > bootstrap.start():
            raise ValueError("expected one bootstrap report before the completion line")
    else:
        totals = CLI_TOTALS.search(plain)
        if not summaries or not totals or plain.index(SUMMARY) < totals.end():
            raise ValueError("missing CLI availability count after archive totals")
        match = re.fullmatch(rf"{SUMMARY}[ \t]+(0|[1-9][0-9]*)", summaries[0])
        if not match:
            raise ValueError("invalid CLI availability count")
        stated = int(match[1])
        if not rows:
            # The non-verbose CLI only emits a source module count.
            return stated, None

    if not rows[0].startswith(REPORT + " "):
        raise ValueError("malformed availability report prefix")
    report = json.loads(rows[0][len(REPORT):], object_pairs_hook=unique_fields)
    if not isinstance(report, dict) or set(report) != {"affected_modules", "operations"}:
        raise ValueError("invalid availability report")
    expected, operations = report["affected_modules"], report["operations"]
    if type(expected) is not int or not isinstance(operations, list):
        raise ValueError("invalid availability count or operations")
    modules: dict[str, int] = {}
    for site in operations:
        names = ("module", "function", "operation")
        if (not isinstance(site, dict) or set(site) != {*names, "offset"}
                or type(site["offset"]) is not int or site["offset"] < 0
                or any(not isinstance(site[k], str) or not site[k].strip()
                       or not site[k].isprintable() for k in names)):
            raise ValueError("invalid unavailable operation")
        module = site["module"]
        modules[module] = modules.get(module, 0) + 1
    if len(modules) != expected or (stated is not None and stated != expected):
        raise ValueError("inconsistent unavailable module count")
    return expected, modules


def counts(log_text: str) -> tuple[int, int]:
    """FIELD-GUESS lines, and STUBBED FUNCTIONS — not stub LINES.

    Counting lines made the number depend on the log's verbosity: a
    `--verbose` bake prints each skip twice (a WARN and a DEBUG), so the
    same tree measured 11 without the flag and 18 with it.  A ratchet
    whose value moves with a logging flag is not measuring the tree.
    Measured 2026-09-09 on two logs of the same population."""
    guesses = sum(1 for line in log_text.splitlines() if "FIELD-GUESS-HARD-1" in line)
    return guesses, len(skipped_names(log_text))


def skipped_names(log_text: str) -> set[str]:
    """The stubbed functions BY NAME.

    Kept separate from `counts` so the two can disagree loudly: a SKIP
    line this pattern cannot parse would silently shrink the roster
    comparison while leaving the count right, so `main` checks that the
    two agree before reading either."""
    return {m.group(1) for m in SKIP_NAME.finditer(log_text)}


def compare(found: set, roster: set) -> tuple[list, list]:
    """Split what the bake produced against what the roster claims.

    Separated from the scan so a control can drive it without a bake —
    the half a count ratchet has and never tests."""
    return sorted(found - roster), sorted(roster - found)


def self_test() -> int:
    """Both halves, and both must be able to FAIL.

    The pattern half: a SKIP line the name pattern cannot read shrinks the
    roster comparison while leaving the count right — `main` refuses on
    that disagreement, and this checks the pattern reads both spellings.
    The roster half: THE SWAP, which is the shape a count cannot report."""
    bad = 0
    sample = (
        "[lenient] SKIP top-level fn verify_cog (bug-class): undefined variable\n"
        "[lenient] SKIP QuicPath.on_bytes_sent (bug-class): cannot assign\n"
        "[lenient] SKIP default-body Foo.bar (bug-class): unresolved call\n"
    )
    got = skipped_names(sample)
    if got != {"verify_cog", "QuicPath.on_bytes_sent", "Foo.bar"}:
        print(f"self-test: SKIP_NAME missed a declaration kind: {sorted(got)}",
              file=sys.stderr)
        bad += 1
    verbose = sample + "[lenient] SKIP top-level fn verify_cog: undefined variable\n"
    if counts(verbose) != (0, 3):
        print("self-test: verbose diagnostics changed the function count", file=sys.stderr)
        bad += 1
    if len(got) != sum(1 for l in sample.splitlines() if "[lenient] SKIP" in l):
        print("self-test: the parsed names and the line count disagree on a "
              "sample where they must not", file=sys.stderr)
        bad += 1

    app, gone = compare({"a"}, {"b"})
    if not app or not gone:
        print("self-test: a swap of equal size reported nothing — the roster "
              "comparison has degenerated back into a count", file=sys.stderr)
        bad += 1
    if compare({"a"}, {"a"}) != ([], []):
        print("self-test: an unchanged population reported a difference",
              file=sys.stderr)
        bad += 1

    success = "verum_stdlib_precompiler: 3 modules, 12 functions in 1.234s, 1234 bytes"
    failure = "verum_stdlib_precompiler: precompile_stdlib failed"
    totals = "\x1b[1mModules compiled\x1b[0m 3\nFunctions compiled 12\nArchive size 1234 bytes\n"
    cli = "    --> Precompiling stdlib to VBC archive\n" + totals
    for text, expected in (
        (success, True), (cli, True), (failure, False), (success + "\n" + failure, False),
        (totals, False), (cli.replace("stdlib", "cog example 0.1.0"), False),
        ("Modules compiled 3", False), ("Archive size 1234 bytes", False),
        (success.replace("3 modules", "0 modules"), False),
    ):
        if completed_bake(text) != expected:
            print(f"self-test: incorrect completion verdict for {text!r}", file=sys.stderr)
            bad += 1

    if bad:
        return 1
    print(f"[ok] self-test: {len(got)} declaration kinds, completion checks and same-size "
          f"swap checked. Roster {len(OBSERVED)}, baseline {BASELINE_PANIC_STUBS}")
    return 0


def main() -> int:
    if "--self-test" in sys.argv[1:]:
        return self_test()
    args = [a for a in sys.argv[1:] if a != "--check"]
    check = "--check" in sys.argv[1:]
    if len(args) != 1:
        print(__doc__, file=sys.stderr)
        return 2

    path = pathlib.Path(args[0])
    if not path.is_file():
        print(f"bake log not found: {path}", file=sys.stderr)
        return 2

    try:
        text = path.read_text(encoding="utf-8")
    except (OSError, UnicodeError) as error:
        print(f"cannot read bake log {path} ({error})", file=sys.stderr)
        return 2
    guesses, stubs = counts(text)

    if not completed_bake(text):
        print(
            f"{path} lacks a successful precompile summary with module, function "
            f"and byte counts. Refusing to read 0/0 as success.",
            file=sys.stderr,
        )
        return 2

    names = skipped_names(text)
    print(f"FIELD-GUESS-HARD-1 : {guesses} (baseline {BASELINE_FIELD_GUESS})")
    print(f"stubbed function(s): {stubs} (baseline {BASELINE_PANIC_STUBS}, "
          f"{len(OBSERVED)} on the roster) "
          f"— {sum(1 for l in text.splitlines() if '[lenient] SKIP' in l)} log line(s)")

    # EVERY SKIP LINE MUST YIELD A NAME.  This used to compare the line
    # count against the parsed-name count and refuse when they differed —
    # which fired on a `--verbose` log for the wrong reason: the pattern
    # had read every name, and the log simply printed each skip twice.
    # The guard was right to fire and wrong about why, so it now asks the
    # question it meant to ask: is there a SKIP line this pattern cannot
    # read? A pattern gap would shrink the roster comparison silently,
    # which is the shape this file exists to refuse.
    unparsed = [
        line.strip()
        for line in text.splitlines()
        if "[lenient] SKIP" in line and not SKIP_NAME.search(line)
    ]
    if unparsed:
        print(
            f"{len(unparsed)} SKIP line(s) that SKIP_NAME cannot read, so the "
            f"roster comparison below would be taken over a subset. First:\n"
            f"    {unparsed[0][:160]}\n"
            "Fix the pattern before reading any number.",
            file=sys.stderr,
        )
        return 2

    try:
        affected, modules = availability(text)
    except (ValueError, RecursionError) as error:
        print(f"cannot verify unavailable operations ({error})", file=sys.stderr)
        return 2
    print(f"modules with unavailable operations: {affected}")
    if modules is not None:
        print(f"unavailable operation sites: {sum(modules.values())}")
        for module, count in sorted(modules.items()):
            print(f"    {module}  {count}")
    elif affected:
        print("Run stdlib precompile with --verbose for operation details.")

    appeared, disappeared = compare(names, set(OBSERVED))
    for n in sorted(names):
        mark = "NEW " if n in set(appeared) else "    "
        print(f"    {mark}{n}  —  {OBSERVED.get(n, 'cause not on the roster')}")
    for n in disappeared:
        print(f"    GONE {n}  —  no longer stubbed; remove it from OBSERVED")

    if not check:
        return 0

    failed = affected != 0
    if failed:
        print(f"Incomplete stdlib. {affected} module(s) contain unavailable operations.", file=sys.stderr)
    if appeared or disappeared:
        print(
            f"MEMBERSHIP CHANGED: {len(appeared)} new, {len(disappeared)} gone. "
            "Investigate the named failures. Retire a resolved entry only after "
            "checking a complete warning-enabled build. Never raise the threshold.",
            file=sys.stderr,
        )
        failed = True
    for name, got, want in (
        ("FIELD-GUESS-HARD-1", guesses, BASELINE_FIELD_GUESS),
        ("panic stubs", stubs, BASELINE_PANIC_STUBS),
    ):
        if got > want:
            print(
                f"RATCHET: {name} rose to {got} (baseline {want}). Each one is a "
                f"defect the build does NOT fail on — a guessed field index or a "
                f"function replaced by a runtime panic.",
                file=sys.stderr,
            )
            failed = True
        elif got < want:
            print(
                f"RATCHET: {name} dropped to {got} (baseline {want}). Lower the "
                f"baseline in the same commit that earns it — a silently improving "
                f"number is how a gate stops measuring.",
                file=sys.stderr,
            )
            failed = True

    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
