#!/usr/bin/env python3
"""INVENTORY-LIVENESS-GATE-1 (T0220): the per-module conformance truth
table (`core-tests/INVENTORY.md`) is hand-maintained and rots against
the drifting bake — twice proven (runtime/recovery 'all GREEN' rows red
on the then-current binary; the platform suite authored 2026-06-27 was
never inventoried at all). This gate makes the table self-verifying.

Two layers, so the cheap half always runs:

STRUCTURAL (no test run needed — `--structural-only`):
  S1  every module row is unique (twin of the frozen unit test
      `inventory_module_rows_unique.rs` — duplicated here so the gate
      is self-contained in CI lanes that don't run cargo tests);
  S2  every module row's directory exists under core-tests/;
  S3  every core-tests/ directory carrying *_test.vr files has a row
      (the 'authored but never inventoried' class);
  S4  every row carries a recognized status token — the table's own
      vocabulary, formalized:
          **stable** | **complete**       -> claims interp-green
          **regression-only**             -> claims interp-green
                                             (regression scope)
          **partial**                     -> claims a mixed state
          **unverified**                  -> no run recorded
      A row with no token is UNCLAIMED and fails S4 (silent rows are
      exactly how false-green enters the table).
  S5  a current count of ignored tests must match the direct suite files.

LIVENESS (needs a results file from a real suite run):
  L1  a module whose row claims interp-green (stable/complete/
      regression-only) must measure ZERO failed and ZERO
      compile-error tests at interp (ignored tests are fine — they
      are the pinned-defect channel);
  L2  when the row's prose pins an explicit green count
      (`N GREEN`, `N/M GREEN`, `N passed / 0 failed`), the measured
      pass count must be >= N (passes may grow; a shrink is drift);
  L3  a module with measured results but NO row is reported (subset
      of S3 that also fires when the row exists but the module path
      spelling drifted).

Results file: JSON-lines as emitted by
    verum test --interp --format json > results.json
(each line: {"event":"test","name":"<module>/<file>::<test>",
             "outcome":"ok|failed|ignored|compile-error", ...}).

Usage:
    python3 scripts/ci/check_inventory.py --structural-only
    python3 scripts/ci/check_inventory.py --results results.json
    python3 scripts/ci/check_inventory.py --results results.json \
        --modules net/http,signal        # verify a subset of rows

Exit 0 = table verified at the requested depth; exit 1 = drift or
structural rot, each finding printed with its row line number.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from collections import defaultdict
from pathlib import Path

from ignored_tests import ignored_tests

REPO = Path(__file__).resolve().parents[2]
INVENTORY = REPO / "core-tests" / "INVENTORY.md"
CORE_TESTS = REPO / "core-tests"

ROW_RE = re.compile(r"^\|\s*`([^`]+)`\s*\|")
# The table's own status vocabulary (census 2026-08-01: 343/378 rows
# already carry one of these; S4 ratchets the remaining rows in).
# **unverified** is the honest fifth state: the row exists (so S3 can
# close) but no measured run has backed its claims yet — the liveness
# layer treats it like **partial** (no green claim to verify).
TOKEN_RE = re.compile(
    r"\*\*(stable|complete|partial|regression-only|unverified)[^*]*\*\*",
    re.IGNORECASE,
)
GREEN_CLAIMS = {"stable", "complete", "regression-only"}
# S5 — a row's own statement of how many `@ignore` pins it has.
# Exclude issue identifiers and ranges such as H3-2 or TLS13-1..3.
PIN_CLAIM = re.compile(r"(?<![\w.-])(\d+)\s+@ignore(?:d)?\b")
PIN_HISTORICAL = re.compile(r"prior prose kept|ORIGINAL DETAIL|was:|formerly", re.I)
# Explicit numeric green claims, most-specific first.
#
# The third pattern used to demand a LITERAL `0 failed`, which blinded
# L2 to 20 of the 54 rows that pin a pass count — every row whose
# measurement recorded some failures alongside the passes. Measured
# 2026-09-04 on `sys/signal`: the row pins "69 passed / 3 failed", a
# fresh interp run measures 58 passed and 14 compile-error, and the
# gate said OK because no pattern matched the row at all.
#
# The pinned number is the PASS COUNT, and a shrink in it is drift
# whatever the failure count beside it says. A row admitting failures
# is if anything the more important one to hold: it is already known to
# be mixed, so nothing else in the table would notice it getting worse.
COUNT_RES = [
    re.compile(r"\b(\d+)\s*/\s*\d+\s+GREEN\b"),
    re.compile(r"\b(\d+)\s+GREEN\b"),
    re.compile(r"\b(\d+)\s+passed\s*/\s*\d+\s+failed\b"),
]
# Directories under core-tests/ that are infrastructure, not modules.
NON_MODULE_DIRS = {"target"}


def parse_rows(path: Path):
    """-> list of (lineno, module, status_token|None, max_green_claim|None)."""
    rows = []
    for lineno, line in enumerate(path.read_text().splitlines(), 1):
        m = ROW_RE.match(line)
        if not m or m.group(1) == "module":
            continue
        module = m.group(1).strip()
        tok = TOKEN_RE.search(line)
        token = tok.group(1).lower() if tok else None
        counts = [int(c.group(1)) for r in COUNT_RES for c in r.finditer(line)]
        rows.append((lineno, module, token, max(counts) if counts else None))
    return rows


def discover_module_dirs():
    """core-tests dirs that carry at least one *_test.vr (recursive leaf
    dirs, expressed relative to core-tests/)."""
    found = set()
    for f in CORE_TESTS.rglob("*_test.vr"):
        rel = f.parent.relative_to(CORE_TESTS)
        parts = rel.parts
        if parts and parts[0] in NON_MODULE_DIRS:
            continue
        found.add("/".join(parts))
    return found


def _unique_fields(pairs):
    fields = {}
    for key, value in pairs:
        if key in fields:
            raise ValueError(f"duplicate JSON field {key!r}")
        fields[key] = value
    return fields


def _count(event, key):
    value = event.get(key)
    if type(value) is not int or value < 0:
        raise ValueError(f"invalid {key} count")
    return value


def load_results(path: Path, tier="interpret", expected=None):
    """Read one CLI run. Keep observed results for diagnostics on incomplete runs.

    The CLI emits a row for every skipped test as well as every selected test.
    Match the two populations separately and verify the final accounting.
    """
    per = defaultdict(lambda: defaultdict(int))
    seen = set()
    passed = failed = skipped = 0
    suite = summary = None
    number = 0
    try:
        with path.open(encoding="utf-8") as stream:
            for number, line in enumerate(stream, 1):
                line = line.strip()
                if not line.startswith("{"):
                    # A combined log can include human-readable diagnostics.
                    continue
                event = json.loads(line, object_pairs_hook=_unique_fields)
                kind = event.get("event")
                if summary is not None:
                    raise ValueError("event after suite summary")
                if suite is None:
                    if kind != "suite" or event.get("tier") != tier:
                        raise ValueError(f"expected a {tier} suite header")
                    suite = event
                    selected = _count(suite, "selected")
                    ignored = _count(suite, "ignored")
                    if _count(suite, "total") != selected + ignored:
                        raise ValueError("suite total disagrees with selection")
                    continue
                if kind == "summary":
                    summary = event
                    continue
                if kind != "test":
                    raise ValueError(f"unexpected event {kind!r}")
                name = event.get("name")
                if not isinstance(name, str) or not name.strip():
                    raise ValueError("missing test name")
                if name in seen:
                    raise ValueError(f"duplicate test {name!r}")
                seen.add(name)
                outcome = event.get("outcome")
                if outcome in ("ok", "ignored"):
                    code = event.get("exit_code")
                    if (code is not None and (type(code) is not int or code != 0)
                            or event.get("signal") is not None):
                        raise ValueError(f"{name} reports {outcome} with process failure")
                    if outcome == "ignored":
                        skipped += 1
                    else:
                        passed += 1
                elif outcome in ("failed", "compile-error"):
                    failed += 1
                else:
                    raise ValueError(f"unrecognized outcome for {name!r}")
                head = name.split("::", 1)[0]
                per[head.rsplit("/", 1)[0]][outcome] += 1
        if suite is None or summary is None:
            raise ValueError("missing suite header or final summary")
        if expected is not None and (len(seen) != len(expected) or seen != set(expected)):
            raise ValueError("test names disagree with the expected suite")
        if (passed + failed, skipped) != (selected, ignored):
            raise ValueError(
                f"expected {selected} selected and {ignored} ignored tests, "
                f"received {passed + failed} selected and {skipped} ignored"
            )
        for key, actual in (("total", len(seen)), ("passed", passed),
                            ("failed", failed), ("ignored", skipped)):
            if _count(summary, key) != actual:
                raise ValueError(f"summary {key} disagrees with test rows")
    except (OSError, ValueError) as error:
        return per, f"invalid test stream at line {number} of {path}: {error}"
    return per, None


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--results", type=Path, default=None)
    ap.add_argument("--structural-only", action="store_true")
    ap.add_argument(
        "--modules",
        default=None,
        help="comma-separated module subset to verify (liveness layer)",
    )
    args = ap.parse_args()

    rows = parse_rows(INVENTORY)
    raw_lines = INVENTORY.read_text().splitlines()
    findings: list[str] = []

    # S1 — unique module rows.
    seen: dict[str, int] = {}
    for lineno, module, _tok, _cnt in rows:
        if module in seen:
            findings.append(
                f"S1 duplicate row: `{module}` at lines {seen[module]} and {lineno}"
            )
        else:
            seen[module] = lineno

    # S2 — row -> directory (or a root-level single-file suite:
    # `tests/<module>.vr` — the runner names those file-modules by
    # their stem, discovered by the first full liveness sweep).
    for lineno, module, _tok, _cnt in rows:
        if (CORE_TESTS / module).is_dir():
            continue
        if (REPO / "tests" / f"{module}.vr").is_file():
            continue
        if (REPO / "tests" / module).is_dir():
            continue
        findings.append(
            f"S2 row without directory: `{module}` (line {lineno}) — "
            f"none of core-tests/{module}/, tests/{module}/ or "
            f"tests/{module}.vr exists"
        )

    # S3 — directory -> row (the 'never inventoried' class).
    dirs = discover_module_dirs()
    row_names = set(seen)
    for d in sorted(dirs - row_names):
        findings.append(
            f"S3 test directory never inventoried: core-tests/{d}/ carries "
            f"*_test.vr but INVENTORY.md has no `{d}` row"
        )

    # S4 — every row carries a recognized status token.
    for lineno, module, token, _cnt in rows:
        if token is None:
            findings.append(
                f"S4 unclaimed row: `{module}` (line {lineno}) carries none of "
                f"**stable**/**complete**/**partial**/**regression-only** — "
                f"an unclaimed row is unverifiable and reads as green"
            )

    # S5 — a row that states an `@ignore` pin count must match the files.
    #
    # Measured 2026-09-04: of 42 rows stating a count, 32 disagree, and 20
    # of those claim MORE pins than exist. That direction is how a row
    # goes green-while-red: `collections/count_min` said "4 @ignore'd
    # construction-gated pins" over a file carrying 2, and the two that
    # lost their pin are exactly the two the liveness layer then caught
    # failing. The row did not drift away from the code; someone
    # un-pinned two tests and left the count and the status behind.
    #
    # OWN FILES ONLY. `core-tests/net/h3/` has ten subdirectories and each
    # has its OWN row, so counting recursively charges a parent with its
    # children's pins — that reading turned `net/h3` into a false
    # positive at 2-vs-5.
    #
    # A count inside a historical segment ("prior prose kept:", "ORIGINAL
    # DETAIL") is a record, not a claim, and is skipped.
    for lineno, module, _token, _cnt in rows:
        line = raw_lines[lineno - 1] if lineno - 1 < len(raw_lines) else ""
        m = PIN_CLAIM.search(line)
        if m is None or PIN_HISTORICAL.search(line[: m.start()]):
            continue
        d = CORE_TESTS / module
        if not d.is_dir():
            continue
        actual = sum(
            sum(1 for _ in ignored_tests(f.read_text(encoding="utf-8")))
            for f in d.glob("*.vr")
        )
        claimed = int(m.group(1))
        if claimed != actual:
            findings.append(
                f"S5 pin count `{module}` (line {lineno}) states {claimed} "
                f"@ignore pin(s), the module's own files carry {actual}"
            )

    if not args.structural_only:
        if args.results is None:
            print(
                "check-inventory: liveness layer requested but no --results "
                "file given (run `verum test --interp --format json > "
                "results.json` first, or pass --structural-only)",
                file=sys.stderr,
            )
            return 1
        per, error = load_results(args.results)
        if error:
            findings.append(f"[liveness] {error}")
        subset = (
            {m.strip() for m in args.modules.split(",")} if args.modules else None
        )
        measured_names = set(per)
        if subset is not None:
            for name in sorted(subset - row_names):
                findings.append(f"L3 requested module has no inventory row: {name!r}")
        for lineno, module, token, green_claim in rows:
            if subset is not None and module not in subset:
                continue
            got = per.get(module)
            if got is None:
                # A green-claiming row with NO measured tests is drift:
                # the suite no longer discovers this module at all.
                if token in GREEN_CLAIMS:
                    findings.append(
                        f"L1 `{module}` (line {lineno}) claims **{token}** but "
                        f"the run discovered ZERO tests for it"
                    )
                continue
            failed = got.get("failed", 0) + got.get("compile-error", 0)
            if token in GREEN_CLAIMS and failed:
                findings.append(
                    f"L1 `{module}` (line {lineno}) claims **{token}** but "
                    f"measures {failed} failing "
                    f"(failed={got.get('failed', 0)}, "
                    f"compile-error={got.get('compile-error', 0)}, "
                    f"ok={got.get('ok', 0)}, ignored={got.get('ignored', 0)})"
                )
            if green_claim is not None and got.get("ok", 0) < green_claim:
                findings.append(
                    f"L2 `{module}` (line {lineno}) pins {green_claim} GREEN "
                    f"but measures only {got.get('ok', 0)} passing"
                )
        if subset is None:
            for m in sorted(measured_names - row_names):
                findings.append(
                    f"L3 measured module with no row: `{m}` "
                    f"({dict(per[m])}) — inventory it"
                )

    if findings:
        print(f"check-inventory: {len(findings)} finding(s):\n")
        for f in findings:
            print(f"  {f}")
        return 1
    depth = "structural" if (args.structural_only or args.results is None) else "structural+liveness"
    print(f"check-inventory OK ({depth}; {len(rows)} rows)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
