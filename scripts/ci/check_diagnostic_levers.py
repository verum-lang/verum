#!/usr/bin/env python3
"""A lever whose VALUE is a name pattern must be on the levers page.

WHY THIS EXISTS
---------------
Most `VERUM_*` levers are presence flags — any value turns them on.
Some match their value against a name, so `LEVER=1` selects names
containing the digit one, which is usually none, and prints nothing.
An empty trace is indistinguishable from a code path that never ran.

TWO MATCH KINDS, and they disagree about the empty string. A substring
lever shows everything for `LEVER=` (`name.contains("")` is true);
`VERUM_TRACE_TYPE_CLAIM` compares for EQUALITY (`w == "*" || w == name`)
and shows nothing for it. Seven levers additionally guard with
`!v.is_empty()`, so no value shows everything at all. The page carries
the per-lever answer; this gate only keeps the ROSTER exact.

Measured 2026-09-10: that reading was reached twice in one session by
two people, and the second time it was filed as a missing-instrument
defect before the lever was read. The knowledge existed — a doc comment
in `verum_types/src/infer/path_resolution.rs` says `VERUM_DUMP_VBC`
filters by function name — and was in a file nobody consults about
`VERUM_DUMP_VBC`.

BOTH DIRECTIONS FAIL. A new filter-shaped lever missing from the page
is the obvious one. A row on the page whose lever is no longer
filter-shaped is the dangerous one: a reader who checks the reference,
finds nothing, and concludes "it must be a flag" is exactly the person
this page is for.

FINDING THE SHAPE — four binding forms, added one census at a time,
each after a count that looked complete without it:

    let x    = env::var("L")            let-binding          ->  1 lever
    if let Ok(x) = env::var("L")        carried DUMP_VBC     -> 18 levers
    let Ok(x) = env::var("L") else      let-else
    match env::var("L") { Ok(x) => …    carried TYPE_CLAIM,
                                        BARE_VARIANT, CANON  -> 21 levers
    env::var("L").map(|x| …)            carried CONST_RESOLVE -> 22 levers

Every one of those four numbers looked like an answer, and none was
refuted by inspection. Each was refuted by a lever whose behaviour
somebody already knew being absent from the list — twice by a peer
applying the test to this detector after reading it here.

The fifth form is the sharpest: the name is a CLOSURE PARAMETER, bound
by nothing the other four look for, and the lever's FIRST appearance in
that same condition is a bare `is_ok()`.

    A DETECTOR THAT CANNOT FIND A CASE WHOSE ANSWER YOU ALREADY KNOW
    HAS NOT MEASURED ANYTHING YET.

The self-test carries that as an anchor: `VERUM_TRACE_TYPE_CLAIM` must
be on the page, and the match-arm form must be recognised. Without an
anchor a population count cannot be refuted — it always looks plausible.
"""

from __future__ import annotations

import pathlib
import re
import sys

REPO = pathlib.Path(__file__).resolve().parents[2]
CRATES = REPO / "crates"
PAGE = REPO / "docs" / "architecture" / "diagnostic-levers.md"

CALL = re.compile(r'(?:env::var(?:_os)?|env_var_cached!)\("(VERUM_[A-Z0-9_]+)"\)')
BIND = re.compile(
    r"(?:if\s+let\s+(?:Ok|Some)\(([a-z_][a-z0-9_]*)\)|"
    r"let\s+(?:Ok|Some)\(([a-z_][a-z0-9_]*)\)|"
    r"let\s+(?:mut\s+)?([a-z_][a-z0-9_]*))\s*=\s*[^;]*"
    + CALL.pattern
)
# The FOURTH form, and the one that carried three levers past a census
# that looked complete: `match env::var("L") { Ok(v) => … }`.  The name
# is bound in an ARM, on a later line than the call.
ARM = re.compile(r"(?:Ok|Some)\(([a-z_][a-z0-9_]*)\)\s*=>")
# The FIFTH form: the name arrives as a CLOSURE PARAMETER —
# `env::var("L").map(|w| name.contains(&w))`.  Nothing is bound with
# `let`, nothing is matched with an arm, so the four earlier forms walk
# straight past it.
CLOSURE = re.compile(r"\.(?:map|map_or|map_or_else|is_ok_and|is_some_and|and_then)\s*\(\s*\|"
                     r"([a-z_][a-z0-9_]*)\|")
ROW = re.compile(r"^\|\s*`(VERUM_[A-Z0-9_]+)`\s*\|", re.M)
WINDOW = 60


def _candidates(lines: list[str], i: int) -> list[str]:
    """Every name the lever's value could be bound to at line `i`.

    NOT the first one found. `let trace = env::var("L").is_ok_and(|v| …)`
    binds TWO — `trace` by the `let` and `v` by the closure — and taking
    the `let` and stopping searched the window for `trace == name`, which
    is not what the code says. The lever then read as not-filter-shaped
    while this gate reported a clean count.
    """
    cands: list[str] = []
    b = BIND.search(lines[i])
    if b:
        cands.append(b.group(1) or b.group(2) or b.group(3))
    for j in range(i, min(i + 4, len(lines))):
        a = ARM.search(lines[j]) or CLOSURE.search(lines[j])
        if a and a.group(1) not in cands:
            cands.append(a.group(1))
    return [c for c in cands if c]


def _list_filter(window: str, var: str) -> bool:
    """Follow a split value through a collected list to its actual comparison."""
    for split in re.finditer(
        rf"\blet\s+(\w+)\s*(?::[^;=]+)?=\s*{var}\.split\([^;]+\)\.collect\(\)\s*;",
        window,
    ):
        name = re.escape(split[1])
        if re.search(
            rf"\b{name}\.iter\(\)\.any\(\|(\w+)\|\s*[\w.]+\."
            r"(?:contains|starts_with|ends_with)\(\*?\1\)\)",
            window[split.end():],
        ):
            return True
    return False


def _pattern_use(window: str, var: str) -> bool:
    """Is `var`'s VALUE used as a PATTERN in this window, not as a switch?

    `.as_str()` / `.as_ref()` between the name and the comparison is
    spelling, not meaning: `v.as_str() == protocol_name.as_str()` is the
    same exact-match filter as `v == name`. Reading only the bare form hid
    a lever this gate exists to find.
    """
    v = re.escape(var)
    acc = r"(?:\.as_str\(\)|\.as_ref\(\)|\.trim\(\))*"
    if re.search(
        rf"\.(?:contains|starts_with|ends_with|split)\(&?{v}{acc}\)|"
        rf'{v}\s*!=\s*"\*"',
        window,
    ) or _list_filter(window, v):
        return True
    # `w == "*" || w == name` — equality against a NAME, not a literal.
    # The wildcard half confirms the value is a pattern rather than a
    # switch; BOTH spellings of it are in use in this tree, `"*"` and
    # `"1"`, and reading only the first reported `0 undocumented` over
    # levers it could not see.
    # The SIXTH form, and it was found the way every earlier one was —
    # by a lever whose answer was already known reading as not-filter-
    # shaped. `VERUM_TRACE_FFI_WRITEBACK` compares
    # `symbol_idx.to_string() == f`: the lever's value on the RIGHT.
    # Reading only `f == name` missed it while reporting a clean count,
    # which is this detector's own failure mode stated in its docstring.
    named = re.search(
        rf"{v}{acc}\s*==\s*[a-z_][a-z0-9_.()]*\b(?!\")"
        rf"|[a-z_][a-z0-9_.()]*{acc}\s*==\s*{v}\b",
        window,
    )
    wild = re.search(rf"{v}{acc}\s*==\s*\"(?:\*|1)\"|\"(?:\*|1)\"\s*==\s*{v}\b", window)
    return bool(named and wild)


def _filter_at(lines: list[str], i: int) -> str | None:
    call = CALL.search(lines[i])
    if not call or lines[i].lstrip().startswith("//"):
        return None
    window = "\n".join(lines[i: i + 1 + WINDOW])
    if any(_pattern_use(window, name) for name in _candidates(lines, i)):
        return call[1]
    return None


def filter_shaped() -> dict[str, str]:
    """lever -> the first site where its value is used as a pattern."""
    out: dict[str, str] = {}
    for f in sorted(CRATES.rglob("*.rs")):
        try:
            lines = f.read_text(errors="replace").split("\n")
        except OSError:
            continue
        for i, line in enumerate(lines):
            if "VERUM_" not in line:
                continue
            lever = _filter_at(lines, i)
            if lever and lever not in out:
                out[lever] = f"{f.relative_to(REPO)}:{i + 1}"
    return out


def documented() -> set[str]:
    if not PAGE.is_file():
        return set()
    return set(ROW.findall(PAGE.read_text(errors="replace")))


def self_test() -> int:
    bad = 0
    cases = {
        "cached filter":
            'if let Some(key) = crate::env_var_cached!("VERUM_A")\n'
            '    && (key == "1" || key == name.as_str()) {}',
        "cached optional closure":
            'if crate::env_var_cached!("VERUM_A")\n'
            '    .is_some_and(|key| key == "1" || key == name) {}',
        "borrowed substring":
            'if let Ok(key) = std::env::var("VERUM_A")\n'
            '    && name.contains(key.as_str()) {}',
        "list of substrings":
            'let key = std::env::var("VERUM_A").unwrap_or_default();\n'
            "let parts: Vec<&str> = key.split(',').collect();\n"
            'if parts.iter().any(|piece| name.contains(piece)) {}',
        "closure parameter (carried CONST_RESOLVE)":
            'if std::env::var("VERUM_F").is_ok()\n'
            '    && std::env::var("VERUM_F")\n'
            '        .map(|w| func_name.contains(&w) || w == "*")\n'
            '        .unwrap_or(false)\n',
        # THREE FORMS THIS GATE COULD NOT SEE until 2026-09-10, each
        # found by a lever it had silently omitted while reporting
        # `0 undocumented`.
        "let AND closure on one line (carried MOUNT_SCOPED)":
            'let trace = std::env::var("VERUM_G")\n'
            '    .is_ok_and(|v| v == "1" || v == name);\n',
        "`1` as the wildcard instead of `*` (carried MOUNT_AUTH)":
            'let g = std::env::var("VERUM_H")\n'
            '    .is_ok_and(|v| v == "1" || v == name);\n',
        "`.as_str()` before the comparison (carried OBJSAFE)":
            'if std::env::var("VERUM_I")\n'
            '    .is_ok_and(|v| v == "1" || v.as_str() == protocol_name.as_str())\n',
        "match arm (carried TYPE_CLAIM, BARE_VARIANT, CANON)":
            'match std::env::var("VERUM_E") {\n'
            '    Ok(w) => w == "*" || w == name,\n'
            '    Err(_) => false,\n'
            '}\n',
        "if-let (the confirmed form)":
            'if let Ok(filter) = std::env::var("VERUM_A") {\n'
            '    if filter != "*" && !name.contains(&filter) { continue; }\n',
        "plain let":
            'let want = std::env::var("VERUM_B").unwrap_or_default();\n'
            '    if shape.contains(&want) { eprintln!("x"); }\n',
        "let-else":
            'let Ok(pat) = std::env::var("VERUM_C") else { return; };\n'
            '    if n.starts_with(&pat) { eprintln!("y"); }\n',
    }
    flags = {
        "presence flag": 'if std::env::var_os("VERUM_D").is_some() {}',
        "cached flag": 'if crate::env_var_cached!("VERUM_D").is_some_and(|v| v == "1") {}',
        "unrelated list":
            'let key = std::env::var("VERUM_D").unwrap_or_default();\n'
            "let parts: Vec<_> = key.split(',').collect();\n"
            'if others.iter().any(|piece| name.contains(piece)) {}',
        "comment": '// let v = env::var("VERUM_D"); if name.contains(v) {}',
    }
    for fixtures, expected in ((cases, True), (flags, False)):
        for label, src in fixtures.items():
            lines = src.splitlines()
            if any(_filter_at(lines, i) for i in range(len(lines))) != expected:
                print(f"self-test: misclassified {label}", file=sys.stderr)
                bad += 1

    if not documented():
        print(f"self-test: the page parsed to zero rows ({PAGE.name})", file=sys.stderr)
        bad += 1

    if bad:
        print(f"self-test: {bad} FAILED", file=sys.stderr)
        return 1
    for anchor in ("VERUM_TRACE_TYPE_CLAIM", "VERUM_TRACE_CONST_RESOLVE"):
        if anchor not in documented():
            print(f"self-test: the anchor {anchor} is not on the page",
                  file=sys.stderr)
            bad += 1
    anchor = "2 anchors"
    if bad:
        print(f"self-test: {bad} FAILED", file=sys.stderr)
        return 1
    print(f"[ok] self-test: {len(cases)} binding form(s) recognised, "
          f"{len(flags)} negative controls rejected, {len(documented())} row(s) parsed, "
          f"{anchor} present")
    return 0


def main() -> int:
    if "--self-test" in sys.argv:
        return self_test()

    found = filter_shaped()
    doc = documented()
    if not doc:
        print(f"check-diagnostic-levers: {PAGE} has no lever table — the page "
              f"is the roster and this gate cannot run without it",
              file=sys.stderr)
        return 2

    missing = sorted(set(found) - doc)
    stale = sorted(doc - set(found))
    print(f"check-diagnostic-levers: {len(found)} filter-shaped lever(s) in "
          f"crates/, {len(doc)} on the page, {len(missing)} undocumented, "
          f"{len(stale)} documented but no longer filter-shaped")

    if missing:
        print("  UNDOCUMENTED — its value is a pattern and the page does not")
        print("  say so, so `LEVER=1` will read as a silent mechanism:")
        for lever in missing:
            print(f"    + {lever}  ({found[lever]})")
    if stale:
        print("  STALE — the page claims a pattern the code no longer takes.")
        print("  A reader who checks a reference and finds nothing concludes")
        print("  the lever is a flag, which is the reading this page exists")
        print("  to prevent:")
        for lever in stale:
            print(f"    - {lever}")
    return 1 if (missing or stale) else 0


if __name__ == "__main__":
    sys.exit(main())
