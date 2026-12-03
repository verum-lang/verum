#!/usr/bin/env python3
"""Check the set of namespaced stdlib intrinsic declarations absent from VBC.

WHAT IS BEING FROZEN, and why it is not a bug list.  A body
`@intrinsic("name", args)` whose key has no registry entry is handled
CORRECTLY by the compiler: it warns at compile time and lowers to a runtime
trap that names the key.

    WARN [intrinsic] unregistered @intrinsic("verum.quic.connect") in
         subject — lowering to a runtime trap; register it or reroute to a
         registered name

    Panic: @intrinsic("verum.quic.connect") is not implemented in this
           build (called from subject); it has no registry entry, so there
           is no value to return

Nothing here asks for that to change.  What this gate freezes is the SIZE
AND MEMBERSHIP of the declared-but-unimplemented surface, so it cannot grow
without a decision, and so that implementing one shows up as a deliberate
edit rather than as silence.

The VBC registry supplies the identities used for dispatch. Tests and error
messages can name an unregistered operation to assert its failure.

WHY THIS IS NOT ONLY A SCAFFOLDING QUESTION.  `net/quic` and `net/tls`
carry their status in `core-tests/INVENTORY.md` ("@ignore'd — backend not
yet implemented"), so a reader can find out.  `core/math/ieee754_deterministic`
does not, and it is publicly mountable:

    mount core.math.ieee754_deterministic.{sqrt};  sqrt(2.0)
      -> Panic: @intrinsic("verum.libm_deterministic.sqrt") is not
         implemented in this build

WHY A SET AND NOT A COUNT.  A count agrees while the membership changes:
implement one key, add another, and the number is unmoved.  That blindness
is not hypothetical in this tree — the barename-collision ratchet was
extended to a membership register for exactly this reason after a same-size
swap printed "at baseline".  So the roster is the artefact and the count is
derived from it, never written beside it.

WHY THE COMPILE-TIME WARNING DOES NOT SUBSTITUTE.  It reaches a user
compiling their OWN file.  It does NOT reach anyone for stdlib code: the
bake compiles `core/` inside a cargo build script, whose `tracing` output
cargo hides.  A user meets the trap only as a runtime panic.  So the
warning cannot be the ratchet.
"""

from __future__ import annotations

import argparse
import pathlib
import re
import sys

REPO = pathlib.Path(__file__).resolve().parents[2]
CORE = REPO / "core"
REGISTRY = REPO / "crates" / "verum_vbc" / "src" / "intrinsics" / "registry.rs"
ROSTER = pathlib.Path(__file__).resolve().parent / "intrinsic_keys_unimplemented.txt"

KEY_RE = re.compile(r'@intrinsic\(\s*"(verum\.[A-Za-z0-9_.]+)"')


def declared_keys(root: pathlib.Path) -> set[str]:
    """Every `verum.*` intrinsic key named by a `@intrinsic(...)` in `core/`."""
    keys: set[str] = set()
    for p in sorted(root.rglob("*.vr")):
        try:
            keys.update(KEY_RE.findall(p.read_text(encoding="utf-8", errors="replace")))
        except OSError:
            continue
    return keys


def registered_names(source: str) -> set[str]:
    """Read the identity field of each entry used to build the VBC registry."""
    table = re.search(
        r"^static\s+ALL_INTRINSICS\s*:\s*&\[Intrinsic\]\s*=\s*&\[(.*?)^\];",
        source, re.MULTILINE | re.DOTALL,
    )
    if table is None:
        raise ValueError("could not locate the VBC intrinsic table")
    constants = dict(re.findall(
        r'^\s*(?:pub(?:\([^)]*\))?\s+)?const\s+(\w+)\s*:\s*&str\s*=\s*"([^"]+)"\s*;',
        source, re.MULTILINE,
    ))
    entries = re.split(r"^\s*Intrinsic\s*\{", table[1], flags=re.MULTILINE)[1:]
    names = set()
    for entry in entries:
        field = re.search(r'^\s*name\s*:\s*(?:"([^"]+)"|(\w+))\s*,', entry, re.MULTILINE)
        name = (field[1] or constants.get(field[2])) if field else None
        if not name or name in names:
            raise ValueError("missing, unresolved or duplicate name in the VBC intrinsic table")
        names.add(name)
    if not names:
        raise ValueError("the VBC intrinsic table is empty")
    return names


def load_roster() -> set[str] | None:
    if not ROSTER.is_file():
        return None
    return {
        line.strip()
        for line in ROSTER.read_text(encoding="utf-8").splitlines()
        if line.strip() and not line.startswith("#")
    }


def write_roster(keys: set[str]) -> None:
    header = (
        "# Declared-but-unimplemented `verum.*` intrinsic keys (T1368).\n"
        "# Regenerate with: python3 scripts/ci/check_intrinsic_keys_implemented.py --write\n"
        "# A key leaves this list when VBC registers it or the declaration is removed.\n"
        "# A key JOINS it when core/ declares a new @intrinsic nothing backs.\n"
        "#\n"
        "# THERE IS A SECOND EXIT, and it was taken on 2026-09-12 (A111): the\n"
        "# declaration was MISNAMED and got corrected.  `core/protobuf/wire.vr`\n"
        "# called `verum.float.f32_to_bits` / `verum.float.f64_to_bits`; the\n"
        "# registry carries the same two operations under their BARE names, which\n"
        "# core.metrics and core.database.mysql were already calling.  Nothing was\n"
        "# implemented — a working intrinsic was simply reached by its real name,\n"
        "# and protobuf went from aborting on every float to encoding one.\n"
        "#\n"
        "# Before reaching for that exit, check that the bare twin MEANS the same\n"
        "# thing.  Measured the same day: 35 of these keys have a bare name in the\n"
        "# registry, and all but those two are false friends — `verum.quic.connect`\n"
        "# against a socket `connect`, `verum.libm_deterministic.sin` against the\n"
        "# platform `sin` whose whole point is that it is NOT reproducible.  A\n"
        "# reroute there would trade an honest abort for a silently wrong answer.\n"
    )
    ROSTER.write_text(header + "\n".join(sorted(keys)) + "\n", encoding="utf-8")


def self_test() -> int:
    """The extractor must find a key, and must not find one that is absent."""
    sample = 'fn f() { @intrinsic("verum.quic.connect", a) }\n// @intrinsic("verum.not.real")\n'
    got = set(KEY_RE.findall(sample))
    # The regex does NOT exempt comments — stated rather than hidden: a key
    # named in a comment is still a key someone may uncomment, and a false
    # PLUS here costs a deletion review, while a false minus costs a silent
    # gap. Both sample keys must be found.
    want = {"verum.quic.connect", "verum.not.real"}
    if got != want:
        print(f"[FAIL] self-test: extractor returned {sorted(got)}, want {sorted(want)}")
        return 2
    if KEY_RE.findall('@intrinsic("add", a, b)'):
        print("[FAIL] self-test: a bare (non-`verum.`) key must not be collected")
        return 2
    registry = '''
const QUERY: &str = "verum.real.query";
static ALL_INTRINSICS: &[Intrinsic] = &[
    Intrinsic {
        name: QUERY,
        doc: "verum.missing",
    },
    Intrinsic {
        name: "verum.real.exit",
    },
];
fn diagnostic() { lookup("verum.missing"); }
'''
    if registered_names(registry) != {"verum.real.query", "verum.real.exit"}:
        print("[FAIL] registry identities differ from the declared entries")
        return 2
    print("  [ok] source declarations and registry identities")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--check", action="store_true", help="return non-zero on drift")
    ap.add_argument("--write", action="store_true", help="regenerate the roster")
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()

    if args.self_test:
        return self_test()
    rc = self_test()
    if rc:
        return rc

    if not CORE.is_dir() or not REGISTRY.is_file():
        print("[FAIL] the standard library or VBC registry is missing.")
        return 2

    declared = declared_keys(CORE)
    if not declared:
        print("[FAIL] no `verum.*` intrinsic keys found in core/ at all — the "
              "scan did not run, and an empty scan would pass this gate "
              "vacuously.")
        return 2
    try:
        implemented = declared & registered_names(REGISTRY.read_text(encoding="utf-8"))
    except (OSError, ValueError) as error:
        print(f"[FAIL] {error}")
        return 2
    unimplemented = declared - implemented

    if args.write:
        write_roster(unimplemented)
        print(f"[write] roster: {len(unimplemented)} unimplemented of {len(declared)} declared")
        return 0

    roster = load_roster()
    if roster is None:
        print(f"[FAIL] roster missing: {ROSTER}")
        print("  A missing register is a REFUSAL, not a pass — without it this "
              "gate cannot tell an implemented key from a deleted one.")
        return 2

    added = sorted(unimplemented - roster)
    gone = sorted(roster - unimplemented)

    print(f"intrinsic keys: {len(declared)} declared in core/, "
          f"{len(implemented)} registered in VBC, "
          f"{len(unimplemented)} not")

    if not added and not gone:
        print(f"[ok] roster exact: {len(roster)} unimplemented keys, membership unchanged")
        return 0

    if added:
        print(f"\n[FAIL] {len(added)} NEW declared-but-unimplemented key(s):")
        for k in added:
            print(f"    {k}")
        print(
            "\n  Each is a public surface that compiles, warns where nobody\n"
            "  reads it, and traps on first call. Implement it, reroute it to\n"
            "  a registered name, or add it to the roster WITH the reason."
        )
    if gone:
        print(f"\n[stale] {len(gone)} roster entry/entries are no longer "
              f"unimplemented — implemented, or the declaration is gone:")
        for k in gone:
            print(f"    {k}")
        print("\n  Delete their lines (`--write` regenerates), so the ratchet "
              "keeps tightening.")

    return 1 if args.check else 0


if __name__ == "__main__":
    sys.exit(main())
