#!/usr/bin/env python3
"""An `@name(...)` in EXPRESSION position that the compiler cannot honour.

FIXED AT THE ROOT 2026-09-16 (T1124), and this gate outlives the fix
because the two guard different things.  The compiler now REFUSES such a
call — `verum_types` checks the name, its arity and its argument kinds
against one registry (`crates/verum_ast/src/meta_fn.rs`) before typing
anything — so a name that misses the rosters no longer compiles.  This
gate keeps counting them in `core/` because a REFUSAL is still a broken
stdlib file, and because the roster below records which names are
*expected* to be in that state: a new one appearing is the signal.

WHAT IT USED TO BE, kept because the roster's shape is inherited from it.
The catch-all of the meta-function match in inference read

    _ => Type::unit(),

and the parser pushed an `E0410` *warning* for a name outside its private
`KNOWN_META_FUNCTIONS` list and built `ExprKind::MetaFunction` anyway, so
nothing refused.  Downstream, the expression had type `Unit`: a zero-byte
object.

What that cost, measured: `core/io/file.vr` built its `fstat(2)` buffer
with `unsafe { @zeroed() }`.  `@zeroed` is not a meta-function, so the
buffer was `Unit`, so `File.size()` handed the FFI a zero-byte object and
returned `size ERR {Other, None}`; a direct field read on the same buffer
panicked with `field index 11 ... exceeds object data size 0
type_id=16777230 type='?'`.  Data size 0 is the signature of `Unit`, not
of a mis-laid struct — reading it as a layout defect sent one session
after `@repr(C)`, which was the wrong fix.

WHY A GATE AND NOT THE WARNING.  `verum check` against a `core/` carrying
three live `@zeroed()` calls returns rc=0 and prints ZERO `E0410` lines:
the stdlib path swallows the parser's attribute warnings entirely.  The
defect is invisible to every other instrument in the tree.

TWO ROSTERS, BOTH READ FROM THE COMPILER, never transcribed:

  * `KNOWN_META_FUNCTIONS` in the parser — what does not warn.
  * the arms of the meta-function match in type inference — what actually
    gets a type.

A name must miss BOTH to be a violation.  Keying on the parser roster
alone paints five correct sites red (`@size_of`, `@align_of`, `@asm`
warn but are typed), and a false plus costs more than a false minus.

TWO SHAPES REACH VALUE POSITION, and the second was a blind spot in this
gate's first draft:

  (A) the meta-call is not the first token on its line — an argument, a
      `let` initialiser, an operand.
  (B) the meta-call IS first on its line and the next non-blank line
      starts with `}` — it is the TAIL of a block, so its `Unit` is the
      block's value, and for a function body that is the return value.
      A declaration attribute is never followed by `}`: there would be
      nothing left for it to attribute.  Checked against every such site
      in `core/` — all of them are `@unreachable` or `@builtin_*`, none
      a plausible attribute.

Shape (B) is the same failure `check-cfg-block-tail` (T0805) gates for
`@cfg` blocks, with a different producer.  Sixteen `@builtin_*` sites in
`core/math/` are function bodies consisting of one unknown meta-call, so
each of those functions returns `Unit` whatever its signature says.

DECLARATION ATTRIBUTES ARE NOT THIS.  `@derive`, `@inline`, `@ffi`,
`@thread_local` and 75 other names reach the *attribute* parser, which
has its own list; there are 4000+ such occurrences in `core/`.  The
discriminator is position: a declaration attribute is the FIRST token on
its line.  Anything else is an expression.

KNOWN LIMITATION, with its exposure measured and enumerated in FULL —
there are TWO doors, not one, and naming half an exposure is the failure
this gate keeps finding elsewhere. The variant exclusion matches only a
BARE `|` before the name, so both of these read as expressions:

  * a compact declaration putting two attributed variants on ONE line,
    `type X is | @a(0) A | @b(1) B;` — the SECOND attribute;
  * a FIRST variant carrying an attribute with NO leading pipe,
        type X is
            @a(0) A
            | @a(1) B;
    which `variant_list = [ '|' ] , variant , { '|' , variant }`
    (grammar/verum.ebnf:793) permits, because the leading pipe is
    optional and `variant = { attribute } , identifier , …` (:826) puts
    the attribute before the name.

Neither shape occurs in `core/` — measured at zero for both. And for the
first door: across every `.vr` file exactly ONE `@name` is preceded by
a prefix ending in `|`, and it is a lambda body —
`core/math/autodiff.vr:217`, `let pullback = |seed| @vbc(...)`. Widening
the rule to "the prefix ends with `|`" would silence that lambda, which is
a genuine expression position, so the narrow rule is the correct one here
and the limitation is recorded rather than traded away.

SCOPE IS `core/`, and that is measured rather than convenient: across
every tracked `.vr` file the population is 345 sites, of which 310 are in
`vcs/` — a conformance suite where an unknown meta-function can be a
deliberate test input — and exactly 35 are in `core/`, the shipped
standard library.  Widening to `vcs/` would need each of those 310
triaged first.
"""

from __future__ import annotations

import argparse
import pathlib
import re
import sys

REPO = pathlib.Path(__file__).resolve().parents[2]
PARSER = REPO / "crates/verum_fast_parser/src/expr.rs"
REGISTRY = REPO / "crates/verum_ast/src/meta_fn.rs"
INFER = REPO / "crates/verum_types/src/infer/expr.rs"
CORE = REPO / "core"

# Roster keyed on IDENTITY (the name), never on line numbers: a file that
# grows by ten lines must not move this table, and a name that is SWAPPED
# for another must not pass by keeping the total.
KNOWN: dict[str, int] = {
    # LOWERED 28 -> 8 on 2026-09-11 (T1352). Twenty names left this roster
    # in one pass and NOT by being excused: nineteen `@builtin_*` names are
    # now read from the arms that implement them (`codegen_builtin_roster`),
    # and six of those arms were written by that task. A name here is one
    # that still compiles to nothing.
    "transport_roundtrip": 4,
    "builtin_unglue": 1,
    "llm_oracle": 1,
}
# Derived, never written beside the table: a hand-typed total has drifted
# from its own roster before.
BASELINE = sum(KNOWN.values())

STRING = re.compile(r'"(?:[^"\\]|\\.)*"')
META = re.compile(r"@([A-Za-z_][A-Za-z0-9_]*)")
# A type declaration can put its binder list or its marker on another line.
TYPE_MARKER_ALIAS = re.compile(
    r"\btype\s+[A-Za-z_]\w*\b[^;{}@]*?\bis\s+@(?P<name>builtin_[a-z_0-9]+)\s*;"
)
# The whole line is one meta-call and nothing else.
ALONE = re.compile(r"^\s*@[A-Za-z_][A-Za-z0-9_]*\s*(\(.*\))?\s*;?\s*$")
# A call followed by a comma is an operand, including a final operand
# that closes an enclosing application before that comma.
ARGUMENT = re.compile(r"^\s*@[A-Za-z_][A-Za-z0-9_]*\s*\(.*\)[\s)]*,\s*$")

# Floors for the two extractions.  An instrument that cannot find its
# input must get STRICTER, not softer: a silent empty roster would make
# every name "known" and this gate would go green on a broken tree.
MIN_PARSER_NAMES = 20
MIN_INFER_NAMES = 10


def parser_roster() -> set[str]:
    """THE names the compiler recognises in expression position.

    Read from `verum_ast::meta_fn::REGISTRY`, which is where the roster
    lives since T1124. It used to be a private `KNOWN_META_FUNCTIONS` list
    inside the parser, with a second copy in the type checker and a third
    in VBC codegen — and they disagreed in every direction: 31 names the
    parser admitted had no lowering, three the checker typed were reported
    unknown by the parser, one codegen implements warned on every use.

    `no_private_roster_survives` below is what keeps this true: a new
    private list in the parser makes this gate fail rather than silently
    measure the wrong thing.
    """
    rows = re.findall(r'row\(\s*"([A-Za-z_][A-Za-z0-9_]*)"', REGISTRY.read_text())
    return set(rows)


def unimplemented_roster() -> set[str]:
    """Registry rows marked `Unimplemented` — names that are RECOGNISED and
    still have no value to produce.

    These are refused by the type checker now, so they cannot reach `core/`
    and answer `nil`. The set is extracted so that a row flipped to
    `Implemented` without a lowering is visible here rather than at a user.
    """
    out: set[str] = set()
    for name, body in re.findall(
        r'row\(\s*"([A-Za-z_][A-Za-z0-9_]*)"(.*?)\),\n', REGISTRY.read_text(), re.S
    ):
        if "Unimplemented" in body:
            out.add(name)
    return out


def no_private_roster_survives() -> list[str]:
    """The drift-source, checked as absent.

    A roster that is one table is only one table for as long as nobody adds
    a second. The three that existed before T1124 each looked reasonable in
    isolation; what made them expensive was that no instrument compared
    them.
    """
    problems: list[str] = []
    if "const KNOWN_META_FUNCTIONS" in PARSER.read_text():
        problems.append(
            f"{PARSER.relative_to(REPO)}: a private meta-function roster is back; "
            "the authority is crates/verum_ast/src/meta_fn.rs"
        )
    return problems


def inference_roster() -> set[str]:
    """The names the type checker has a TYPING arm for.

    Anchored on the function that owns the match, not on a destructuring
    line: `infer_expr_meta_function` used to destructure and match in one
    body, and when T1124 split the match out into
    `meta_function_result_type` the old anchor stopped matching. The gate
    refused to judge rather than reporting an empty roster — which is the
    floor below doing its job — but an anchor that moves with a refactor is
    one this file should not have had.
    """
    lines = INFER.read_text().splitlines()
    start = None
    for i, line in enumerate(lines):
        if "fn meta_function_result_type(" in line:
            start = i
            break
    if start is None:
        return set()
    names: set[str] = set()
    for line in lines[start : start + 420]:
        if re.match(r'^            "', line):
            names |= set(re.findall(r'"([a-z_0-9]+)"', line.split("=>")[0]))
    return names


def codegen_builtin_roster() -> set[str]:
    """THE `builtin_` NAMESPACE, read from the arms that implement it.

    `try_compile_builtin` holds the cubical expression lowerings, keyed
    with the `@`. Type declaration markers have a separate syntax position.
    """
    text = (REPO / "crates/verum_vbc/src/codegen/expressions.rs").read_text()
    return set(re.findall(r'"@(builtin_[a-z_0-9]+)"', text))


def cubical_type_markers() -> set[str]:
    text = (REPO / "crates/verum_ast/src/ty.rs").read_text()
    return set(re.findall(r'"@(builtin_[a-z_0-9]+)"\s*=>\s*Some\(Self::', text))


FUNCTION_HEAD = re.compile(r"\bfn\s+[A-Za-z_]\w*\s*")
# Bare attributes before a named parameter or a managed self receiver. Their
# spelling alone cannot distinguish them from expression-position meta-calls.
PARAMETER_ATTRIBUTE = re.compile(
    r"@[A-Za-z_]\w*(?=\s+(?:(?:mut\s+)?[A-Za-z_]\w*\s*:|"
    r"(?:&\s*(?:(?:checked|unsafe|mut)\s+)*)?self\s*[,)]))"
)
DELIMITER = re.compile(r"->|=>|[(){}\[\]<>]")
PARAMETER_DELIMITER = re.compile(r"[(){},\[\]]")


def parameter_attribute_sites(text: str) -> set[int]:
    candidates = {m.start() for m in PARAMETER_ATTRIBUTE.finditer(text)}
    if not candidates:
        return set()
    sites = set()
    for head in FUNCTION_HEAD.finditer(text):
        start = head.end()
        if text.startswith("<", start):
            # The function telescope can itself contain a function type. Its
            # result arrow or a comparison within a refinement does not close it.
            closing = [">"]
            for token in DELIMITER.finditer(text, start + 1):
                value = token.group()
                if value == closing[-1]:
                    closing.pop()
                    if not closing:
                        start = token.end()
                        break
                elif value in ("(", "[", "{") or value == "<" and closing[-1] == ">":
                    closing.append({"(": ")", "[": "]", "{": "}", "<": ">"}[value])
        while start < len(text) and text[start].isspace():
            start += 1
        if not text.startswith("(", start):
            continue
        # Only the start of a formal parameter can carry its attribute. A
        # default value (including a nested call) still contains expressions.
        depth = 1
        formal_start = start + 1
        for token in PARAMETER_DELIMITER.finditer(text, start + 1):
            pos = token.start()
            value = token.group()
            if depth == 1 and value in (",", ")"):
                while formal_start < pos and text[formal_start].isspace():
                    formal_start += 1
                if formal_start in candidates:
                    sites.add(formal_start)
                formal_start = pos + 1
            if value in ("(", "[", "{"):
                depth += 1
            elif value in (")", "]", "}"):
                depth -= 1
                if depth == 0:
                    break
    return sites


def scan(root: pathlib.Path, accepted: set[str], type_markers: set[str]) -> dict[str, list[str]]:
    """Expression-position `@name` occurrences whose name is in neither roster."""
    found: dict[str, list[str]] = {}
    for path in sorted(root.rglob("*.vr")):
        try:
            text = path.read_text(errors="replace")
        except OSError:
            continue
        # Preserve newlines so a reported site still names its source line.
        scrubbed = "\n".join(STRING.sub('""', line.split("//")[0]) for line in text.splitlines())
        marker_sites = (
            {m.start("name") - 1 for m in TYPE_MARKER_ALIAS.finditer(scrubbed)}
            if "@builtin_" in scrubbed else set()
        )
        parameter_sites = parameter_attribute_sites(scrubbed)
        src = scrubbed.split("\n")
        next_line_offset = 0
        for lineno, line in enumerate(src, 1):
            code = line
            line_offset = next_line_offset
            next_line_offset += len(line) + 1
            for m in META.finditer(code):
                if m.group(1) in accepted:
                    continue
                in_type_alias = line_offset + m.start() in marker_sites
                if in_type_alias and m.group(1) in type_markers:
                    continue
                if line_offset + m.start() in parameter_sites:
                    continue
                before = code[: m.start()].strip()
                # A VARIANT attribute in a sum-type declaration:
                #     public type GpioMode is
                #         | @value(0b0000) Input
                #         | @value(0b0001) OutputPushPull
                # `variant_list = [ '|' ] , variant , { '|' , variant }`
                # (grammar/verum.ebnf:793). The only other production that
                # opens with `|` is `lambda_expr = '|' , param_list_lambda ,
                # '|' , expression`, whose params are bare identifiers, so a
                # `@` cannot appear there — the exclusion is exact, not a
                # heuristic. Ten sites in core/ have this shape (`@value` x9
                # in sys/bitfield.vr, `@default` in runtime/supervisor.vr)
                # and every one of them was a FALSE POSITIVE in this gate's
                # first roster.
                if before == "|":
                    continue
                if before == "" and not in_type_alias and not ARGUMENT.fullmatch(code):
                    # First token on the line. A declaration attribute —
                    # UNLESS the call is ALONE on its line and the block
                    # closes right after it, in which case the call is the
                    # block's tail and its Unit is the block's value.
                    #
                    # "Alone on its line" is load-bearing: `@inline public
                    # fn fail() -> ExitCode { ... }` and `@bits(4) reserved:
                    # UInt8,` are attributes whose declaration sits on the
                    # SAME line, and both can be followed by a closing
                    # brace. Without this clause the gate paints them red.
                    if not ALONE.match(code):
                        continue
                    nxt = next(
                        (
                            l
                            for l in src[lineno:]
                            if l.strip() and not l.lstrip().startswith("//")
                        ),
                        "",
                    )
                    # A bare `}` or `},` closes a BLOCK (function body, match
                    # arm). `};` closes a type declaration, so what preceded
                    # it was a field, not a tail.
                    if not re.match(r"\}\s*,?\s*$", nxt.strip()):
                        continue
                rel = path.relative_to(REPO) if path.is_relative_to(REPO) else path
                found.setdefault(m.group(1), []).append(f"{rel}:{lineno}")
    return found


def self_test() -> int:
    """Pin the detector: it must fire on the shape it exists for, stay
    silent on the shape it must not paint, and know a declaration
    attribute from an expression."""
    import tempfile

    accepted = {"cfg", "size_of", "derive"}
    type_markers = cubical_type_markers()
    cases = [
        ("let x: T = unsafe { @nosuch() };", True, "expression meta-call"),
        ("    let n = @size_of(T);", False, "accepted name"),
        ("@derive(Debug)", False, "declaration attribute, first token"),
        ("// let x = @nosuch();", False, "comment line"),
        ('    print("@nosuch()");', False, "inside a string literal"),
        ("    let y = @cfg(a) { @nosuch(1) };", True, "nested in an accepted call"),
        ("    | @nosuch(0b01) Medium", False, "variant attribute after a bare pipe"),
        ("type Line<A>(x: A, y: A) is @builtin_path;", False, "cubical declaration marker"),
        ("type Line<A>(x: A, y: A) is @builtin_pth;", True, "misspelled type marker"),
        ("fn bad() -> Int { @builtin_path() }", True, "type marker in a value expression"),
    ]
    # Shape (B) needs two lines, so it is pinned separately.
    multi = [
        ("    @nosuch()\n}", True, "block tail: next line closes the block"),
        ("    @nosuch(x)\n},", True, "block tail of a match arm"),
        ("@nosuch(x)\npublic fn f() -> Int { 1 }", False, "attribute: a declaration follows"),
        ("    @size_of(T)\n}", False, "block tail with an accepted name"),
        ("    @nosuch public fn f() -> Int { 1 }\n}", False,
         "attribute with its declaration on the SAME line"),
        ("    @nosuch(4) field: UInt8,\n};", False, "field attribute before a type close"),
        ("public type I\n    is\n    @builtin_interval;", False, "multiline type marker"),
        ("public type I\n    is\n    @builtin_intervaal;", True, "misspelled multiline type marker"),
        ("type I is @builtin_interval;\nfn f() -> Int { @builtin_interval() }", True,
         "an accepted declaration does not admit a later expression"),
        ("fn read(@nosuch x: &Int) -> Int { *x }", False, "named parameter attribute"),
        ("fn read(x: Int, @nosuch &mut self) {}", False, "receiver attribute"),
        ("fn read<F: fn(Int) -> Int>(\n @nosuch x: &Int) {}", False, "generic function parameter"),
        ("fn read(x: Int = f(@nosuch & self)) {}", True, "expression in a parameter default"),
        ("fn read() { f(@nosuch & self) }", True, "expression in the body"),
        ("fn read(@nosuch x: &Int) { f(@nosuch & self) }", True, "one spelling in both positions"),
        ("f(\n    @nosuch(9),\n    1)", True, "first argument of a multiline call"),
        ("f(g(9,\n    @nosuch(7)),\n    1)", True, "last argument of a nested call"),
    ]
    failures = 0
    with tempfile.TemporaryDirectory() as td:
        for i, (src, want, why) in enumerate(cases + multi):
            d = pathlib.Path(td) / f"c{i}"
            d.mkdir()
            (d / "m.vr").write_text(src + "\n")
            got = bool(scan(d, accepted, type_markers))
            if got != want:
                print(f"  SELF-TEST FAIL ({why}): want fire={want} got={got} :: {src}")
                failures += 1
    if failures:
        print(f"[FAIL] detector self-test: {failures} case(s)")
        return 2
    print(f"[ok] detector self-test: {len(cases) + len(multi)} cases")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--self-test", action="store_true", help="pin the detector and exit")
    args = ap.parse_args()

    if args.self_test:
        return self_test()

    rc = self_test()
    if rc:
        return rc

    for problem in no_private_roster_survives():
        print(f"[FAIL] {problem}")
        return 1

    parser_names = parser_roster()
    infer_names = inference_roster()
    if len(parser_names) < MIN_PARSER_NAMES:
        print(
            f"[FAIL] meta_fn::REGISTRY yielded {len(parser_names)} names "
            f"(< {MIN_PARSER_NAMES}) — the roster moved or "
            f"{REGISTRY.relative_to(REPO)} changed shape. Refusing to judge."
        )
        return 2
    if len(infer_names) < MIN_INFER_NAMES:
        print(
            f"[FAIL] the inference match yielded {len(infer_names)} names "
            f"(< {MIN_INFER_NAMES}) — {INFER.relative_to(REPO)} changed shape. "
            f"Refusing to judge."
        )
        return 2

    # The `builtin_` namespace is open, so neither literal roster above can
    # contain it — but a name under it that codegen IMPLEMENTS is not an
    # untyped call, it is a working one. Reading the implementing arms
    # keeps this count about names that really do compile to nothing,
    # instead of about the shape of two lists (T1352).
    codegen_names = codegen_builtin_roster()
    found = scan(CORE, parser_names | infer_names | codegen_names, cubical_type_markers())
    total = sum(len(v) for v in found.values())

    new_names = sorted(set(found) - set(KNOWN))
    gone_names = sorted(set(KNOWN) - set(found))
    moved = sorted(
        n for n in set(found) & set(KNOWN) if len(found[n]) != KNOWN[n]
    )

    unimplemented = unimplemented_roster()
    print(
        f"meta-function names accepted by the compiler: "
        f"{len(parser_names)} in the registry ({len(unimplemented)} of them "
        f"recognised-but-unimplemented, and therefore REFUSED at the call) "
        f"+ {len(infer_names)} typed + {len(codegen_names)} codegen builtins "
        f"= {len(parser_names | infer_names | codegen_names)} distinct"
    )
    print(f"untyped expression meta-calls in core/: {total} (roster {BASELINE})")

    if new_names:
        print(
            f"\n[FAIL] {len(new_names)} name(s) NOT in the roster — "
            f"each is REFUSED at the call, so its file does not compile:"
        )
        for n in new_names:
            for loc in found[n][:6]:
                print(f"    @{n} at {loc}")
            if len(found[n]) > 6:
                print(f"    ... and {len(found[n]) - 6} more")
        print(
            "\n  A meta-function the compiler does not know is not a lint: it is\n"
            "  refused at the call since T1124, so a name here does not compile.\n"
            "  Spell it as something that exists, or add a row to\n"
            f"  {REGISTRY.relative_to(REPO)} together with the lowering that\n"
            "  makes the row's `Implemented` true."
        )
        return 1

    if moved:
        print(f"\n[FAIL] {len(moved)} roster name(s) changed count — new sites appeared:")
        for n in moved:
            print(f"    @{n}: roster {KNOWN[n]}, found {len(found[n])}")
            for loc in found[n]:
                print(f"        {loc}")
        return 1

    if gone_names:
        print(f"\n[ok] {len(gone_names)} roster name(s) fixed since the baseline: "
              f"{', '.join('@' + n for n in gone_names)}")
        print("  Lower the roster in this file to lock the win in.")

    print(f"\n[ok] no new untyped meta-calls in core/ ({total} known)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
