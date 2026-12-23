#!/usr/bin/env python3
"""Ratchet on `mount` statements in core-tests that name something core/ never declares.

WHAT THIS CANNOT SEE.  It checks names that ARE mounted.  A file that
never mounts a module at all has no statement to check, and every use of
those names is an `unbound variable` the compiler catches and this gate
does not.  Measured 2026-09-04: core-tests/base/env/integration_test.vr
mounted `core.prelude.*` and `core.collections.list.List` and used seven
names from `core.base.env` — 15 errors, invisible here.  Closing that
would mean resolving every free identifier, which is name resolution,
not a grep.

WHY.  Five conformance tests were found broken this way in one afternoon
(2026-09-04): the stdlib was reshaped and the test kept the old spelling.

    core-tests/security/zk/halo2/circuit  mount ColumnType   -> CircuitColumnType
    core-tests/async/intrinsics           mount Executor     -> ExecutorHandle
    core-tests/async/executor             mount RuntimeConfig-> never existed
    core-tests/math/distributed           ReduceOp.Avg       -> .Mean
    core-tests/net/tls13                  (annotations)

One unresolved name fails the WHOLE file, so a single stale mount hides
every test in it — halo2 reported 35 errors from one bad name.  Nothing
was checking, because a rename lands in core/ and nobody greps
core-tests.

WHAT THIS IS NOT.  It is not a resolver.  A name counts as present if the
module file declares it (type / fn / const / module), lists it as a
variant of a sum type, or re-exports it via its own `mount`.  That is
approximate in the safe direction — over-accepting — and the residue is
frozen in a baseline.  The ratchet is the point: a NEW unresolved name
fails, the existing backlog does not.
"""
import re
import sys
import pathlib
import collections
from functools import lru_cache

if __package__:
    from .intrinsic_declarations import tokens
else:
    from intrinsic_declarations import tokens

REPO = pathlib.Path(__file__).resolve().parents[2]
CORE, TESTS = REPO / "core", REPO / "core-tests"
KNOWN = pathlib.Path(__file__).with_name("test_mounts_known_unresolved.txt")

MOUNT_BRACE = re.compile(r"^\s*mount\s+([a-z_][\w.]*)\s*\.\s*\{([^}]*)\}\s*;", re.M | re.S)
MOUNT_ONE = re.compile(r"^\s*mount\s+([a-z_][\w.]*)\.([A-Za-z_]\w*)\s*;", re.M)
# This is a source inventory. Whether the requesting test can reach a
# scoped declaration is checked by the compiler with the actual module id.
VIS = r"(?:(?:pub|public)(?:\s*\([^()]*\))?\s+)?"
ATTRS = r"(?:@[A-Za-z_]\w*(?:\([^()]*\))?\s+)*"
DECL = re.compile(
    r"^\s*" + ATTRS + r"(?P<visibility>" + VIS + r")"
    + r"(?:(?:pure|async|cofix|unsafe|meta(?:\s*\([^()]*\))?)\s+)*"
    + r"(?:context(?:\s+(?:type|protocol|async))?|type|fn\s*\*?|let|const|module)\s+"
    + r"(?:affine\s+|linear\s+)?(?P<name>[A-Za-z_]\w*)",
    re.M,
)
# A sum type's VARIANTS are declared by the type, not by a `type`/`fn` line.
# Without this, `Some` / `None` / `Ok` / `Err` read as unresolved and the
# census reported 455 files instead of 164.
TYPEBODY = re.compile(r"^\s*" + VIS + r"type\s+(?:(?:affine|linear)\s+)?\w+(?:<[^>]*>)?\s+is\b(.*?);", re.M | re.S)
CAPWORD = re.compile(r"\b([A-Z]\w*)\b")
# A RE-EXPORT'S BRACE LIST IS ITS NAMES, and this pattern used to capture
# only the FIRST word after `mount` — the SUBMODULE. Measured 2026-09-13 on
# `core/term/layout/mod.vr`, whose
# `public mount .constraint.{LayoutConstraint, LayoutConstraint as Constraint, …}`
# yielded `constraint`, `flex`, `grid`, `rect`, `responsive`, `shortcuts`
# and not one type name. Every type a module offers only by re-export read
# as UNRESOLVED, which is a false positive that costs a whole test file
# ("one unresolved name fails the WHOLE file", as this gate's own message
# says) and which the known-unresolved baseline then froze in place.
# A single re-export contributes its leaf (or its explicit alias).
REEXPORT_PATH = re.compile(
    r"^\s*(?:pub|public)\s+(?:mount|link)\s+[\w.]*\.([A-Za-z_]\w*)(?:\s+as\s+(\w+))?\s*;", re.M
)
# Traverse explicit public wildcard edges. An ordinary private glob brings
# names into scope but cannot supply a public umbrella export.
REEXPORT_GLOB = re.compile(
    r"^\s*(?:public|pub)\s+(?:mount|link)\s+([.\w]+)\.\*\s*;", re.M
)
REEXPORT_BRACE = re.compile(r"\bmount\b[^;{]*\{([^}]*)\}\s*;", re.S)
# A `mount { … }` list may carry line comments between its entries.  The
# first version split the brace body on commas and treated the prose as
# names, so a comment about `memcpy_addr` produced entries like
# "and the bare names now belong" — and because the fragments varied
# between runs the ratchet was not even stable.  A name is an identifier
# or it is not a name.
IDENT = re.compile(r"^[A-Za-z_]\w*$")
LINE_COMMENT = re.compile(r"//[^\n]*")


def source_text(text: str) -> str:
    # A comment can contain both a semicolon in the middle of a sum
    # declaration and text which looks like a re-export. Retain layout.
    code = []
    end = 0
    for offset, word in tokens(text):
        gap = text[end:offset]
        if gap:
            code.append(gap if gap.isspace() else re.sub(r"[^\n]", " ", gap))
        # The lexer emits the opening quote of an ordinary string as a
        # one-character token. Mask it too, including an optional extern ABI.
        keep = word.isidentifier() or (len(word) == 1 and word != '"')
        code.append(word if keep else " " * len(word))
        end = offset + len(word)
    return "".join(code)


def declaration_header(text: str) -> str:
    """Keep module declarations and direct members of top-level extern blocks."""
    top = []
    start = depth = 0
    external = False
    # Scan the literal-free source by delimiters, not lines. An ABI may
    # precede the opening brace on its own line, and several foreign
    # functions may share a line. Nested modules remain opaque.
    for m in re.finditer(r"\bextern\s*\{|[{};]", text):
        if m[0] == ";":
            if depth == 1 and external:
                top.append(text[start:m.end()])
                start = m.end()
        elif m[0] == "}":
            depth -= 1
            if depth == 0:
                start = m.end()
        else:
            if depth == 0:
                top.append(text[start:m.end()])
                external = m[0] != "{"
                start = m.end()
            depth += 1
    top.append(text[start:])
    return "\n".join(top)


_cache: dict[str, set[str]] = {}


def module_names(path: str) -> set[str] | None:
    """Collect the source names along public glob edges, including cycles."""
    path = path.removeprefix("core.")
    if path in _cache:
        return _cache[path] or None
    pending = [path]
    visited: set[str] = set()
    names: set[str] = set()
    while pending:
        owner = pending.pop()
        if owner in visited:
            continue
        visited.add(owner)
        local, edges = local_names(owner, owner != path)
        names.update(local)
        pending.extend(edges)
    _cache[path] = names
    return names or None


@lru_cache(maxsize=None)
def local_names(path: str, via_glob: bool) -> tuple[set[str], set[str]]:
    edges: set[str] = set()
    parts = [p for p in path.split(".") if p]
    if parts and parts[0] == "core":
        parts = parts[1:]
    base = CORE.joinpath(*parts) if parts else CORE
    files = [f for f in (base.with_suffix(".vr"), base / "mod.vr") if f.exists()]
    names: set[str] = set()
    for f in files:
        t = source_text(f.read_text(encoding="utf-8"))
        header = declaration_header(t)
        for m in DECL.finditer(header):
            if not via_glob or m["visibility"].strip() in {"public", "pub"}:
                names.add(m["name"])
        names.update(alias or item for item, alias in REEXPORT_PATH.findall(header))
        for prefix in REEXPORT_GLOB.findall(header):
            if prefix.startswith("."):
                parent = parts if f.name == "mod.vr" else parts[:-1]
                edges.add(".".join([*parent, prefix[1:]]))
            elif prefix.startswith("core."):
                edges.add(prefix[5:])
        if via_glob:
            # Only follow the visible declarations and re-exports above.
            # Mentioning a private type in a public body does not export it.
            continue
        for body in REEXPORT_BRACE.findall(t):
            for raw in LINE_COMMENT.sub("", body).split(","):
                item = raw.strip()
                if " as " in item:
                    # Both halves are reachable: the source name through a
                    # plain re-export, the alias through the rename.
                    for half in item.split(" as "):
                        half = half.strip()
                        if IDENT.match(half):
                            names.add(half)
                elif IDENT.match(item):
                    names.add(item)
        for body in TYPEBODY.findall(t):
            names |= set(CAPWORD.findall(body))
    return names, edges


def unresolved() -> dict[str, list[str]]:
    out: dict[str, list[str]] = collections.defaultdict(list)
    for tf in sorted(TESTS.rglob("*_test.vr")):
        t = source_text(tf.read_text(encoding="utf-8"))
        items = [
            (m.group(1), LINE_COMMENT.sub("", m.group(2)).split(","))
            for m in MOUNT_BRACE.finditer(t)
        ]
        items += [(m.group(1), [m.group(2)]) for m in MOUNT_ONE.finditer(t)]
        for mod, names in items:
            have = module_names(mod)
            if have is None:
                continue  # module path not on disk — a different defect
            for raw in names:
                n = raw.strip().rstrip(",")
                if not IDENT.match(n):
                    continue
                if n not in have:
                    out[str(tf.relative_to(REPO))].append(f"{mod}.{n}")
    return out


def controls() -> bool:
    """Both poles, run before any number is believed."""
    maybe = module_names("core.base.maybe") or set()
    ok = True
    if not ({"Some", "None"} <= maybe):
        print("control FAILED: Some/None do not resolve in core.base.maybe", file=sys.stderr)
        ok = False
    if "ZzNoSuchNameEver" in maybe:
        print("control FAILED: a bogus name resolved", file=sys.stderr)
        ok = False
    tensor = module_names("core.math.tensor") or set()
    if "Mean" not in tensor:  # a VARIANT, not a declaration — the 455-vs-164 case
        print("control FAILED: variant `Mean` not seen in core.math.tensor", file=sys.stderr)
        ok = False
    required = {
        "core.database.sqlite.native.l5_sql.planner": {"PnLimit", "PnUnion", "PnGroupBy"},
        "core.intrinsics.arithmetic": {"checked_add_u64", "checked_mul_u64", "checked_sub_u64"},
        "core.intrinsics": {"min_align"},
        "core.io": {"IoErrorKind"},
        "core.sys": {"IdtEntry"},
        "core.sys.windows.kernel32": {"WAIT_TIMEOUT", "GetCurrentProcessId"},
        "core.math.gpu": {"ComputeDevice"},
        "core.base.log": {"Logger"},
        "core.mem.segment": {"unlink_heap_segment"},
    }
    for owner, wanted in required.items():
        symbols = module_names(owner) or set()
        if not wanted <= symbols or "ZzNoSuchNameEver" in symbols:
            print(f"control FAILED: {owner} missing {wanted - symbols}", file=sys.stderr)
            ok = False
    return ok


def pairs(u: dict[str, list[str]]) -> list[str]:
    return sorted(f"{f}\t{n}" for f, ns in u.items() for n in ns)


def main() -> int:
    if not controls():
        print("REFUSING to report: a control failed", file=sys.stderr)
        return 2
    u = unresolved()
    now = set(pairs(u))
    if "--write-baseline" in sys.argv:
        KNOWN.write_text(
            "\n".join(
                [
                    "# `mount` names in core-tests that core/ does not appear to declare.",
                    "# Approximate by design — see the module docstring.  A line REMOVED",
                    "# is a test repaired or a false positive eliminated; a line ADDED is",
                    "# a test mounting a name the stdlib no longer has, and one such name",
                    "# fails the whole file.",
                    "#",
                    "# Generated by: scripts/ci/check_test_mounts_resolve.py --write-baseline",
                ]
                + sorted(now)
            )
            + "\n"
        )
        print(f"[ok] baseline written: {len(now)} pair(s) over {len(u)} file(s)")
        return 0
    known = set()
    if KNOWN.exists():
        known = {
            ln.rstrip("\n")
            for ln in KNOWN.read_text().splitlines()
            if ln.strip() and not ln.startswith("#")
        }
    new = sorted(now - known)
    gone = sorted(known - now)
    if gone:
        print(f"[ok] {len(gone)} mount(s) now resolve — re-record with --write-baseline")
    if new:
        print(f"\n[fail] {len(new)} core-tests mount(s) name something core/ does not declare:")
        for line in new[:20]:
            f, n = line.split("\t", 1)
            print(f"    {n}\n        mounted by {f}")
        if len(new) > 20:
            print(f"    … and {len(new) - 20} more")
        print(
            "\nOne unresolved name fails the WHOLE file, so this hides every test\n"
            "in it.  Either the stdlib was renamed and the test was not, or the\n"
            "name never existed.  Fix the test, or re-record the baseline in a\n"
            "commit that says why."
        )
        return 1
    print(f"[ok] test-mount ratchet holds: {len(now)} known unresolved, none new")
    return 0


if __name__ == "__main__":
    sys.exit(main())
