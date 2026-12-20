#!/usr/bin/env python3
"""A `core/` type declared without `public` must not be named by a public signature.

WHY THIS IS A DEFECT AND NOT A STYLE QUESTION.  A94 made non-`public` stdlib
declarations stop answering in user programs, which is right: a program that
mounts nothing could name 302 private `core/` constants.  But visibility is a
statement about a NAME, and a signature is a statement about a TYPE — so a
public method may return a type the caller is forbidden to name, and then
every method on the result is unreachable.  The diagnostic points at the
method:

    l.iter().transduce(id).fold(0, f)
    error<E400>: no method named `fold` found for type
                 `TransducedIter<ListIter<A>, &A>`

`Iterator.transduce` is a default method of the PUBLIC `Iterator` protocol and
returns `TransducedIter<Self, B>`, and `core/base/iterator.vr` declared that
type without `public` — the only two such declarations in that file, against 54
public ones.  It cost registry-next its whole search module, and nothing in the
tree announced it: the type checker reported a missing METHOD.

WHY IT WAS INVISIBLE FOR SO LONG.  The flag is written by the stdlib BAKE, so
a build served from a cached archive keeps the old, permissive metadata however
new its Rust is.  Six consecutive binaries spanning six hours all reported
`Stdlib precompile cache HIT (blake3 cce44fb820de7fe1)` and all behaved as if
A94 had never landed.  A source-level gate does not depend on a bake and is the
only place this can be checked cheaply.

WHAT IT COUNTS.  A top-level `type X …` in `core/` with no `public`, whose bare
name appears in a signature that is itself public:

  * `public fn …` at top level,
  * `public fn …` inside an `implement` block,
  * any `fn …` declared in a `public type … is protocol { … }` body.

SIGNATURES ARE JOINED ACROSS LINES, and that is not a detail: the first version
of this census matched single lines and reported 8.  It missed
`StatefulTransducedIter`, whose forcing signature — `Iterator.transduce_stateful`
— puts its return type on a continuation line.  Joining raised the answer to 11.
A census that reads only the first line of a declaration undercounts by exactly
the declarations someone took care to format.

Private implementation details in a function body are outside its signature.
For a direct callable input, the language requires an @sync_cleanup alias to
be private. Check the types in that callable instead. The same alias in a
return type or a container still counts as a private name.
"""

import os
import re
import sys
import tempfile

CORE = os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(
    os.path.abspath(__file__)))), "core")

# A ratchet at zero: the eleven that existed were fixed in the same change
# that installed this, so a first violation is a new one.
BASELINE = 0

PUBLIC_TYPE = re.compile(r"^public type ([A-Z][A-Za-z0-9_]*)")
PRIVATE_TYPE = re.compile(r"^(?:@sync_cleanup\s+)?type ([A-Z][A-Za-z0-9_]*)")
PUBLIC_PROTO = re.compile(r"^public type ([A-Z][A-Za-z0-9_]*)(<[^>]*>)? is protocol")
TOP_PUBLIC_FN = re.compile(r"^public\s+(pure\s+|async\s+|const\s+|unsafe\s+)*fn\s")
IMPL_PUBLIC_FN = re.compile(r"^\s{4}public\s+(pure\s+|async\s+|const\s+|unsafe\s+)*fn\s")
PROTO_FN = re.compile(r"^\s{4}(pure\s+|async\s+|const\s+|unsafe\s+)*fn\s")
IDENT = re.compile(r"\b([A-Z][A-Za-z0-9_]*)\b")

# Recognize only unambiguous headers. More complex declarations retain the
# full set of names seen by the census.
SIMPLE_HEADER = re.compile(
    r"^(?:\w+\s+)*fn\s+\w+\s*(?:<[^(){};]+>\s*)?\((?P<params>[^(){};]*)\)"
)
HEADER_END = re.compile(r"\s*(?:->\s*[\w.]+(?:\s*<[\w., &]+>)?\s*)?([;{])")
CALLABLE_TYPE = r"(?:&\s*(?:mut\s+)?)?[A-Z]\w*"
CLEANUP_ALIAS = re.compile(
    rf"type\s+([A-Z]\w*)\s+is\s+(fn\s*\(\s*(?:{CALLABLE_TYPE}"
    rf"(?:\s*,\s*{CALLABLE_TYPE})*)?\s*\)(?:\s*->\s*{CALLABLE_TYPE})?)\s*;"
)


def vr_files(root):
    for dirpath, _, files in os.walk(root):
        for fn in sorted(files):
            if fn.endswith(".vr"):
                yield os.path.join(dirpath, fn)


def declarations(root):
    """(private_types, public_type_names) over the tree."""
    public, private = set(), {}
    for path in vr_files(root):
        with open(path, encoding="utf-8", errors="replace") as fh:
            for lineno, line in enumerate(fh, 1):
                m = PUBLIC_TYPE.match(line)
                if m:
                    public.add(m.group(1))
                    continue
                m = PRIVATE_TYPE.match(line)
                if m:
                    private.setdefault(m.group(1), (path, lineno))
    return {k: v for k, v in private.items() if k not in public}, public


def cleanup_aliases(lines, private):
    """Recognize local synchronous function aliases, never arbitrary private types.

    The AST's synchronous_cleanup_alias requires exactly one argument-free
    marker and a private non-generic synchronous callable. Restrict expansion
    to plain argument and result types whose names can be checked directly.
    """
    if not any("@sync_cleanup" in line for line in lines):
        return {}
    aliases = {}
    markers = 0
    seen = set()
    for raw in lines:
        line = raw.partition("//")[0].strip()
        if not line:
            continue
        if line == "@sync_cleanup":
            markers += 1
            continue
        if line.startswith("@sync_cleanup "):
            markers += 1
            line = line[len("@sync_cleanup "):].strip()
        elif line.startswith("@"):
            # A malformed or repeated marker cannot grant an exemption.
            if line.startswith("@sync_cleanup"):
                markers = 2
            continue
        declaration = PRIVATE_TYPE.match(raw)
        if declaration and declaration[1] in seen:
            # Conditional declarations with the same name are ambiguous.
            aliases.pop(declaration[1], None)
        elif declaration and markers == 1:
            match = CLEANUP_ALIAS.fullmatch(line)
            if match:
                aliases[match[1]] = match[2]
        if declaration:
            seen.add(declaration[1])
        markers = 0
    # The global name census omits private declarations whose spelling is
    # public elsewhere. Keep the alias visible if expanding it would hide
    # such a private input or result from this very module.
    masked = seen.difference(private)
    return {name: ty for name, ty in aliases.items()
            if masked.isdisjoint(IDENT.findall(ty))}


def signature_names(signature, aliases):
    """Expand only entire named inputs of the form 'parameter: Alias'."""
    head = SIMPLE_HEADER.match(signature)
    if aliases and head and re.fullmatch(r"[\w\s,:&]+", head["params"]):
        # Never discard an input when a continued result could name the
        # same alias again. Expand only after seeing the end of the header.
        if not HEADER_END.match(signature, head.end()):
            return set(IDENT.findall(signature))
        params = re.sub(
            r"(^|,)\s*(\w+)\s*:\s*([A-Z]\w*)\s*(?=,|$)",
            lambda m: f"{m[1]}{m[2]}: {aliases.get(m[3], m[3])}",
            head["params"],
        )
        signature = signature[:head.start("params")] + params + signature[head.end("params"):]
    return set(IDENT.findall(signature))


def without_inline_body(signature, lines, last):
    """Drop one complete trailing body, preserving record and refinement types."""
    head = SIMPLE_HEADER.match(signature)
    if not head or not signature.endswith("}"):
        return signature
    end = HEADER_END.match(signature, head.end())
    if not end or end[1] != "{":
        return signature
    # A second top-level block or a continued signature could make this
    # first block a refinement. Keep all its names in either case.
    body = signature[end.end():-1]
    if any(token in body for token in ('"', "'", "//", "/*")):
        return signature
    depth = 1
    for char in body:
        depth += (char == "{") - (char == "}")
        if depth == 0:
            return signature
    if depth != 1:
        return signature
    for j in range(last + 1, len(lines)):
        following = lines[j].strip()
        if following and not following.startswith("//"):
            if not re.match(r"(?:}|(?:public|fn|type|implement)\b)", following):
                return signature
            break
    return signature[:end.end()]


def joined_signature(lines, i):
    """The signature starting at `lines[i]`, joined across continuations.

    Retain continuations after a return arrow and generic return types.
    Bound the scan to twelve lines as in the original census.
    """
    out, depth = [], 0
    for j in range(i, min(i + 12, len(lines))):
        text = lines[j]
        out.append(text.strip())
        depth += text.count("(") - text.count(")")
        closed = depth <= 0 and (")" in text or j > i)
        if closed and ("{" in text or text.rstrip().endswith(";")):
            break
    return without_inline_body(" ".join(out), lines, j)


def census(root):
    private, public = declarations(root)
    hits = []
    for path in vr_files(root):
        with open(path, encoding="utf-8", errors="replace") as fh:
            lines = fh.read().splitlines()
        aliases = cleanup_aliases(lines, private)
        in_public_protocol, protocol = False, None
        for i, line in enumerate(lines):
            m = PUBLIC_PROTO.match(line)
            if m:
                in_public_protocol, protocol = True, m.group(1)
            elif in_public_protocol and line.startswith("};"):
                in_public_protocol, protocol = False, None
            if TOP_PUBLIC_FN.match(line):
                where = "public fn"
            elif IMPL_PUBLIC_FN.match(line):
                where = "public method"
            elif in_public_protocol and PROTO_FN.match(line):
                where = f"protocol {protocol}"
            else:
                continue
            signature = joined_signature(lines, i)
            for name in sorted(signature_names(signature, aliases)):
                if name in private:
                    hits.append((name, private[name], where, path, i + 1))
    return private, public, hits


FIXTURE_FORCED = """\
public type Feed is protocol {
    fn open(&self) -> Int;
    fn tapped<B>(self, k: B) -> TappedFeed<Self, B> {
        TappedFeed { source: self, mark: k }
    }
};

type TappedFeed<I: Feed, B> is { source: I, mark: B };
"""

FIXTURE_CLEAN = """\
public type Feed is protocol {
    fn open(&self) -> Int;
};

type InternalOnly is { n: Int };

implement Feed for InternalOnly {
    fn open(&self) -> Int { self.n }
}

fn helper(x: &InternalOnly) -> Int { x.n }
"""


def self_test():
    hidden = "type Hidden is { n: Int };\n"
    event = "public type Event is { n: Int };\n"
    callback = "@sync_cleanup\ntype Handler is fn(&Event);\n"
    install = "public unsafe fn install(callback: Handler) {}\n"
    cases = [
        ("protocol default result", FIXTURE_FORCED, ["TappedFeed"]),
        ("private use", FIXTURE_CLEAN, []),
        ("inline constructor body", hidden + """\
public type Container<V> is { state: Hidden, values: List<V> };
implement<V> Container<V> {
    public fn new() -> Container<V> { Container { state: Hidden { n: 0 }, values: [] } }
}
""", []),
        ("private argument", hidden + "public fn accept(x: Hidden) {}", ["Hidden"]),
        ("split result", hidden + "public fn make() ->\n    Hidden { Hidden { n: 0 } }",
         ["Hidden"]),
        ("record result", hidden + "public fn make() -> { field: Hidden };", ["Hidden"]),
        ("refinement before body", hidden + "public fn make() -> Int { Hidden.valid(self) }\n{ 1 }",
         ["Hidden"]),
        ("checked input", event + callback + install, []),
        ("ordinary alias", event + "type Handler is fn(&Event);\n" + install, ["Handler"]),
        ("invalid marker", event + "@sync_cleanup\n" + callback + install, ["Handler"]),
        ("marker arguments", event + callback.replace("@sync_cleanup", "@sync_cleanup(1)") +
         install, ["Handler"]),
        ("ambiguous alias", event + callback + "type Handler is fn(&Event);\n" + install,
         ["Handler"]),
        ("non-callable alias", event + "@sync_cleanup\ntype Handler is Event;\n" + install,
         ["Handler"]),
        ("private callback argument",
         hidden + "@sync_cleanup\ntype Handler is fn(&Hidden);\n" + install, ["Hidden"]),
        ("private callback result",
         hidden + "@sync_cleanup type Handler is fn(Int) -> Hidden;\n" + install, ["Hidden"]),
        ("private input public elsewhere",
         "type LocalEvent is Int;\n@sync_cleanup type Handler is fn(&LocalEvent);\n" + install,
         ["Handler"]),
        ("wrapped input", event + callback + "public fn install(x: Maybe<Handler>) {}",
         ["Handler"]),
        ("same alias returned", event + callback +
         "public fn pass(x: Handler) ->\n    Handler { x }", ["Handler"]),
    ]
    ok = True
    with tempfile.TemporaryDirectory() as tmp:
        with open(os.path.join(tmp, "other.vr"), "w", encoding="utf-8") as fh:
            fh.write("public type LocalEvent is Int;\n")
        for label, source, expected in cases:
            with open(os.path.join(tmp, "fixture.vr"), "w", encoding="utf-8") as fh:
                fh.write(source)
            _, _, hits = census(tmp)
            actual = sorted(hit[0] for hit in hits)
            if actual != expected:
                print(f"  self-test FAIL: {label}: expected {expected}, got {actual}")
                ok = False
    if ok:
        print(f"  self-test ok: {len(cases)} public signature cases")
    return ok


def main(argv):
    if "--self-test" in argv:
        return 0 if self_test() else 1
    if not os.path.isdir(CORE):
        # ALWAYS fatal: `core/` is IN this repository. Its absence is a
        # broken checkout, never 'nothing to check', so there is no local
        # mode in which skipping is the right answer.
        print(f"private-types: core/ not found at {CORE} — the checkout is "
              f"broken; refusing to report OK.", file=sys.stderr)
        return 2
    private, public, hits = census(CORE)
    names = sorted({h[0] for h in hits})
    print(f"check-private-types-off-public-surface: {len(names)} private type(s) "
          f"named by a public signature (baseline {BASELINE}); "
          f"{len(private)} private and {len(public)} public declarations in core/")
    for name in names:
        _, (dpath, dline), where, upath, uline = next(h for h in hits if h[0] == name)
        rel_d = os.path.relpath(dpath, os.path.dirname(CORE))
        rel_u = os.path.relpath(upath, os.path.dirname(CORE))
        print(f"    {name:26s} declared {rel_d}:{dline}")
        print(f"    {'':26s} named by {where} at {rel_u}:{uline}")
    if "--check" in argv and len(names) > BASELINE:
        print(f"check-private-types-off-public-surface: FAIL — {len(names)} "
              f"exceeds {BASELINE}. Give the type `public`, or stop naming it "
              f"in a public signature; a type a caller receives is public API.")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
