#!/usr/bin/env python3
"""Fail when core/ calls a platform module for something that module lacks.

WHY THIS EXISTS
---------------
A call through a module path is not resolved by the compiler (T0806): a
missing leaf or a missing middle segment is accepted silently and evaluates
to `nil`, which satisfies whatever return type the caller declared.  The
platform layer is where that hurts most, because the arm that misses is the
one that does NOT run on the machine you are testing on.

Unlike the general case, the target here is unambiguous:

    sys.darwin.thread.park(...)   ->  core/sys/darwin/thread.vr

so this gate can ask the question the general one cannot — "does the module
the path NAMES actually provide this?" — without guessing across re-export
chains.  Where the path stops at a package (`super.darwin.exit`), the target
is that package's `mod.vr`. Direct re-exports can also name siblings
of a leaf module.

    public mount X.*;
    public mount .X.{ a, b as c };
    public mount super.X.a;

Check visibility at both the forwarding module and the call site. A name
in a mount list is insufficient evidence of a declaration.

WHAT IT FOUND WHEN IT LANDED (T0808, T0807)
-------------------------------------------
    core/sys/init.vr:353-354   super.darwin.write / super.darwin.exit
        The default panic handler. Neither name is among the 159 that
        core/sys/darwin/mod.vr re-exports, though both are declared in
        libsystem.vr. On macOS a panic therefore printed nothing and did
        not abort. The same file spells it correctly at line 613 —
        `sys.darwin.libsystem.exit(1)` — which is what makes the form so
        easy to get wrong.

    core/mem/heap.vr:1265       sys.linux.random.getrandom
        No such module. This is the seeding of the heap free-list pointer
        encoding keys, so the "random" keys stayed at their compile-time
        constants.

    core/sys/common.vr:1252     sys.windows.bcrypt.BCryptGenRandom
        Inside `random_bytes`, the library's one public randomness source.
        The same absent module as heap.vr:1281 — so on Windows the source
        and its most security-sensitive consumer fail together, and fixing
        the module fixes both.

    plus park / unpark / thread_yield / thread_join / get_errno /
    query_performance_counter_ns / flock / GetFileAttributesW /
    SetEndOfFile / GetCommandLineA, each called against a platform module
    that does not provide it.

Thirty-two in all, against 130 that resolve. Note what the ratio means: a
platform call in core/ has better than a one-in-five chance of naming
nothing, and none of them is a compile error.

A private `mount` is not a re-export — the grammar gives that role to
`public mount` alone — so `kernel32.Handle(...)` is counted as unresolved
even though kernel32.vr mounts `Handle` from ntdll for its own use. The
spelling that works from outside is `ntdll.Handle`.

WHAT IT DOES NOT CHECK
----------------------
Arity, which is equally unchecked through a module path (T0806) and equally
silent. A call with the right name and the wrong argument count passes this
gate and still returns nil.
"""

from __future__ import annotations

import re
import sys
from collections import defaultdict
from functools import cache
from pathlib import Path
from tempfile import TemporaryDirectory

REPO = Path(__file__).resolve().parents[2]
SYS = REPO / "core" / "sys"
CORE = REPO / "core"

# `sys.<plat>…`, `core.sys.<plat>…`, and — only from a file sitting directly
# in core/sys/ — `super.<plat>…`, where `super` is `core.sys`.
ABS_CALL = re.compile(
    r"\b(?:core\.sys|sys)\.(linux|darwin|windows|freebsd)"
    r"((?:\.[a-z_][a-z0-9_]*)*)\.([A-Za-z_][A-Za-z0-9_]*)\s*\("
)
SUPER_CALL = re.compile(
    r"\bsuper\.(linux|darwin|windows|freebsd)"
    r"((?:\.[a-z_][a-z0-9_]*)*)\.([A-Za-z_][A-Za-z0-9_]*)\s*\("
)

# A callable name is not always a `fn`: `kernel32.Handle(raw)` is a newtype
# constructor, and a scan that knows only functions reports nine of those as
# missing symbols.  Types and constants therefore count as provided names.
# grammar/verum.ebnf: visibility_restriction, extern_fn_decl, mount_tree.
NAME = r"[A-Za-z_]\w*"
PATH = rf"\.?{NAME}(?:\s*\.\s*{NAME})*"
ALIAS = rf"({NAME})(?:\s+as\s+({NAME}))?"
NON_CODE = re.compile(r'//[^\n]*|/\*.*?\*/|"(?:\\.|[^"\\])*"|' r"'(?:\\.|[^'\\])'", re.S)
PUBLIC = rf"(?P<public>pub(?:lic)?)(?:\s*\(\s*(?P<scope>cog|crate|super|in\s+{PATH})\s*\))?"
DECL = (
    r"(?:(?:(?:async|unsafe|pure|cofix)\s+)*fn\*?|type(?:\s+(?:affine|linear))?|const)"
    rf"\s+(?P<name>{NAME})"
)
MOUNT = rf"(?:mount|link)\s+(?P<source>{PATH})\s*\.\s*(?P<items>\*|\{{[^{{}}]*\}}|{ALIAS})\s*;"
ITEM = re.compile(
    r"(?P<extern>\bextern\s*\{)|(?P<brace>[{}])|"
    rf"\b(?:{PUBLIC}\s+)?(?:{DECL}|{MOUNT})"
)

# Track unresolved names, so a change of identity at a constant count also
# fails. The former write_stderr call now goes through core.io.stdio.eprint.
KNOWN: set[tuple[str, str, str]] = {
    ("windows", "mod", "GetCommandLineA"),  # core/sys/init.vr, T0824
}


def shown_path(path: Path) -> str:
    """Repo-relative when possible. The self-check runs this gate against a
    scratch tree outside the repo, and an unguarded relative_to turns a
    correct finding into a traceback."""
    try:
        return str(path.relative_to(REPO))
    except ValueError:
        return str(path)


@cache
def module_items(path: Path) -> list[re.Match]:
    """Collect module and extern items. An implementation method cannot
    satisfy a free-function call through a module path."""
    items = []
    depth = 0
    in_extern = False
    text = NON_CODE.sub(" ", path.read_text(errors="ignore"))
    for item in ITEM.finditer(text):
        if item["extern"] or item["brace"] == "{":
            if depth == 0:
                in_extern = bool(item["extern"])
            depth += 1
        elif item["brace"] == "}":
            depth -= 1
        elif depth == 0 or (depth == 1 and in_extern):
            items.append(item)
    return items


def module_path(path: Path) -> Path:
    return path.parent if path.name == "mod.vr" else path.with_suffix("")


def resolve_path(core: Path, owner: Path, spelling: str) -> Path:
    parts = re.sub(r"\s+", "", spelling).lstrip(".").split(".")
    if parts[0] in ("core", "cog", "crate"):
        return core.joinpath(*parts[1:])
    if parts[0] == "sys":
        return core.joinpath(*parts)
    if parts[0] == "super":
        return module_path(owner).parent.joinpath(*parts[1:])
    if parts[0] == "self":
        return module_path(owner).joinpath(*parts[1:])
    return owner.parent.joinpath(*parts)


def visible(item: re.Match, owner: Path, caller: Path, core: Path) -> bool:
    if caller == owner:
        return True
    if not item["public"]:
        return False
    scope = item["scope"]
    if scope is None or scope in ("cog", "crate"):
        return True  # Both files belong to the core cog.
    if scope == "super":
        return module_path(caller) == module_path(owner).parent
    subtree = resolve_path(core, owner, scope.split(None, 1)[1])
    return module_path(caller).is_relative_to(subtree)


def declared_in(path: Path, caller: Path, core: Path) -> set[str]:
    return {
        item["name"] for item in module_items(path)
        if item["name"] and visible(item, path, caller, core)
    }


def visible_through(path: Path, caller: Path, core: Path) -> set[str]:
    """Follow one direct forwarding hop, preserving the original scope."""
    names = declared_in(path, caller, core)
    for item in module_items(path):
        if not item["source"] or not item["public"] or not visible(item, path, caller, core):
            continue
        target = target_module(resolve_path(core, path, item["source"]))
        if target is None:
            continue
        available = declared_in(target, path, core) & declared_in(target, caller, core)
        body = item["items"]
        if body == "*":
            names.update(available)
            continue
        for member in body.strip("{}").split(","):
            match = re.fullmatch(ALIAS, member.strip())
            if match and match[1] in available:
                names.add(match[2] or match[1])
    return names


def target_module(base: Path) -> Path | None:
    for candidate in (base.with_suffix(".vr"), base / "mod.vr"):
        if candidate.is_file():
            return candidate
    return None


def scan(core: Path = CORE) -> tuple[dict, list, int]:
    module_items.cache_clear()
    sys_dir = core / "sys"
    missing: dict[tuple, list[str]] = defaultdict(list)
    no_module: list[tuple[str, str]] = []
    resolved = 0

    for path in sorted(core.rglob("*.vr")):
        text = path.read_text(errors="ignore")
        # `super` means `core.sys` only for a file directly in core/sys/.
        patterns = [ABS_CALL]
        if path.parent == sys_dir:
            patterns.append(SUPER_CALL)
        for lineno, line in enumerate(text.splitlines(), 1):
            if line.lstrip().startswith("//"):
                continue
            for pattern in patterns:
                for match in pattern.finditer(line):
                    platform, middle, leaf = match.group(1), match.group(2), match.group(3)
                    segments = [s for s in middle.strip(".").split(".") if s]
                    module = target_module(sys_dir.joinpath(platform, *segments))
                    rel = shown_path(path)
                    if module is None:
                        dotted = f"sys.{platform}{middle}"
                        no_module.append((f"{rel}:{lineno}", f"{dotted}.{leaf}"))
                        continue
                    if leaf in visible_through(module, path, core):
                        resolved += 1
                    else:
                        key = (platform, "/".join(segments) or "mod", leaf)
                        missing[key].append(f"{rel}:{lineno}")
    return missing, no_module, resolved


def compare(
    found: set[tuple[str, str, str]],
    roster: set[tuple[str, str, str]],
) -> tuple[list, list]:
    """Split the tree's unresolved set against the roster.

    Separated from `main` for one reason: it is the half a control can
    drive without a tree.  `scan()` needs a real `core/`, so a verdict
    computed inside `main` can only be exercised by building one — which
    is why the count ratchet this replaced was never tested at all."""
    return sorted(found - roster), sorted(roster - found)


def check_visibility() -> bool:
    """Run the same calls before and after removing their real providers."""
    with TemporaryDirectory(prefix="verum-platform-parity-") as tmp:
        core = Path(tmp) / "core"
        platform = core / "sys" / "darwin"
        platform.mkdir(parents=True)
        provider = platform / "backend.vr"
        provider.write_text("""
            extern "C" { public(in core.sys) fn lock_fd(); }
            pub(in core) fn size() {}
            public fn ticks() {}
            pub(super) fn parent_only() {}
        """)
        (platform / "clock.vr").write_text("""
            public mount super.backend.ticks;
            pub(in core.sys) mount super.backend.lock_fd as lock;
            mount super.backend.size;
        """)
        (platform / "types.vr").write_text("pub(cog) type Descriptor is (Int);")
        (platform / "mod.vr").write_text("""
            public mount .backend.{ticks as counter};
            public mount .types.*;
            fn call_parent_item() { sys.darwin.backend.parent_only(); }
        """)
        (core / "sys" / "client.vr").write_text("""
            fn use_backend() {
                super.darwin.backend.lock_fd();
                core.sys.darwin.clock.lock();
            }
        """)
        (core / "system.vr").write_text("""
            fn use_clock() {
                sys.darwin.backend.size();
                sys.darwin.clock.ticks();
                sys.darwin.counter();
                sys.darwin.Descriptor(3);
            }
        """)
        if scan(core) != ({}, [], 7):
            return False

        # A similar prefix (core.system) lies outside core.sys. A method
        # with the same spelling cannot supply a missing free function.
        provider.write_text("""
            extern "C" { fn lock_fd(); }
            pub(in core.sys) fn size() {}
            // public fn ticks() {}
            type Clock is ();
            implement Clock { public fn ticks(&self) {} }
            pub(super) fn parent_only() {}
        """)
        (platform / "peer.vr").write_text("""
            fn try_hidden_names() {
                sys.darwin.clock.size();
                sys.darwin.backend.parent_only();
                sys.darwin.clock.lock_fd();
            }
        """)
        missing, no_module, resolved = scan(core)
        expected = {
            ("darwin", "backend", "lock_fd"), ("darwin", "backend", "size"),
            ("darwin", "clock", "lock"), ("darwin", "clock", "ticks"),
            ("darwin", "clock", "size"), ("darwin", "backend", "parent_only"),
            ("darwin", "clock", "lock_fd"),
            ("darwin", "mod", "counter"),
        }
        return not no_module and resolved == 2 and set(missing) == expected


def self_test() -> int:
    """Keep the original large-module check alongside the scope controls."""
    probe = SYS / "darwin" / "libsystem.vr"
    if not probe.is_file():
        print("self-test: core/sys/darwin/libsystem.vr is missing", file=sys.stderr)
        return 1
    names = declared_in(probe, probe, CORE)
    if len(names) < 50:
        print(
            f"self-test: libsystem.vr yielded {len(names)} declarations — "
            "the extractor is broken, not the library",
            file=sys.stderr,
        )
        return 1
    if "arc4random_buf" not in names or "write" not in names:
        print("self-test: known libsystem symbols absent from the extraction", file=sys.stderr)
        return 1
    if not check_visibility():
        print("self-test: restricted declarations or re-exports misclassified", file=sys.stderr)
        return 1

    # THE SWAP, which is the shape the count ratchet could not report and
    # the reason this gate carries a roster.  Population size is 1 in both
    # polarities; the membership differs.  `BASELINE = 1` is satisfied by
    # both, and the old gate printed `[ok] … none new` over the second —
    # measured 2026-09-09 against a scratch tree, and "none new" was
    # false as written.
    before = {("windows", "thread", "thread_join")}
    after = {("windows", "thread", "absent_one")}
    appeared, disappeared = compare(after, before)
    if not appeared or not disappeared:
        print(
            "self-test: a swap of equal size reported nothing — the roster "
            "comparison has degenerated back into a count",
            file=sys.stderr,
        )
        return 1
    if compare(before, before) != ([], []):
        print("self-test: an unchanged population reported a difference", file=sys.stderr)
        return 1

    print(
        f"[ok] self-test: extractor sees {len(names)} declarations in "
        "libsystem.vr. Visibility, forwarding and roster controls passed"
    )
    return 0


def main() -> int:
    if "--self-test" in sys.argv:
        return self_test()

    missing, no_module, resolved = scan()
    appeared, disappeared = compare(set(missing.keys()), KNOWN)
    total = sum(len(v) for v in missing.values()) + len(no_module)
    bad = bool(appeared) or bool(disappeared) or bool(no_module)

    if "--list" in sys.argv or bad:
        stream = sys.stderr if bad else sys.stdout
        print(
            f"platform calls: {resolved} resolved, {total} unresolved "
            f"({len(KNOWN)} on the roster)",
            file=stream,
        )
        for (platform, module, leaf), sites in sorted(missing.items()):
            mark = "NEW " if (platform, module, leaf) in set(appeared) else "    "
            print(
                f"  {mark}core/sys/{platform}/{module}.vr does not provide `{leaf}`",
                file=stream,
            )
            for site in sites:
                print(f"          {site}", file=stream)
        for site, dotted in no_module:
            print(f"  NEW no such module: {dotted}\n          {site}", file=stream)

    if appeared or no_module:
        print(
            "\nCheck the module path, declaration, visibility and re-exports "
            "for each new unresolved call.",
            file=sys.stderr,
        )
        return 1
    if disappeared:
        print(
            "platform calls: the roster claims entries the tree no longer has —\n"
            + "".join(
                f"  core/sys/{platform}/{module}.vr `{leaf}`\n"
                for platform, module, leaf in disappeared
            )
            + "Remove them from KNOWN in this file; the population shrank and the\n"
            "roster has to say so by name, not by a smaller number.",
            file=sys.stderr,
        )
        return 1
    print(
        f"[ok] platform-call parity: {resolved} resolved, "
        f"{total} known-unresolved, roster exact"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
