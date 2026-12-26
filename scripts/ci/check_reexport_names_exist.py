#!/usr/bin/env python3
"""Gate: a `public mount .sub.{A, B, C};` may not name something `sub` does not declare.

A RE-EXPORT OF A NON-EXISTENT NAME IS SILENT AT THE PRODUCING END.
Nothing refuses `core/sys/mod.vr`; the failure surfaces only in whatever
mounts the umbrella, as `cannot find MemoryOrdering in module core.sys`,
and it surfaces there for every consumer at once. Measured 2026-09-12:
`core/sys/mod.vr` re-exported `MemoryOrdering` while `core/sys/common.vr`
declares `SysMemoryOrdering` — one word, and it took all 17 tests in
`core-tests/sys/mod/unit_test.vr` with it (A135).

Scope: file-relative re-exports only (`public mount .leaf.{…}`), because
those name a sibling file whose declarations this script can read without
resolving the module graph. That is also where the defect lives: the
umbrella pattern is what makes the producing end silent.

The declaration forms are taken from the grammar's own modifier list
rather than guessed — `public pure fn`, `public unsafe fn` and
`public async fn` are all real, and a first version of this scan that
knew only `public fn` reported four false positives in one file.
"""
from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]

# Strict zero-tolerance gate (T1298): every file-relative `public mount .leaf.{…}`
# name across `core/**/mod.vr` must resolve to a real declaration or re-export in
# `leaf`. Previously held at BASELINE=178 (120 residual findings) solely because
# `DECL` missed Verum grammar forms (`type affine`/`linear`/`resource`, `fn*`,
# `static mut`, `axiom`/`theorem`/`lemma`/`corollary`, `context protocol`) and
# single-item `public mount .sub.Name;` re-exports.
BASELINE = 0
CORE = ROOT / "core"

# `public mount .leaf.{A, B as C, D};` — possibly spanning many lines.
#
# THE LEADING DOT IS OPTIONAL IN PRACTICE and a first version of this scan
# required it. `core/sys/windows/mod.vr:408` writes `public mount thread.{…}`
# with no dot, re-exporting eight names — `Mutex`, `Once`, `RwLock` … — that
# `windows/thread.vr` does not declare (it declares `WindowsMutex`,
# `WindowsOnce`, …). The gate reported zero findings in that file, which is
# the shape of a detector that has measured nothing.
#
# A dotless path that is NOT a sibling (`core.base.protocols`) simply fails
# to resolve to a file below and is skipped, so accepting both spellings
# cannot widen the gate beyond file-relative re-exports.
REEXPORT = re.compile(
    r"public\s+mount\s+\.?([A-Za-z_][A-Za-z0-9_.]*)\.\{(.*?)\}\s*;", re.S
)

# Everything that can introduce a name. `pure`, `unsafe`, `async`, `meta`,
# `extern`, `inline`, `const`, `cofix` may appear between `public` and the
# keyword; `type` may carry `affine`/`linear`/`resource`; `fn` may carry `*`
# for generators (`fn*`); `static` may carry `mut`; `context` may carry
# `protocol`; verification items use `axiom`/`theorem`/`lemma`/`corollary`/`definition`.
MODIFIERS = r"(?:pub|public)\s+(?:(?:pure|unsafe|async|meta|extern|inline|const|cofix)\s+)*"
DECL = re.compile(
    MODIFIERS
    + r"(?:type(?:\s+(?:affine|linear|resource))?|fn\*?|const|static\s+mut|static|module|context(?:\s+protocol)?|protocol|axiom|theorem|lemma|corollary|definition)\s+([A-Za-z_][A-Za-z0-9_]*)",
)
# A re-export inside the LEAF counts as a declaration for our purposes:
# the name is reachable through it (both `{A, B as C}` groups and single-item
# `public mount path.Name [as Alias];` forms).
LEAF_REEXPORT = re.compile(r"public\s+mount\s+[^;{]*\{(.*?)\}\s*;", re.S)
LEAF_SINGLE_REEXPORT = re.compile(
    r"public\s+mount\s+[A-Za-z0-9_.]+\.([A-Za-z_][A-Za-z0-9_]*)(?:\s+as\s+([A-Za-z_][A-Za-z0-9_]*))?\s*;"
)

# A VARIANT IS A DECLARED NAME. `type Maybe<T> is None | Some(T);` makes
# `None` and `Some` re-exportable, and `core/base/mod.vr` re-exports both.
# A first version of this scan knew only the type's own name and reported
# 541 findings, nearly all of them variants — the kind of number that is
# "красивее или дико больше ожидаемого" and means the instrument is wrong.
TYPE_BODY = re.compile(
    MODIFIERS + r"type(?:\s+(?:affine|linear|resource))?\s+[A-Za-z_][A-Za-z0-9_]*\s*(?:<[^>]*>)?\s+is\b(.*?);",
    re.S,
)
VARIANT_NAME = re.compile(r"\b([A-Z][A-Za-z0-9_]*)\s*(?:\{|\(|\||$)", re.M)


def strip_comments(text: str) -> str:
    """A name inside a COMMENT is not a re-exported item.

    The brace body of a `public mount` routinely carries `// …` notes, and
    reading them as items produced findings whose "name" was a sentence.
    """
    out = []
    for line in text.split("\n"):
        idx = line.find("//")
        out.append(line if idx < 0 else line[:idx])
    return "\n".join(out)


def declared_names(path: Path) -> set[str]:
    if not path.is_file():
        return set()
    text = strip_comments(path.read_text(encoding="utf-8", errors="replace"))
    names = {m.group(1) for m in DECL.finditer(text)}
    for m in TYPE_BODY.finditer(text):
        body = m.group(1)
        # Only a SUM type's body carries variants; a record body is `{ … }`
        # whose field names are lowercase and never match the regex anyway.
        for v in VARIANT_NAME.finditer(body):
            names.add(v.group(1))
    for m in LEAF_REEXPORT.finditer(text):
        for raw in m.group(1).split(","):
            item = raw.strip()
            if not item:
                continue
            if " as " in item:
                item = item.split(" as ")[-1].strip()
            if item:
                names.add(item)
    for m in LEAF_SINGLE_REEXPORT.finditer(text):
        names.add(m.group(2) or m.group(1))
    return names


def leaf_sources(mod_file: Path, leaf: str) -> list[Path]:
    """`.a.b` names `a/b.vr` or `a/b/mod.vr` relative to the mod file."""
    rel = leaf.replace(".", "/")
    base = mod_file.parent
    return [base / f"{rel}.vr", base / rel / "mod.vr"]


def main() -> int:
    findings: list[str] = []
    checked = 0
    for mod_file in sorted(CORE.rglob("mod.vr")):
        text = strip_comments(
            mod_file.read_text(encoding="utf-8", errors="replace")
        )
        for m in REEXPORT.finditer(text):
            leaf, body = m.group(1), m.group(2)
            sources = leaf_sources(mod_file, leaf)
            if not any(p.is_file() for p in sources):
                continue  # not a file-relative leaf we can read
            declared: set[str] = set()
            for p in sources:
                declared |= declared_names(p)
            if not declared:
                continue
            line_no = text.count("\n", 0, m.start()) + 1
            for raw in body.split(","):
                item = raw.strip()
                if not item:
                    continue
                source_name = item.split(" as ")[0].strip()
                if not source_name or not source_name[0].isalpha():
                    continue
                checked += 1
                if source_name not in declared:
                    findings.append(
                        f"{mod_file.relative_to(ROOT)}:{line_no}: "
                        f"`public mount .{leaf}.{{…}}` re-exports `{source_name}`, "
                        f"which `{leaf}` does not declare"
                    )
    if len(findings) > BASELINE:
        print(f"check-reexport-names: {len(findings)} finding(s), baseline {BASELINE}:\n")
        for f in findings:
            print(f"  {f}")
        print(
            "\nA re-exported name that the source module does not declare is "
            "silent here and fails at EVERY consumer of the umbrella."
        )
        return 1
    if findings:
        print(
            f"check-reexport-names: {len(findings)} finding(s), baseline {BASELINE} "
            f"— at or under baseline, not failing. Lower BASELINE as they are fixed; "
            f"{checked} re-exported name(s) checked."
        )
        return 0
    print(f"check-reexport-names: OK — {checked} re-exported name(s) all declared")
    return 0


def selftest() -> int:
    import tempfile

    with tempfile.TemporaryDirectory() as td:
        root = Path(td)
        (root / "leaf.vr").write_text(
            "\n".join(
                [
                    "public type affine Owned<T> is { ptr: Int };",
                    "public static mut GLOBAL_COUNTER: Int = 0;",
                    "public async fn* stream_items() -> Int { 1 }",
                    "public axiom extensionality();",
                    "public theorem soundness_ok() {}",
                    "public mount .inner.InnerType;",
                    "public mount .inner.Raw as AliasedType;",
                    "public type Sum is VariantA | VariantB(Int);",
                ]
            ),
            encoding="utf-8",
        )
        decls = declared_names(root / "leaf.vr")
        expected = {
            "Owned",
            "GLOBAL_COUNTER",
            "stream_items",
            "extensionality",
            "soundness_ok",
            "InnerType",
            "AliasedType",
            "Sum",
            "VariantA",
            "VariantB",
        }
        missing = expected - decls
        if missing:
            print(f"SELFTEST FAIL: valid declarations missed: {sorted(missing)}")
            return 1
        if "NonExistentGhostSymbol" in decls:
            print("SELFTEST FAIL: negative control falsely declared")
            return 1
    print("check-reexport-names selftest: OK (all valid grammar forms recognized; ghost symbol rejected)")
    return 0


if __name__ == "__main__":
    if "--selftest" in sys.argv[1:]:
        sys.exit(selftest())
    sys.exit(main())
