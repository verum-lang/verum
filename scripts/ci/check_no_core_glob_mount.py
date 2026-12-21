#!/usr/bin/env python3
"""Source gate: forbid active `mount core.*;` / `public mount core.*;` in `core/`.

Guards against re-introducing whole-cog glob mounts inside the standard library
(T0828). Comments (`// ...` and nested `/* ... */`) and string literals are
stripped before matching so documentation mentions remain allowed.
"""

from __future__ import annotations

import argparse
import pathlib
import re
import sys
import tempfile

GLOB_MOUNT_RE = re.compile(
    r"(?m)^\s*(?:public(?:\([^)]*\))?\s+)?mount\s+core\s*\.\s*\*\s*;"
)


def strip_comments_and_strings(source: str) -> str:
    """Return `source` with Verum comments and string literals replaced by spaces,
    preserving line breaks so reported line numbers stay exact."""
    out: list[str] = []
    i = 0
    n = len(source)
    block_depth = 0
    in_line_comment = False
    in_string = False

    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""

        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue

        if block_depth > 0:
            if ch == "/" and nxt == "*":
                block_depth += 1
                out.extend([" ", " "])
                i += 2
            elif ch == "*" and nxt == "/":
                block_depth -= 1
                out.extend([" ", " "])
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                out.extend([" ", "\n" if nxt == "\n" else " "])
                i += 2
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        if ch == "/" and nxt == "/":
            in_line_comment = True
            out.extend([" ", " "])
            i += 2
        elif ch == "/" and nxt == "*":
            block_depth = 1
            out.extend([" ", " "])
            i += 2
        elif ch == '"':
            in_string = True
            out.append(" ")
            i += 1
        else:
            out.append(ch)
            i += 1

    return "".join(out)


def find_violations_in_text(source: str) -> list[tuple[int, str]]:
    cleaned = strip_comments_and_strings(source)
    raw_lines = source.splitlines()
    hits: list[tuple[int, str]] = []
    for match in GLOB_MOUNT_RE.finditer(cleaned):
        line_no = cleaned.count("\n", 0, match.start()) + 1
        snippet = raw_lines[line_no - 1].strip() if line_no - 1 < len(raw_lines) else ""
        hits.append((line_no, snippet))
    return hits


def scan_root(root: pathlib.Path) -> list[tuple[pathlib.Path, int, str]]:
    violations: list[tuple[pathlib.Path, int, str]] = []
    for path in sorted(root.rglob("*.vr")):
        text = path.read_text(encoding="utf-8")
        for line_no, snippet in find_violations_in_text(text):
            violations.append((path, line_no, snippet))
    return violations


def run_self_test() -> None:
    clean_sample = """
    // mount core.*; in a line comment is allowed
    /* mount core.*;
       /* nested public mount core.*; */
    */
    fn doc() -> Text { "mount core.*;" }
    mount core.base.maybe.{Maybe};
    """
    assert find_violations_in_text(clean_sample) == [], "comments/strings must not trigger"

    bad_samples = [
        "mount core.*;\nfn f() {}\n",
        "  public mount core.*;\n",
        "public(cog) mount core.*;\n",
    ]
    for sample in bad_samples:
        hits = find_violations_in_text(sample)
        assert len(hits) == 1, f"expected violation for {sample!r}, got {hits!r}"

    with tempfile.TemporaryDirectory() as tmp:
        root = pathlib.Path(tmp)
        (root / "ok.vr").write_text(clean_sample, encoding="utf-8")
        (root / "bad.vr").write_text("fn x() {}\nmount core.*;\n", encoding="utf-8")
        found = scan_root(root)
        assert len(found) == 1 and found[0][0].name == "bad.vr" and found[0][1] == 2, found

    print("[ok] check_no_core_glob_mount self-test passed")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true", help="Run built-in unit self-tests")
    parser.add_argument("--check", action="store_true", help="Scan core/ for active `mount core.*;`")
    parser.add_argument("--root", type=pathlib.Path, default=pathlib.Path("core"))
    args = parser.parse_args()

    if not args.self_test and not args.check:
        args.check = True

    if args.self_test:
        run_self_test()

    if args.check:
        if not args.root.is_dir():
            print(f"error: stdlib directory not found: {args.root}", file=sys.stderr)
            return 2
        violations = scan_root(args.root)
        if violations:
            for path, line_no, snippet in violations:
                print(f"{path}:{line_no}: forbidden whole-cog glob mount: {snippet}", file=sys.stderr)
            print(f"check-no-core-glob-mount: FAILED ({len(violations)} violation(s))", file=sys.stderr)
            return 1
        print(f"check-no-core-glob-mount: OK (0 active `mount core.*;` in {args.root})")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
