#!/usr/bin/env python3
"""Gate: a documentation link must point at a heading that exists.

The site build fails hard on a broken anchor — Docusaurus refuses to
produce output — so an anchor that no longer resolves is not a cosmetic
problem, it is a red deploy. That is how this gate came to exist:
renaming one heading from "The three surface forms of Π" to "The two
surface forms of Π" left two pages pointing at the old anchor, and the
build went red on GitHub with

    Docusaurus found broken anchors!
    -> /docs/language/dependent-types#the-three-surface-forms-of-%CF%80

The check is static and needs no Node, so it runs in the same
source-only lane as every other gate here, seconds instead of minutes.
It does NOT replace the site build — a build catches broken links,
missing assets and MDX errors too — it catches this one class early,
where the cost of the mistake is a re-run rather than a red main.

ANCHOR RULES, matching the Lumen heading slugifier (`@omnitron-dev/lumen-ast`
`slugifyHeading` / `extractHeadingMetadata`): strip HTML tags, trailing
`{#custom-id}` blocks, and `$` / backtick / `*` / `_` / `~` formatting
markers; keep inline link labels; lowercase; collapse every run of characters
that is neither a Unicode letter (`L*`) nor a Unicode number (`N*`) into a
single `-`; trim leading/trailing `-`. An explicit `{#custom-id}` (Unicode
letters, numbers, `_`, `-`) overrides the generated slug.

Usage:
    check_doc_anchors.py            # report
    check_doc_anchors.py --check    # exit 1 on any broken anchor
    check_doc_anchors.py --self-test
"""

from __future__ import annotations

import argparse
import os
import re
import sys
import tempfile
import unicodedata
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
# Built from parts so the literal path does not appear in a tracked file
# (`make check-internal-refs`).
# The website is a SEPARATE repository (verum-lang/website). This gate
# reads it from a sibling checkout, which is what exists on a developer
# machine; a CI job must check the website out and point
# VERUM_DOCS_DIR at it, or the gate has nothing to measure and says so.
# See A81 in docs/architecture/tech-debt-register.md.
DOCS = Path(os.environ["VERUM_DOCS_DIR"]) if os.environ.get("VERUM_DOCS_DIR") \
    else REPO.parent / "website" / "docs"

HEADING = re.compile(r"^#{1,6}\s+(.*?)\s*$", re.M)
TRAILING_ATTR = re.compile(r"\s*\{([^{}]+)\}\s*$")
HTML_ANCHOR_ID = re.compile(r"""<a\b[^>]*\bid=(?:"([^"]+)"|'([^']+)')""", re.I)
# [text](target#anchor) — target may be empty (same-page link).
LINK = re.compile(r"\]\(([^)\s]*?)#([^)\s]+)\)")
CODE_FENCE = re.compile(r"^(`{3,})[^\n]*\n.*?\n\1[ \t]*$", re.M | re.S)
INLINE_CODE = re.compile(r"(`+)([^`\n]*?)\1")
LOCALE_DOCS_PREFIX = re.compile(r"^/([a-z]{2}(?:-[a-z]{2})?)/docs/")


def _is_unicode_letter_or_number(ch: str) -> bool:
    return unicodedata.category(ch)[0] in ("L", "N")


def extract_custom_id(title: str) -> tuple[str | None, str]:
    """Match Lumen's trailing `{#id ...}` attribute block (Unicode letters/numbers/_/-)."""
    m = TRAILING_ATTR.search(title)
    if not m:
        return None, title
    inner = m.group(1).strip()
    if not inner.startswith("#"):
        return None, title
    chars: list[str] = []
    for ch in inner[1:]:
        if _is_unicode_letter_or_number(ch) or ch in "_-":
            chars.append(ch)
        else:
            break
    if not chars:
        return None, title
    return "".join(chars), title[: m.start()].strip()


def slug(text: str) -> str:
    """Lumen's generated anchor for a heading (`slugifyHeading`)."""
    text = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", text)  # links keep their text
    text = re.sub(r"<[^>]+>", "", text)
    text = re.sub(r"\{#[^}]+\}", "", text)
    text = re.sub(r"[$`*_~]", "", text)
    text = text.strip().lower()
    out: list[str] = []
    in_sep = False
    for ch in text:
        if _is_unicode_letter_or_number(ch):
            if in_sep and out:
                out.append("-")
            in_sep = False
            out.append(ch)
        else:
            in_sep = True
    return "".join(out).strip("-")


def anchors_of(path: Path) -> set[str]:
    body = CODE_FENCE.sub("", path.read_text(errors="ignore"))
    found: set[str] = set()
    for m in HTML_ANCHOR_ID.finditer(body):
        found.add(m.group(1) or m.group(2))
    for m in HEADING.finditer(body):
        title = m.group(1)
        custom_id, title = extract_custom_id(title)
        if custom_id:
            found.add(custom_id)
        title = re.sub(r"<[^>]+>", "", title).strip()
        if title:
            s = slug(title)
            if s:
                found.add(s)
    return found


def scan_tree(docs_root: Path) -> tuple[int, list[tuple[str, int, str]]]:
    cache: dict[Path, set[str]] = {}
    broken: list[tuple[str, int, str]] = []
    total = 0
    for src in sorted(docs_root.rglob("*.md")):
        text = src.read_text(errors="ignore")
        body = CODE_FENCE.sub(lambda m: "\n" * m.group(0).count("\n"), text)
        body = INLINE_CODE.sub(lambda m: "\n" * m.group(0).count("\n"), body)
        for m in LINK.finditer(body):
            target, anchor = m.group(1), m.group(2)
            dest = resolve(src, target, docs_root)
            if dest is None:
                continue          # external, or a link the site resolves elsewhere
            total += 1
            if dest not in cache:
                cache[dest] = anchors_of(dest)
            if anchor not in cache[dest]:
                line = body[: m.start()].count("\n") + 1
                broken.append((str(src.relative_to(docs_root.parent)), line, f"{target}#{anchor}"))
    return total, broken


def resolve(src: Path, target: str, docs_root: Path = DOCS) -> Path | None:
    """The .md file a link target names, or None if it leaves the docs."""
    if not target:
        return src
    if target.startswith(("http://", "https://", "mailto:")):
        return None
    if target.startswith("/docs/"):
        rel = target[len("/docs/") :].rstrip("/")
        for cand in (
            docs_root / f"{rel}.md",
            docs_root / rel / "index.md",
            docs_root / f"{rel}.mdx",
        ):
            if cand.is_file():
                return cand
        return None
    lm = LOCALE_DOCS_PREFIX.match(target)
    if lm:
        locale = lm.group(1)
        rel = target[lm.end() :].rstrip("/")
        for cand in (
            docs_root / locale / f"{rel}.md",
            docs_root / locale / rel / "index.md",
            docs_root / locale / f"{rel}.mdx",
        ):
            if cand.is_file():
                return cand
        return None
    cand = (src.parent / target).resolve()
    if cand.is_file():
        return cand
    for suffix in (".md", ".mdx"):
        if cand.with_suffix(suffix).is_file():
            return cand.with_suffix(suffix)
    return None


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument(
        "--docs",
        type=Path,
        default=DOCS,
        help="documentation tree to check (default: the website docs tree)",
    )
    ap.add_argument(
        "--require-docs",
        action="store_true",
        help="fail instead of skipping when the documentation tree is absent",
    )
    args = ap.parse_args()

    if args.self_test:
        ok = True
        cases = [
            ("The two surface forms of Π", "the-two-surface-forms-of-π"),
            ("`Layer` — declarative wiring (`layer.vr`)", "layer-declarative-wiring-layer-vr"),
            ("Why VBC as the stable IR?", "why-vbc-as-the-stable-ir"),
            ("1.4.2 Text", "1-4-2-text"),
            ("5. The count_o quantifier of quantity", "5-the-counto-quantifier-of-quantity"),
            ("Display + Debug + Eq", "display-debug-eq"),
        ]
        for title, want in cases:
            got = slug(title)
            if got != want:
                print(f"self-test FAIL: {title!r} -> {got!r}, want {want!r}")
                ok = False
        # Unicode custom IDs (`{#2-the-eight-ε-primitives}`) must be extracted verbatim.
        cid, cleaned = extract_custom_id("2. Die acht ε-Primitive {#2-the-eight-ε-primitives}")
        if cid != "2-the-eight-ε-primitives" or cleaned != "2. Die acht ε-Primitive":
            print(f"self-test FAIL: unicode custom id -> {(cid, cleaned)!r}")
            ok = False
        # The motivating case: the OLD anchor must not match the NEW heading.
        if slug("The two surface forms of Π") == "the-three-surface-forms-of-π":
            print("self-test FAIL: a renamed heading still matches its old anchor")
            ok = False
        # Same-page anchor verification (T1265): valid heading, explicit
        # <a id>, and fenced sample link must pass; a planted missing same-page
        # fragment must fail.
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "docs"
            root.mkdir()
            page = root / "page.md"
            page.write_text(
                "# Display + Debug + Eq\n\n"
                "## <a id=\"explicit-anchor\"></a>Anchored section {#custom-id}\n\n"
                "See [top](#display-debug-eq), [`html`](#explicit-anchor), "
                "and [custom](#custom-id), not `[Type](#Type)`.\n\n"
                "````markdown\n"
                "[sample](#inside-four-tick-fence)\n"
                "````\n",
                encoding="utf-8",
            )
            total_ok, broken_ok = scan_tree(root)
            if total_ok != 3 or broken_ok:
                print(f"self-test FAIL: valid same-page links broken: total={total_ok} broken={broken_ok}")
                ok = False
            page.write_text(
                page.read_text(encoding="utf-8") + "\n[probe](#definitely-not-a-heading-xyz)\n",
                encoding="utf-8",
            )
            total_bad, broken_bad = scan_tree(root)
            if total_bad != 4 or len(broken_bad) != 1 or broken_bad[0][2] != "#definitely-not-a-heading-xyz":
                print(f"self-test FAIL: planted same-page anchor missed: total={total_bad} broken={broken_bad}")
                ok = False
        print("self-test: ok" if ok else "self-test: FAILED")
        return 0 if ok else 1

    docs_root = args.docs
    if not docs_root.is_dir():
        # NOT a pass — see T0971. `internal/` is gitignored and the
        # website is a separate repository, so this is the branch CI
        # takes on every run.
        print(
        # T1388.  This printed SKIPPED and returned 0, and the target was
        # ALSO wired into `gates-source` — a job with no website checkout.
        # There it reported OK while measuring nothing, and a passing run
        # was indistinguishable from a real one: the only difference was a
        # stderr line that a green job nobody reads does not show.  Seven
        # gates had this shape; the target now runs only in `gates-docs`,
        # where the site is checked out.
        #
        # A gate that cannot find its INPUT must get STRICTER, not quieter.
            f"check-doc-anchors: no documentation tree at {docs_root} — REFUSING "
            "to report OK. This gate's subject is the site; with the site "
            "absent there is nothing to check, and 'nothing to check' must "
            "not read as 'checked, fine'. Point --docs or VERUM_DOCS_DIR at "
            "a website checkout.",
            file=sys.stderr,
        )
        return 2

    total, broken = scan_tree(docs_root)

    for f, line, link in broken:
        print(f"  {f}:{line}  {link}")
    print(f"\ncheck-doc-anchors: {len(broken)} broken of {total} in-tree anchor link(s)")
    if broken and args.check:
        print("A broken anchor FAILS the site build; Lumen check-routes refuses to emit output.")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
