#!/usr/bin/env python3
"""Check every spelling recognized by the lexer against grammar/verum.ebnf.

The scanner maps words to KeywordTag and then to TokenKind. Count spellings
before that conversion so aliases such as cog and crate are both checked.
Grammar coverage requires a quoted terminal outside EBNF comments. The
optional keyword reference must name the word in prose or code. Both checks
are case sensitive. Contextual identifiers can also appear in the grammar,
so coverage only runs from the lexer to the reference.

Usage:
    check_grammar_covers_keywords.py                     # report
    check_grammar_covers_keywords.py --check [--docs FILE]
    check_grammar_covers_keywords.py --self-test
"""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
LEXER = REPO / "crates" / "verum_lexer" / "src" / "scanner.rs"
EBNF = REPO / "grammar" / "verum.ebnf"
WORD = r"[A-Za-z_][A-Za-z_0-9]*"


def match_body(scanner: str, function: str, selector: str) -> str:
    """Read one top-level scanner table, excluding unrelated Rust matches."""
    bodies = re.findall(rf"^fn {function}\b[^{{]*\{{(.*?)^\}}", scanner, re.M | re.S)
    if len(bodies) != 1:
        raise ValueError(f"expected one {function} definition, found {len(bodies)}")
    body = re.sub(r"//[^\n]*|/\*.*?\*/", " ", bodies[0], flags=re.S)
    table = re.fullmatch(rf"\s*match\s+{re.escape(selector)}\s*\{{(.*)\}}\s*", body, re.S)
    if not table:
        raise ValueError(f"unrecognized {function} dispatch")
    return table[1]


def keywords(scanner: str) -> set[str]:
    """Account for every arm, including aliases sharing an existing tag."""
    lookup = match_body(scanner, "lookup_keyword_tag", "word.len()")
    conversion = match_body(scanner, "keyword_from_tag", "tag")
    bucket = re.compile(r"(\d+)\s*=>\s*match\s+word\s*\{([^{}]*)\}\s*,?")
    arm = re.compile(rf'"({WORD})"\s*=>\s*Some\(KeywordTag::({WORD})\)\s*,')
    fallback = r"\s*_\s*=>\s*None\s*,?\s*"
    if not re.fullmatch(fallback, bucket.sub("", lookup)):
        raise ValueError("unrecognized length dispatch in lookup_keyword_tag")
    spellings: dict[str, str] = {}
    for length, body in bucket.findall(lookup):
        if not re.fullmatch(fallback, arm.sub("", body)):
            raise ValueError(f"unrecognized keyword arm in length {length}")
        for word, tag in arm.findall(body):
            if len(word) != int(length) or word in spellings:
                raise ValueError(f"unreachable or duplicate keyword {word!r}")
            spellings[word] = tag
    if not spellings:
        raise ValueError("no keywords extracted from lookup_keyword_tag")

    # This second table is an independent check on the spelling extraction.
    dispatch = re.compile(rf"KeywordTag::({WORD})\s*=>\s*TokenKind::{WORD}\s*,?")
    if dispatch.sub("", conversion).strip():
        raise ValueError("unrecognized arm in keyword_from_tag")
    unmatched = set(dispatch.findall(conversion)) ^ set(spellings.values())
    if unmatched:
        raise ValueError(f"scanner tables disagree on KeywordTag variants {sorted(unmatched)}")
    return set(spellings)


def terminals(grammar: str) -> set[str]:
    # Quoted punctuation can contain a comment delimiter. Comments can nest.
    words = set()
    depth = 0
    for token in re.findall(r"\(\*|\*\)|'(?:\\.|[^'\\\n])*'", grammar):
        if token == "(*":
            depth += 1
        elif token == "*)":
            if depth == 0:
                raise ValueError("unmatched EBNF comment terminator")
            depth -= 1
        elif depth == 0 and re.fullmatch(WORD, token[1:-1]):
            words.add(token[1:-1])
    if depth or not words:
        raise ValueError("unclosed EBNF comment or no word terminals")
    return words


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--docs", type=Path, help="also require every keyword on this page")
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args(argv)

    if args.self_test:
        import unittest

        tests = unittest.defaultTestLoader.discover(
            str(Path(__file__).parent / "tests"), pattern="test_grammar_covers_keywords.py"
        )
        result = unittest.TextTestRunner().run(tests)
        return 0 if result.testsRun and result.wasSuccessful() else 1

    try:
        kws = keywords(LEXER.read_text(encoding="utf-8"))
        terms = terminals(EBNF.read_text(encoding="utf-8"))
    except (OSError, ValueError) as error:
        print(f"check-grammar-covers-keywords: {error}", file=sys.stderr)
        return 1

    missing = sorted(kws - terms)
    for word in missing:
        print(f"  {word}")
    print(
        f"check-grammar-covers-keywords: {len(missing)} of {len(kws)} lexer "
        "keywords are absent from grammar/verum.ebnf"
    )

    doc_missing: list[str] = []
    if args.docs is not None:
        try:
            docs = args.docs.read_text(encoding="utf-8")
        except (OSError, ValueError) as error:
            print(f"check-keywords-documented: --docs {args.docs}: {error}", file=sys.stderr)
            return 1
        words = set(re.findall(rf"\b{WORD}\b", docs))
        doc_missing = sorted(kws - words)
        for word in doc_missing:
            print(f"  {word}  — not named on {args.docs.name}")
        print(
            f"check-keywords-documented: {len(doc_missing)} of {len(kws)} "
            f"lexer keywords are not named on {args.docs.name}"
        )

    return 1 if args.check and (missing or doc_missing) else 0


if __name__ == "__main__":
    sys.exit(main())
