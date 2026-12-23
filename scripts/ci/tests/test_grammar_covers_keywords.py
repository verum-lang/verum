"""Source-only regressions for the lexer-to-grammar and keyword reference gate."""

import contextlib
import importlib.util
import io
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

spec = importlib.util.spec_from_file_location(
    "gate", Path(__file__).parents[1] / "check_grammar_covers_keywords.py"
)
gate = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gate)

SCANNER = """
fn lookup_keyword_tag(word: &str) -> Option<KeywordTag> {
    match word.len() {
        3 => match word {
            "cog" => Some(KeywordTag::Cog),
            "Err" => Some(KeywordTag::Err),
            _ => None,
        },
        5 => match word {
            // "other" => Some(KeywordTag::Cog),
            "crate" => Some(KeywordTag::Cog),
            _ => None,
        },
        _ => None,
    }
}
fn keyword_from_tag(tag: KeywordTag) -> TokenKind {
    match tag {
        KeywordTag::Cog => TokenKind::Cog,
        KeywordTag::Err => TokenKind::Err,
    }
}
fn punctuation() {
    match word { "<->" => Some(PunctTag::Iff), _ => None }
}
"""
GRAMMAR = "words = 'cog' | 'crate' | 'Err' ;"
DOCS = "Use cog (alias `crate`).\n```\nErr\n```"


class KeywordCoverage(unittest.TestCase):
    def test_live_scanner(self):
        # A synthetic table alone stayed green after the lexer was replaced.
        actual = gate.keywords(gate.LEXER.read_text(encoding="utf-8"))
        self.assertTrue({"fn", "let", "is", "Some", "cog", "crate"} <= actual)

    def test_aliases_and_case(self):
        self.assertEqual(gate.keywords(SCANNER), {"cog", "crate", "Err"})

    def test_reject_extraction_drift(self):
        for broken in [
            '#[token("cog")]',
            SCANNER.replace('3 => match', '4 => match'),
            SCANNER.replace('"crate" =>', '"crate" | "alias" =>'),
            SCANNER.replace('KeywordTag::Err => TokenKind::Err,', ''),
            SCANNER.replace('"Err" => Some(KeywordTag::Err),', ''),
        ]:
            with self.subTest(scanner=broken), self.assertRaises(ValueError):
                gate.keywords(broken)

    def check(self, grammar=GRAMMAR, docs=DOCS, scanner=SCANNER, request_docs=True):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lexer, ebnf, page = root / "scanner.rs", root / "verum.ebnf", root / "keywords.md"
            lexer.write_text(scanner, encoding="utf-8")
            ebnf.write_text(grammar, encoding="utf-8")
            args = ["--check"]
            if request_docs:
                args.extend(["--docs", str(page)])
            if docs is not None:
                page.write_text(docs, encoding="utf-8")
            output = io.StringIO()
            with patch.multiple(gate, LEXER=lexer, EBNF=ebnf), \
                    contextlib.redirect_stdout(output), contextlib.redirect_stderr(output):
                status = gate.main(args)
            return status, output.getvalue()

    def test_both_targets_and_empty_dispatch(self):
        status, output = self.check()
        self.assertEqual(status, 0, output)
        self.assertEqual(output.count("0 of 3"), 2)
        empty = SCANNER.replace('"Err" => Some(KeywordTag::Err),', '').replace(
            '"cog" => Some(KeywordTag::Cog),', ''
        ).replace('"crate" => Some(KeywordTag::Cog),', '')
        status, output = self.check(scanner=empty)
        self.assertEqual(status, 1)
        self.assertIn("no keywords", output)

    def test_comments_cannot_supply_a_missing_terminal(self):
        grammar = "words = 'cog' | 'crate' | 'err' ; (* outer (* note *) 'Err' *)"
        status, output = self.check(grammar=grammar)
        self.assertEqual(status, 1)
        self.assertIn("  Err\n", output)
        self.assertIn("1 of 3", output)
        self.assertIn("0 of 3", output)

    def test_docs_require_whole_case_sensitive_spellings(self):
        status, output = self.check(docs="cog crates err")
        self.assertEqual(status, 1)
        self.assertIn("0 of 3", output)
        self.assertIn("check-keywords-documented: 2 of 3", output)

    def test_docs_are_optional_only_when_not_requested(self):
        self.assertEqual(self.check(docs=None, request_docs=False)[0], 0)
        status, output = self.check(docs=None)
        self.assertEqual(status, 1)
        self.assertIn("--docs", output)


if __name__ == "__main__":
    unittest.main()
