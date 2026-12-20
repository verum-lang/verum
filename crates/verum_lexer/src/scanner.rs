//! Native hand-written Verum lexical scanner (T5646).
//!
//! Zero external lexer dependencies, iterative O(1) stack usage across both
//! optimized and unoptimized (`opt-level = 0`) debug builds, and exact
//! token/span semantics per `grammar/verum.ebnf`.
//!
//! Architecture:
//! - `Scanner` holds only `(source, token_start, pos)` (24 bytes, `Clone`).
//! - `skip_trivia` is a flat iterative byte loop over whitespace, `//` line
//!   comments, and arbitrarily nested `/* ... */` block comments.
//! - Keywords (117 spellings -> 116 variants) and punctuation (56 tokens) use
//!   1-byte `#[repr(u8)]` tags converted via direct sret construction so
//!   unoptimized debug builds never materialize N x 64-byte `TokenKind`
//!   temporaries on the stack.
//! - All Unicode 16.0 tables live in `static` `.rodata` (`unicode_tables.rs`).

use std::ops::Range;

use verum_common::{Maybe, Text};

use crate::token::{
    FloatLiteral, IntegerLiteral, InterpolatedStringLiteral, TaggedLiteralData,
    TaggedLiteralDelimiter, TokenKind, unescape_string,
};
use crate::unicode_tables::{is_ident_continue, is_ident_start, is_word_char};

/// Hand-written zero-copy scanner over a Verum source slice.
#[derive(Clone)]
pub struct Scanner<'source> {
    source: &'source str,
    token_start: usize,
    pos: usize,
}

impl<'source> Scanner<'source> {
    /// Create a new scanner positioned at byte 0 of `source`.
    #[inline]
    pub fn new(source: &'source str) -> Self {
        Self {
            source,
            token_start: 0,
            pos: 0,
        }
    }

    /// Byte span of the most recently scanned token (or `len..len` at EOF).
    #[inline]
    pub fn span(&self) -> Range<usize> {
        self.token_start..self.pos
    }

    /// Source slice of the most recently scanned token.
    #[inline]
    pub fn slice(&self) -> &'source str {
        &self.source[self.token_start..self.pos]
    }

    /// Unscanned source text starting at the current cursor.
    #[inline]
    pub fn remainder(&self) -> &'source str {
        &self.source[self.pos..]
    }

    /// Complete underlying source text.
    #[inline]
    pub fn source(&self) -> &'source str {
        self.source
    }

    /// Skip whitespace (`[ \t\r\n]+`), line comments (`//[^\n]*`), and nested
    /// block comments (`/* ... */`) iteratively with O(1) stack space.
    #[inline(never)]
    fn skip_trivia(&mut self) {
        let bytes = self.source.as_bytes();
        let len = bytes.len();
        let mut i = self.pos;

        loop {
            while i < len && matches!(bytes[i], b' ' | b'\t' | b'\r' | b'\n') {
                i += 1;
            }
            if i + 1 < len && bytes[i] == b'/' {
                match bytes[i + 1] {
                    b'/' => {
                        i += 2;
                        while i < len && bytes[i] != b'\n' {
                            i += 1;
                        }
                        continue;
                    }
                    b'*' => {
                        i += 2;
                        let mut depth = 1usize;
                        while i < len && depth > 0 {
                            if i + 1 < len {
                                match (bytes[i], bytes[i + 1]) {
                                    (b'/', b'*') => {
                                        depth += 1;
                                        i += 2;
                                    }
                                    (b'*', b'/') => {
                                        depth -= 1;
                                        i += 2;
                                    }
                                    _ => i += 1,
                                }
                            } else {
                                i += 1;
                            }
                        }
                        continue;
                    }
                    _ => {}
                }
            }
            break;
        }

        self.pos = i;
    }

    #[inline(never)]
    fn scan_token(&mut self) -> Result<TokenKind, ()> {
        let bytes = self.source.as_bytes();
        let b = bytes[self.pos];
        match b {
            b'a'..=b'z' | b'A'..=b'Z' | b'_' => self.scan_ascii_ident(),
            b'0'..=b'9' => self.scan_number(),
            b'"' => self.scan_double_quote(),
            b'\'' => self.scan_single_quote(),
            b'#' => self.scan_hash(),
            b'!' | b'$' | b'%' | b'&' | b'(' | b')' | b'*' | b'+' | b',' | b'-' | b'.'
            | b'/' | b':' | b';' | b'<' | b'=' | b'>' | b'?' | b'@' | b'[' | b']' | b'^'
            | b'{' | b'|' | b'}' | b'~' => Ok(punct_from_tag(self.scan_punct_tag())),
            0x80..=0xFF => self.scan_unicode_start(),
            _ => {
                self.pos += 1;
                Err(())
            }
        }
    }

    /// Scan 1-, 2-, or 3-byte punctuation using longest-match, returning a
    /// 1-byte tag to keep unoptimized stack frames minimal.
    #[inline(never)]
    fn scan_punct_tag(&mut self) -> PunctTag {
        let bytes = self.source.as_bytes();
        let len = bytes.len();
        let p = self.pos;
        let b0 = bytes[p];
        let b1 = if p + 1 < len { bytes[p + 1] } else { 0 };
        let b2 = if p + 2 < len { bytes[p + 2] } else { 0 };

        let (tag, advance) = match b0 {
            b'(' => (PunctTag::LParen, 1),
            b')' => (PunctTag::RParen, 1),
            b'[' => (PunctTag::LBracket, 1),
            b']' => (PunctTag::RBracket, 1),
            b'{' => (PunctTag::LBrace, 1),
            b'}' => (PunctTag::RBrace, 1),
            b',' => (PunctTag::Comma, 1),
            b';' => (PunctTag::Semicolon, 1),
            b'@' => (PunctTag::At, 1),
            b'$' => (PunctTag::Dollar, 1),
            b'~' => (PunctTag::Tilde, 1),
            b'+' => {
                if b1 == b'=' {
                    (PunctTag::PlusEq, 2)
                } else {
                    (PunctTag::Plus, 1)
                }
            }
            b'-' => match b1 {
                b'=' => (PunctTag::MinusEq, 2),
                b'>' => (PunctTag::RArrow, 2),
                _ => (PunctTag::Minus, 1),
            },
            b'*' => match b1 {
                b'*' => (PunctTag::StarStar, 2),
                b'=' => (PunctTag::StarEq, 2),
                _ => (PunctTag::Star, 1),
            },
            b'/' => {
                if b1 == b'=' {
                    (PunctTag::SlashEq, 2)
                } else {
                    (PunctTag::Slash, 1)
                }
            }
            b'%' => {
                if b1 == b'=' {
                    (PunctTag::PercentEq, 2)
                } else {
                    (PunctTag::Percent, 1)
                }
            }
            b'!' => {
                if b1 == b'=' {
                    (PunctTag::BangEq, 2)
                } else {
                    (PunctTag::Bang, 1)
                }
            }
            b'=' => match b1 {
                b'=' => (PunctTag::EqEq, 2),
                b'>' => (PunctTag::FatArrow, 2),
                _ => (PunctTag::Eq, 1),
            },
            b'&' => match b1 {
                b'&' => (PunctTag::AmpersandAmpersand, 2),
                b'=' => (PunctTag::AmpersandEq, 2),
                _ => (PunctTag::Ampersand, 1),
            },
            b'|' => match b1 {
                b'|' => (PunctTag::PipePipe, 2),
                b'=' => (PunctTag::PipeEq, 2),
                b'>' => (PunctTag::PipeGt, 2),
                _ => (PunctTag::Pipe, 1),
            },
            b'^' => {
                if b1 == b'=' {
                    (PunctTag::CaretEq, 2)
                } else {
                    (PunctTag::Caret, 1)
                }
            }
            b':' => {
                if b1 == b':' {
                    (PunctTag::ColonColon, 2)
                } else {
                    (PunctTag::Colon, 1)
                }
            }
            b'.' => {
                if b1 == b'.' {
                    match b2 {
                        b'.' => (PunctTag::DotDotDot, 3),
                        b'=' => (PunctTag::DotDotEq, 3),
                        _ => (PunctTag::DotDot, 2),
                    }
                } else {
                    (PunctTag::Dot, 1)
                }
            }
            b'<' => match b1 {
                b'-' if b2 == b'>' => (PunctTag::Iff, 3),
                b'<' => {
                    if b2 == b'=' {
                        (PunctTag::LtLtEq, 3)
                    } else {
                        (PunctTag::LtLt, 2)
                    }
                }
                b'=' => (PunctTag::LtEq, 2),
                _ => (PunctTag::Lt, 1),
            },
            b'>' => match b1 {
                b'>' => {
                    if b2 == b'=' {
                        (PunctTag::GtGtEq, 3)
                    } else {
                        (PunctTag::GtGt, 2)
                    }
                }
                b'=' => (PunctTag::GtEq, 2),
                _ => (PunctTag::Gt, 1),
            },
            b'?' => match b1 {
                b'.' => (PunctTag::QuestionDot, 2),
                b'?' => (PunctTag::QuestionQuestion, 2),
                _ => (PunctTag::Question, 1),
            },
            _ => unreachable!("scan_punct_tag called on non-punctuation byte"),
        };

        self.pos = p + advance;
        tag
    }

    /// Scan `#RRGGBB`, `#RRGGBBAA`, or `#`.
    #[inline(never)]
    fn scan_hash(&mut self) -> Result<TokenKind, ()> {
        let bytes = self.source.as_bytes();
        let p = self.pos;
        let rem = bytes.len() - p;
        if rem >= 7
            && bytes[p + 1].is_ascii_hexdigit()
            && bytes[p + 2].is_ascii_hexdigit()
            && bytes[p + 3].is_ascii_hexdigit()
            && bytes[p + 4].is_ascii_hexdigit()
            && bytes[p + 5].is_ascii_hexdigit()
            && bytes[p + 6].is_ascii_hexdigit()
        {
            let hex_len = if rem >= 9
                && bytes[p + 7].is_ascii_hexdigit()
                && bytes[p + 8].is_ascii_hexdigit()
            {
                8
            } else {
                6
            };
            self.pos = p + 1 + hex_len;
            return Ok(TokenKind::HexColor(Text::from(
                &self.source[p + 1..self.pos],
            )));
        }
        self.pos = p + 1;
        Ok(TokenKind::Hash)
    }

    /// Scan ASCII identifier start, keyword, or identifier-prefixed literal.
    #[inline(never)]
    fn scan_ascii_ident(&mut self) -> Result<TokenKind, ()> {
        let bytes = self.source.as_bytes();
        let len = bytes.len();
        let start = self.pos;
        let mut i = start + 1;
        while i < len && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
            i += 1;
        }
        if i < len && bytes[i] >= 0x80 {
            i = self.scan_unicode_ident_tail(i);
        }
        self.finish_ident(start, i)
    }

    /// Scan non-ASCII UTF-8 start: either Unicode identifier or 1-char error.
    #[inline(never)]
    fn scan_unicode_start(&mut self) -> Result<TokenKind, ()> {
        let start = self.pos;
        let ch = self.source[start..]
            .chars()
            .next()
            .expect("non-empty UTF-8 slice");
        if !is_ident_start(ch) {
            self.pos = start + ch.len_utf8();
            return Err(());
        }
        let end = self.scan_unicode_ident_tail(start + ch.len_utf8());
        self.finish_ident(start, end)
    }

    #[inline(never)]
    fn scan_unicode_ident_tail(&self, mut i: usize) -> usize {
        let bytes = self.source.as_bytes();
        let len = bytes.len();
        while i < len {
            let b = bytes[i];
            if b < 0x80 {
                if b.is_ascii_alphanumeric() || b == b'_' {
                    i += 1;
                } else {
                    break;
                }
            } else {
                let ch = self.source[i..].chars().next().expect("valid UTF-8");
                if is_ident_continue(ch) {
                    i += ch.len_utf8();
                } else {
                    break;
                }
            }
        }
        i
    }

    #[inline]
    fn finish_ident(&mut self, start: usize, end: usize) -> Result<TokenKind, ()> {
        let bytes = self.source.as_bytes();
        if end < bytes.len() && matches!(bytes[end], b'"' | b'\'' | b'#') {
            if let Some(res) = self.scan_ident_prefixed(start, end) {
                return res;
            }
        }
        self.pos = end;
        let word = &self.source[start..end];
        if let Some(tag) = lookup_keyword_tag(word) {
            Ok(keyword_from_tag(tag))
        } else {
            Ok(TokenKind::Ident(Text::from(word)))
        }
    }

    /// Handle literals that start with an identifier followed by `"`, `'`, or `#`:
    /// - `b'...'`, `b"..."`
    /// - `f"..."`, `f"""..."""` (and `sh`/`rx`/`sql`/`html`/`uri`/`url`/`json`/`xml`/`yaml`/`gql`)
    /// - `r#"..."#` .. `r####"..."####` (note `r#"""` is multiline tagged literal)
    /// - `contract#"..."`, `contract#"""..."""`, `contract#r#"..."#`
    /// - `<ident>#"..."`, `<ident>#"""..."""`, `<ident>#(...)`, `<ident>#[...]`, `<ident>#{...}`
    ///
    /// Returns `None` when the following characters do not form a prefixed
    /// literal and scanning should fall back to the keyword/identifier.
    #[inline(never)]
    fn scan_ident_prefixed(
        &mut self,
        start: usize,
        end: usize,
    ) -> Option<Result<TokenKind, ()>> {
        let bytes = self.source.as_bytes();
        let len = bytes.len();
        let word = &self.source[start..end];
        let next = bytes[end];

        if next == b'\'' {
            if word == "b" {
                return self.try_scan_byte_char(end);
            }
            return None;
        }

        if next == b'"' {
            if word == "b" {
                return self.try_scan_byte_string(end);
            }
            if is_interpolated_prefix(word) {
                return Some(self.scan_interpolated_from_quote(word, end));
            }
            return None;
        }

        // next == b'#'
        let after_hash = end + 1;
        if after_hash >= len {
            return None;
        }

        // Raw strings: r#{1,4}" (prio 100), EXCEPT `r#"""` where `TaggedLiteral`
        // multiline (`r#"""`, len 5) strictly beats `r#"` (len 3) by longest-match.
        if word == "r" {
            let mut hashes = 1usize;
            while end + hashes < len && bytes[end + hashes] == b'#' && hashes < 5 {
                hashes += 1;
            }
            if (1..=4).contains(&hashes) && end + hashes < len && bytes[end + hashes] == b'"' {
                let quote_pos = end + hashes;
                let is_single_hash_triple = hashes == 1
                    && quote_pos + 2 < len
                    && bytes[quote_pos + 1] == b'"'
                    && bytes[quote_pos + 2] == b'"';
                if !is_single_hash_triple {
                    return Some(self.scan_raw_string(quote_pos + 1, hashes));
                }
            }
        }

        // Contract literal compiler intrinsic: `contract#"""`, `contract#r#"`, `contract#"`
        if word == "contract" {
            if after_hash + 2 < len
                && bytes[after_hash] == b'"'
                && bytes[after_hash + 1] == b'"'
                && bytes[after_hash + 2] == b'"'
            {
                let opener_end = after_hash + 3;
                return Some(self.scan_contract_multiline(opener_end));
            }
            if after_hash + 2 < len
                && bytes[after_hash] == b'r'
                && bytes[after_hash + 1] == b'#'
                && bytes[after_hash + 2] == b'"'
            {
                let opener_end = after_hash + 3;
                return Some(self.scan_contract_raw(opener_end));
            }
            if bytes[after_hash] == b'"' {
                let opener_end = after_hash + 1;
                return Some(self.scan_contract_plain(opener_end));
            }
            // Fall through to composite tagged literals (`contract#(...)`, etc.)
        }

        // Tagged literals (multiline, plain, or flat composite `()`, `[]`, `{}`).
        match bytes[after_hash] {
            b'"' => {
                if after_hash + 2 < len
                    && bytes[after_hash + 1] == b'"'
                    && bytes[after_hash + 2] == b'"'
                {
                    let opener_end = after_hash + 3;
                    Some(self.scan_tagged_multiline(word, opener_end))
                } else {
                    let opener_end = after_hash + 1;
                    Some(self.scan_tagged_plain(word, opener_end))
                }
            }
            b'(' => self.try_scan_composite(word, after_hash + 1, b')', TaggedLiteralDelimiter::Paren),
            b'[' => {
                self.try_scan_composite(word, after_hash + 1, b']', TaggedLiteralDelimiter::Bracket)
            }
            b'{' => self.try_scan_composite(word, after_hash + 1, b'}', TaggedLiteralDelimiter::Brace),
            _ => None,
        }
    }

    #[inline(never)]
    fn try_scan_byte_char(&mut self, quote_pos: usize) -> Option<Result<TokenKind, ()>> {
        let bytes = self.source.as_bytes();
        let len = bytes.len();
        let i = quote_pos + 1;
        if i >= len {
            return None;
        }
        if bytes[i] == b'\\' {
            if i + 1 >= len {
                return None;
            }
            let esc = bytes[i + 1];
            if esc == b'x' {
                if i + 4 < len
                    && bytes[i + 2].is_ascii_hexdigit()
                    && bytes[i + 3].is_ascii_hexdigit()
                    && bytes[i + 4] == b'\''
                {
                    let byte = (hex_val(bytes[i + 2]) << 4) | hex_val(bytes[i + 3]);
                    self.pos = i + 5;
                    return Some(Ok(TokenKind::ByteChar(byte)));
                }
                return None;
            }
            if let Some(byte) = simple_escape_byte(esc) {
                if i + 2 < len && bytes[i + 2] == b'\'' {
                    self.pos = i + 3;
                    return Some(Ok(TokenKind::ByteChar(byte)));
                }
            }
            return None;
        }
        if bytes[i] == b'\'' {
            return None;
        }
        let ch = self.source[i..].chars().next()?;
        let close = i + ch.len_utf8();
        if close < len && bytes[close] == b'\'' {
            self.pos = close + 1;
            if ch.is_ascii() {
                Some(Ok(TokenKind::ByteChar(ch as u8)))
            } else {
                Some(Err(()))
            }
        } else {
            None
        }
    }

    #[inline(never)]
    fn try_scan_byte_string(&mut self, quote_pos: usize) -> Option<Result<TokenKind, ()>> {
        let bytes = self.source.as_bytes();
        let len = bytes.len();
        let mut i = quote_pos + 1;
        let mut out = Vec::new();
        let mut has_non_ascii = false;

        while i < len {
            let b = bytes[i];
            if b == b'"' {
                self.pos = i + 1;
                return if has_non_ascii {
                    Some(Err(()))
                } else {
                    Some(Ok(TokenKind::ByteString(out)))
                };
            }
            if b == b'\\' {
                if i + 1 >= len {
                    return None;
                }
                let esc = bytes[i + 1];
                if esc == b'x' {
                    if i + 3 < len
                        && bytes[i + 2].is_ascii_hexdigit()
                        && bytes[i + 3].is_ascii_hexdigit()
                    {
                        out.push((hex_val(bytes[i + 2]) << 4) | hex_val(bytes[i + 3]));
                        i += 4;
                    } else {
                        return None;
                    }
                } else if let Some(val) = simple_escape_byte(esc) {
                    out.push(val);
                    i += 2;
                } else {
                    return None;
                }
            } else if b < 0x80 {
                out.push(b);
                i += 1;
            } else {
                // Non-ASCII UTF-8 char matches `[^"\\]` in regex, then callback
                // rejects it with Err(()) spanning the whole `b"..."`.
                has_non_ascii = true;
                let ch = self.source[i..].chars().next()?;
                i += ch.len_utf8();
            }
        }
        None
    }

    #[inline(never)]
    fn scan_double_quote(&mut self) -> Result<TokenKind, ()> {
        let bytes = self.source.as_bytes();
        let p = self.pos;
        if p + 2 < bytes.len() && bytes[p + 1] == b'"' && bytes[p + 2] == b'"' {
            self.pos = p + 3;
            let remainder = &self.source[self.pos..];
            if let Some((content_end, consumed)) = find_closing_triple_quote(remainder) {
                let text = Text::from(&remainder[..content_end]);
                self.pos += consumed;
                return Ok(TokenKind::Text(text));
            }
            return Err(());
        }

        // Plain string: `"..."` with strict escape validation.
        self.pos = p + 1;
        let remainder = &self.source[self.pos..];
        let rem_bytes = remainder.as_bytes();
        let mut i = 0usize;
        let mut has_escape = false;

        while i < rem_bytes.len() {
            match rem_bytes[i] {
                b'"' => {
                    let content = &remainder[..i];
                    self.pos += i + 1;
                    let text = if has_escape {
                        unescape_string(content)
                    } else {
                        Text::from(content)
                    };
                    return Ok(TokenKind::Text(text));
                }
                b'\\' => {
                    has_escape = true;
                    i += 1;
                    if i >= rem_bytes.len() {
                        return Err(());
                    }
                    match rem_bytes[i] {
                        b'x' => {
                            if i + 3 <= rem_bytes.len()
                                && rem_bytes[i + 1].is_ascii_hexdigit()
                                && rem_bytes[i + 2].is_ascii_hexdigit()
                            {
                                i += 3;
                            } else {
                                return Err(());
                            }
                        }
                        b'u' => {
                            i += 1;
                            if i >= rem_bytes.len() || rem_bytes[i] != b'{' {
                                return Err(());
                            }
                            i += 1;
                            let hex_start = i;
                            let mut code: u32 = 0;
                            while i < rem_bytes.len() && rem_bytes[i].is_ascii_hexdigit() {
                                if i - hex_start < 6 {
                                    code = (code << 4) | u32::from(hex_val(rem_bytes[i]));
                                }
                                i += 1;
                            }
                            let hex_len = i - hex_start;
                            if hex_len == 0 || hex_len > 6 {
                                return Err(());
                            }
                            if i >= rem_bytes.len() || rem_bytes[i] != b'}' {
                                return Err(());
                            }
                            if code > 0x10FFFF {
                                return Err(());
                            }
                            i += 1;
                        }
                        b'n' | b'r' | b't' | b'0' | b'a' | b'b' | b'f' | b'v' | b'\\'
                        | b'"' | b'\'' | b'\n' | b' ' | b'\t' => {
                            i += 1;
                        }
                        b'\r' => {
                            i += 1;
                            if i < rem_bytes.len() && rem_bytes[i] == b'\n' {
                                i += 1;
                            }
                        }
                        _ => return Err(()),
                    }
                }
                _ => i += 1,
            }
        }

        Err(())
    }

    #[inline(never)]
    fn scan_raw_string(&mut self, opener_end: usize, hash_count: usize) -> Result<TokenKind, ()> {
        self.pos = opener_end;
        let remainder = &self.source[opener_end..];
        let bytes = remainder.as_bytes();
        let len = bytes.len();
        let mut i = 0usize;

        while i + hash_count < len {
            if bytes[i] == b'"' {
                let mut matched = true;
                for h in 1..=hash_count {
                    if bytes[i + h] != b'#' {
                        matched = false;
                        break;
                    }
                }
                if matched {
                    let content = Text::from(&remainder[..i]);
                    self.pos = opener_end + i + 1 + hash_count;
                    return Ok(TokenKind::Text(content));
                }
            }
            i += 1;
        }
        Err(())
    }

    #[inline(never)]
    fn scan_interpolated_from_quote(
        &mut self,
        prefix_str: &str,
        quote_pos: usize,
    ) -> Result<TokenKind, ()> {
        let bytes = self.source.as_bytes();
        if quote_pos + 2 < bytes.len()
            && bytes[quote_pos + 1] == b'"'
            && bytes[quote_pos + 2] == b'"'
        {
            let opener_end = quote_pos + 3;
            self.pos = opener_end;
            return self.scan_interpolated_multiline(prefix_str, opener_end);
        }

        let opener_end = quote_pos + 1;
        self.pos = opener_end;
        let remainder = &self.source[opener_end..];
        let rem_bytes = remainder.as_bytes();
        let mut i = 0usize;
        let mut brace_depth = 0usize;

        while i < rem_bytes.len() {
            match rem_bytes[i] {
                b'"' => {
                    if brace_depth == 0 {
                        let content = Text::from(&remainder[..i]);
                        self.pos = opener_end + i + 1;
                        return Ok(TokenKind::InterpolatedString(InterpolatedStringLiteral {
                            prefix: Text::from(prefix_str),
                            content,
                            raw: false,
                        }));
                    } else {
                        i += 1;
                        while i < rem_bytes.len() {
                            match rem_bytes[i] {
                                b'"' => {
                                    i += 1;
                                    break;
                                }
                                b'\\' => i += 2,
                                _ => i += 1,
                            }
                        }
                        continue;
                    }
                }
                b'{' => {
                    if i + 1 < rem_bytes.len() && rem_bytes[i + 1] == b'{' {
                        i += 2;
                    } else {
                        brace_depth += 1;
                        i += 1;
                    }
                }
                b'}' => {
                    if i + 1 < rem_bytes.len() && rem_bytes[i + 1] == b'}' && brace_depth == 0 {
                        i += 2;
                    } else if brace_depth > 0 {
                        brace_depth -= 1;
                        i += 1;
                    } else {
                        i += 1;
                    }
                }
                b'\\' => {
                    i += 1;
                    if i >= rem_bytes.len() {
                        return Err(());
                    }
                    match rem_bytes[i] {
                        b'x' => {
                            if i + 3 <= rem_bytes.len()
                                && rem_bytes[i + 1].is_ascii_hexdigit()
                                && rem_bytes[i + 2].is_ascii_hexdigit()
                            {
                                i += 3;
                            } else {
                                i += 1;
                            }
                        }
                        b'u' => {
                            i += 1;
                            if i < rem_bytes.len() && rem_bytes[i] == b'{' {
                                i += 1;
                                while i < rem_bytes.len() && rem_bytes[i] != b'}' {
                                    i += 1;
                                }
                                if i < rem_bytes.len() {
                                    i += 1;
                                }
                            }
                        }
                        _ => i += 1,
                    }
                }
                b'\'' if brace_depth > 0 => {
                    i += 1;
                    while i < rem_bytes.len() {
                        match rem_bytes[i] {
                            b'\'' => {
                                i += 1;
                                break;
                            }
                            b'\\' => i += 2,
                            _ => i += 1,
                        }
                    }
                }
                _ => i += 1,
            }
        }
        Err(())
    }

    #[inline(never)]
    fn scan_interpolated_multiline(
        &mut self,
        prefix_str: &str,
        opener_end: usize,
    ) -> Result<TokenKind, ()> {
        let remainder = &self.source[opener_end..];
        let rem_bytes = remainder.as_bytes();
        let mut i = 0usize;
        let mut brace_depth = 0usize;

        while i < rem_bytes.len() {
            if brace_depth == 0 && rem_bytes[i] == b'"' {
                let start = i;
                while i < rem_bytes.len() && rem_bytes[i] == b'"' {
                    i += 1;
                }
                let count = i - start;
                if count >= 3 {
                    let literal_quotes = count - 3;
                    let content = Text::from(&remainder[..start + literal_quotes]);
                    self.pos = opener_end + i;
                    return Ok(TokenKind::InterpolatedString(InterpolatedStringLiteral {
                        prefix: Text::from(prefix_str),
                        content,
                        raw: true,
                    }));
                }
                continue;
            }

            match rem_bytes[i] {
                b'"' => {
                    if brace_depth > 0 {
                        i += 1;
                        while i < rem_bytes.len() {
                            match rem_bytes[i] {
                                b'"' => {
                                    i += 1;
                                    break;
                                }
                                b'\\' => i += 2,
                                _ => i += 1,
                            }
                        }
                        continue;
                    } else {
                        i += 1;
                    }
                }
                b'{' => {
                    if i + 1 < rem_bytes.len() && rem_bytes[i + 1] == b'{' {
                        i += 2;
                    } else {
                        brace_depth += 1;
                        i += 1;
                    }
                }
                b'}' => {
                    if i + 1 < rem_bytes.len() && rem_bytes[i + 1] == b'}' && brace_depth == 0 {
                        i += 2;
                    } else if brace_depth > 0 {
                        brace_depth -= 1;
                        i += 1;
                    } else {
                        i += 1;
                    }
                }
                b'\\' => i += 2,
                b'\'' if brace_depth > 0 => {
                    i += 1;
                    while i < rem_bytes.len() {
                        match rem_bytes[i] {
                            b'\'' => {
                                i += 1;
                                break;
                            }
                            b'\\' => i += 2,
                            _ => i += 1,
                        }
                    }
                }
                _ => i += 1,
            }
        }
        Err(())
    }

    #[inline(never)]
    fn scan_contract_multiline(&mut self, opener_end: usize) -> Result<TokenKind, ()> {
        self.pos = opener_end;
        let remainder = &self.source[opener_end..];
        if let Some((content_end, consumed)) = find_closing_triple_quote(remainder) {
            let content = Text::from(&remainder[..content_end]);
            self.pos = opener_end + consumed;
            Ok(TokenKind::ContractLiteral(content))
        } else {
            Err(())
        }
    }

    #[inline(never)]
    fn scan_contract_raw(&mut self, opener_end: usize) -> Result<TokenKind, ()> {
        self.pos = opener_end;
        let remainder = &self.source[opener_end..];
        let bytes = remainder.as_bytes();
        let mut i = 0usize;
        while i + 1 < bytes.len() {
            if bytes[i] == b'"' && bytes[i + 1] == b'#' {
                let content = Text::from(&remainder[..i]);
                self.pos = opener_end + i + 2;
                return Ok(TokenKind::ContractLiteral(content));
            }
            i += 1;
        }
        Err(())
    }

    #[inline(never)]
    fn scan_contract_plain(&mut self, opener_end: usize) -> Result<TokenKind, ()> {
        self.pos = opener_end;
        if let Some((content, consumed)) = scan_lenient_quoted_body(&self.source[opener_end..]) {
            self.pos = opener_end + consumed;
            Ok(TokenKind::ContractLiteral(content))
        } else {
            Err(())
        }
    }

    #[inline(never)]
    fn scan_tagged_multiline(&mut self, tag: &str, opener_end: usize) -> Result<TokenKind, ()> {
        self.pos = opener_end;
        let remainder = &self.source[opener_end..];
        if let Some((content_end, consumed)) = find_closing_triple_quote(remainder) {
            let content = Text::from(&remainder[..content_end]);
            self.pos = opener_end + consumed;
            Ok(TokenKind::TaggedLiteral(TaggedLiteralData {
                tag: Text::from(tag),
                content,
                delimiter: TaggedLiteralDelimiter::TripleQuote,
            }))
        } else {
            Err(())
        }
    }

    #[inline(never)]
    fn scan_tagged_plain(&mut self, tag: &str, opener_end: usize) -> Result<TokenKind, ()> {
        self.pos = opener_end;
        if let Some((content, consumed)) = scan_lenient_quoted_body(&self.source[opener_end..]) {
            self.pos = opener_end + consumed;
            Ok(TokenKind::TaggedLiteral(TaggedLiteralData {
                tag: Text::from(tag),
                content,
                delimiter: TaggedLiteralDelimiter::Quote,
            }))
        } else {
            Err(())
        }
    }

    #[inline(never)]
    fn try_scan_composite(
        &mut self,
        tag: &str,
        body_start: usize,
        closing: u8,
        delimiter: TaggedLiteralDelimiter,
    ) -> Option<Result<TokenKind, ()>> {
        let bytes = self.source.as_bytes();
        let mut i = body_start;
        while i < bytes.len() {
            if bytes[i] == closing {
                let content = Text::from(&self.source[body_start..i]);
                self.pos = i + 1;
                return Some(Ok(TokenKind::TaggedLiteral(TaggedLiteralData {
                    tag: Text::from(tag),
                    content,
                    delimiter,
                })));
            }
            i += 1;
        }
        None
    }

    /// Scan character literal, lifetime, or multi-char/multi-escape error
    /// using exact longest-match with priority tie-breaking
    /// (`Char 110 > Lifetime 100 > MultiChar/MultiEsc 50`).
    #[inline(never)]
    fn scan_single_quote(&mut self) -> Result<TokenKind, ()> {
        let bytes = self.source.as_bytes();
        let len = bytes.len();
        let start = self.pos;
        let i = start + 1;
        if i >= len {
            self.pos = start + 1;
            return Err(());
        }

        // Candidate 1: Char literal (prio 110)
        // Result: Option<(end, Option<char>)> where inner None means regex matched
        // `\u{...}` with invalid Unicode scalar (e.g. surrogate) -> Err spanning full match.
        let mut char_cand: Option<(usize, Option<char>)> = None;
        if bytes[i] == b'\\' {
            if i + 1 < len {
                let esc = bytes[i + 1];
                if esc == b'x' {
                    if i + 4 < len
                        && bytes[i + 2].is_ascii_hexdigit()
                        && bytes[i + 3].is_ascii_hexdigit()
                        && bytes[i + 4] == b'\''
                    {
                        let val = (hex_val(bytes[i + 2]) << 4) | hex_val(bytes[i + 3]);
                        char_cand = Some((i + 5, Some(val as char)));
                    }
                } else if esc == b'u' {
                    if i + 2 < len && bytes[i + 2] == b'{' {
                        let hex_start = i + 3;
                        let mut k = hex_start;
                        let mut code: u32 = 0;
                        while k < len && bytes[k].is_ascii_hexdigit() {
                            if k - hex_start < 6 {
                                code = (code << 4) | u32::from(hex_val(bytes[k]));
                            }
                            k += 1;
                        }
                        let hex_len = k - hex_start;
                        if (1..=6).contains(&hex_len)
                            && k + 1 < len
                            && bytes[k] == b'}'
                            && bytes[k + 1] == b'\''
                        {
                            char_cand = Some((k + 2, char::from_u32(code)));
                        }
                    }
                } else if let Some(ch) = simple_escape_char(esc) {
                    if i + 2 < len && bytes[i + 2] == b'\'' {
                        char_cand = Some((i + 3, Some(ch)));
                    }
                }
            }
        } else if bytes[i] != b'\'' {
            let ch = self.source[i..].chars().next().expect("valid UTF-8");
            let close = i + ch.len_utf8();
            if close < len && bytes[close] == b'\'' {
                char_cand = Some((close + 1, Some(ch)));
            }
        }

        // Candidate 2: Lifetime `'ident` (prio 100)
        let mut lifetime_end: Option<usize> = None;
        {
            let first = self.source[i..].chars().next().expect("valid UTF-8");
            if is_ident_start(first) {
                let mut k = i + first.len_utf8();
                while k < len {
                    let b = bytes[k];
                    if b < 0x80 {
                        if b.is_ascii_alphanumeric() || b == b'_' {
                            k += 1;
                        } else {
                            break;
                        }
                    } else {
                        let c = self.source[k..].chars().next().expect("valid UTF-8");
                        if is_ident_continue(c) {
                            k += c.len_utf8();
                        } else {
                            break;
                        }
                    }
                }
                lifetime_end = Some(k);
            }
        }

        // Candidate 3: Multi-char error `'[^'\\][\w]+'?'` (prio 50)
        let mut multichar_end: Option<usize> = None;
        if bytes[i] != b'\'' && bytes[i] != b'\\' {
            let first = self.source[i..].chars().next().expect("valid UTF-8");
            let w_start = i + first.len_utf8();
            let mut k = w_start;
            while k < len {
                let b = bytes[k];
                if b < 0x80 {
                    if b.is_ascii_alphanumeric() || b == b'_' {
                        k += 1;
                    } else {
                        break;
                    }
                } else {
                    let c = self.source[k..].chars().next().expect("valid UTF-8");
                    if is_word_char(c) {
                        k += c.len_utf8();
                    } else {
                        break;
                    }
                }
            }
            if k > w_start {
                if k < len && bytes[k] == b'\'' {
                    k += 1;
                }
                multichar_end = Some(k);
            }
        }

        // Candidate 4: Multi-escape error `'\\[nrt0abfv\\'"]\\[nrt0abfv\\'"]+'?'` (prio 50)
        let mut multiesc_end: Option<usize> = None;
        if bytes[i] == b'\\' {
            let mut k = i;
            let mut count = 0usize;
            while k + 1 < len && bytes[k] == b'\\' && simple_escape_byte(bytes[k + 1]).is_some() {
                k += 2;
                count += 1;
            }
            if count >= 2 {
                if k < len && bytes[k] == b'\'' {
                    k += 1;
                }
                multiesc_end = Some(k);
            }
        }

        // Select longest match; break ties by priority (Char 110 > Lifetime 100 > Error 50).
        #[derive(Clone, Copy)]
        enum QuoteWin {
            None,
            Char(Option<char>),
            Lifetime,
            Error,
        }
        let mut best_end = 0usize;
        let mut best_prio = 0u8;
        let mut win = QuoteWin::None;

        let mut consider = |end: usize, prio: u8, kind: QuoteWin| {
            if end > best_end || (end == best_end && prio > best_prio) {
                best_end = end;
                best_prio = prio;
                win = kind;
            }
        };

        if let Some((end, ch_opt)) = char_cand {
            consider(end, 110, QuoteWin::Char(ch_opt));
        }
        if let Some(end) = lifetime_end {
            consider(end, 100, QuoteWin::Lifetime);
        }
        if let Some(end) = multichar_end {
            consider(end, 50, QuoteWin::Error);
        }
        if let Some(end) = multiesc_end {
            consider(end, 50, QuoteWin::Error);
        }

        match win {
            QuoteWin::Char(Some(ch)) => {
                self.pos = best_end;
                Ok(TokenKind::Char(ch))
            }
            QuoteWin::Char(None) | QuoteWin::Error => {
                self.pos = best_end;
                Err(())
            }
            QuoteWin::Lifetime => {
                self.pos = best_end;
                Ok(TokenKind::Lifetime(Text::from(
                    &self.source[start + 1..best_end],
                )))
            }
            QuoteWin::None => {
                self.pos = start + 1;
                Err(())
            }
        }
    }

    /// Scan integer or float literals (decimal, hex, binary, octal, hexfloat)
    /// with exact longest-match + priority semantics.
    #[inline(never)]
    fn scan_number(&mut self) -> Result<TokenKind, ()> {
        let bytes = self.source.as_bytes();
        let len = bytes.len();
        let start = self.pos;

        // Ultra-fast path for ordinary decimal integers without prefix/dot/exp/suffix.
        if bytes[start] != b'0' || start + 1 >= len || !matches!(bytes[start + 1], b'x' | b'X' | b'b' | b'o') {
            let mut i = start + 1;
            while i < len && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                i += 1;
            }
            let next = if i < len { bytes[i] } else { 0 };
            if next != b'.'
                && next != b'e'
                && next != b'E'
                && next != b'i'
                && next != b'u'
                && !next.is_ascii_alphabetic()
            {
                self.pos = i;
                return Ok(TokenKind::Integer(IntegerLiteral {
                    raw_value: Text::from(&self.source[start..i]),
                    base: 10,
                    suffix: None,
                }));
            }
        }

        self.scan_number_complex()
    }

    #[inline(never)]
    fn scan_number_complex(&mut self) -> Result<TokenKind, ()> {
        let bytes = self.source.as_bytes();
        let len = bytes.len();
        let start = self.pos;

        #[derive(Clone, Copy)]
        enum NumKind {
            Decimal,
            Binary,
            Octal,
            Hex,
            Float,
            HexFloat,
            Invalid,
        }

        let mut best_end = start;
        let mut best_prio = 0u8;
        let mut best_kind = NumKind::Invalid;

        let mut consider = |end: usize, prio: u8, kind: NumKind| {
            if end > best_end || (end == best_end && prio > best_prio) {
                best_end = end;
                best_prio = prio;
                best_kind = kind;
            }
        };

        // 1. Base-prefixed candidates (`0x`, `0X`, `0b`, `0o`)
        if bytes[start] == b'0' && start + 1 < len {
            match bytes[start + 1] {
                b'x' | b'X' => {
                    // HexFloat: 0[xX][0-9a-fA-F][_0-9a-fA-F]*(\.[0-9a-fA-F][_0-9a-fA-F]*)?[pP][+-]?[0-9][_0-9]*(_[a-zA-Z][a-zA-Z0-9_]*)?
                    if let Some((hf_end, has_suf)) = match_hexfloat(bytes, start) {
                        consider(hf_end, if has_suf { 15 } else { 14 }, NumKind::HexFloat);
                    }
                    // Lowercase `0x` hex integer & invalid hex
                    if bytes[start + 1] == b'x' {
                        // Bare `0x` -> InvalidHex (len 2, prio 4)
                        consider(start + 2, 4, NumKind::Invalid);

                        // InvalidHex: 0x[0-9a-fA-F]*[g-zG-Z][0-9a-zA-Z_]* (prio 5)
                        let mut k = start + 2;
                        while k < len && bytes[k].is_ascii_hexdigit() {
                            k += 1;
                        }
                        if k < len && is_non_hex_ascii_letter(bytes[k]) {
                            k += 1;
                            while k < len && (bytes[k].is_ascii_alphanumeric() || bytes[k] == b'_') {
                                k += 1;
                            }
                            consider(k, 5, NumKind::Invalid);
                        }

                        // Valid HexInt & HexInt with _suffix
                        if start + 2 < len && bytes[start + 2].is_ascii_hexdigit() {
                            let mut h = start + 3;
                            while h < len && (bytes[h].is_ascii_hexdigit() || bytes[h] == b'_') {
                                h += 1;
                            }
                            consider(h, 6, NumKind::Hex);
                            if bytes[h - 1] == b'_' && h < len && is_non_hex_ascii_letter(bytes[h]) {
                                let mut s = h + 1;
                                while s < len
                                    && (bytes[s].is_ascii_alphanumeric() || bytes[s] == b'_')
                                {
                                    s += 1;
                                }
                                consider(s, 7, NumKind::Hex);
                            }
                        }
                    }
                }
                b'b' => {
                    // Bare `0b` -> InvalidBinary
                    consider(start + 2, 4, NumKind::Invalid);

                    // InvalidBinary: 0b[01_]*[2-9a-fA-Z][0-9a-zA-Z_]* (prio 5)
                    let mut k = start + 2;
                    while k < len && matches!(bytes[k], b'0' | b'1' | b'_') {
                        k += 1;
                    }
                    if k < len && is_invalid_binary_char(bytes[k]) {
                        let mut inv = k + 1;
                        while inv < len
                            && (bytes[inv].is_ascii_alphanumeric() || bytes[inv] == b'_')
                        {
                            inv += 1;
                        }
                        consider(inv, 5, NumKind::Invalid);
                    }

                    // Valid Binary: 0b[01][01_]* (+ direct suffix prio 15 | _suffix prio 12 | plain prio 6)
                    if start + 2 < len && matches!(bytes[start + 2], b'0' | b'1') {
                        let mut b = start + 3;
                        while b < len && matches!(bytes[b], b'0' | b'1' | b'_') {
                            b += 1;
                        }
                        consider(b, 6, NumKind::Binary);
                        if let Some(suf_end) = match_int_direct_suffix(bytes, b) {
                            consider(suf_end, 15, NumKind::Binary);
                        }
                        if bytes[b - 1] == b'_' && b < len && bytes[b].is_ascii_alphabetic() {
                            let mut s = b + 1;
                            while s < len
                                && (bytes[s].is_ascii_alphanumeric() || bytes[s] == b'_')
                            {
                                s += 1;
                            }
                            consider(s, 12, NumKind::Binary);
                        }
                    }
                }
                b'o' => {
                    // Bare `0o` -> InvalidOctal
                    consider(start + 2, 4, NumKind::Invalid);

                    // InvalidOctal: 0o[0-7_]*[8-9a-zA-Z][0-9a-zA-Z_]* (prio 5)
                    let mut k = start + 2;
                    while k < len && (matches!(bytes[k], b'0'..=b'7' | b'_')) {
                        k += 1;
                    }
                    if k < len && is_invalid_octal_char(bytes[k]) {
                        let mut inv = k + 1;
                        while inv < len
                            && (bytes[inv].is_ascii_alphanumeric() || bytes[inv] == b'_')
                        {
                            inv += 1;
                        }
                        consider(inv, 5, NumKind::Invalid);
                    }

                    // Valid Octal: 0o[0-7][0-7_]* (+ direct suffix prio 15 | _suffix prio 12 | plain prio 6)
                    if start + 2 < len && matches!(bytes[start + 2], b'0'..=b'7') {
                        let mut o = start + 3;
                        while o < len && matches!(bytes[o], b'0'..=b'7' | b'_') {
                            o += 1;
                        }
                        consider(o, 6, NumKind::Octal);
                        if let Some(suf_end) = match_int_direct_suffix(bytes, o) {
                            consider(suf_end, 15, NumKind::Octal);
                        }
                        if bytes[o - 1] == b'_' && o < len && bytes[o].is_ascii_alphabetic() {
                            let mut s = o + 1;
                            while s < len
                                && (bytes[s].is_ascii_alphanumeric() || bytes[s] == b'_')
                            {
                                s += 1;
                            }
                            consider(s, 12, NumKind::Octal);
                        }
                    }
                }
                _ => {}
            }
        }

        // 2. Decimal integer & float candidates
        let mut d = start + 1;
        while d < len && (bytes[d].is_ascii_digit() || bytes[d] == b'_') {
            d += 1;
        }
        // Plain decimal (prio 6)
        consider(d, 6, NumKind::Decimal);
        // Decimal direct suffix (prio 15)
        if let Some(suf_end) = match_int_direct_suffix(bytes, d) {
            consider(suf_end, 15, NumKind::Decimal);
        }
        // Decimal _suffix (prio 12): `[0-9][0-9_]*_[a-zA-Z][a-zA-Z0-9_]*`
        if bytes[d - 1] == b'_' && d < len && bytes[d].is_ascii_alphabetic() {
            let mut s = d + 1;
            while s < len && (bytes[s].is_ascii_alphanumeric() || bytes[s] == b'_') {
                s += 1;
            }
            consider(s, 12, NumKind::Decimal);
        }

        // Float with dot: `[0-9][0-9_]*\.[0-9][0-9_]*([eE][+-]?[0-9][0-9_]*)?`
        if d + 1 < len && bytes[d] == b'.' && bytes[d + 1].is_ascii_digit() {
            let mut f = d + 2;
            while f < len && (bytes[f].is_ascii_digit() || bytes[f] == b'_') {
                f += 1;
            }
            if let Some(exp_end) = match_decimal_exponent(bytes, f) {
                f = exp_end;
            }
            consider(f, 10, NumKind::Float);
            if let Some(suf_end) = match_float_direct_suffix(bytes, f) {
                consider(suf_end, 13, NumKind::Float);
            }
            if bytes[f - 1] == b'_' && f < len && bytes[f].is_ascii_alphabetic() {
                let mut s = f + 1;
                while s < len && (bytes[s].is_ascii_alphanumeric() || bytes[s] == b'_') {
                    s += 1;
                }
                consider(s, 11, NumKind::Float);
            }
        }

        // Float with exponent only: `[0-9][0-9_]*[eE][+-]?[0-9][0-9_]*`
        if let Some(f) = match_decimal_exponent(bytes, d) {
            consider(f, 10, NumKind::Float);
            if let Some(suf_end) = match_float_direct_suffix(bytes, f) {
                consider(suf_end, 13, NumKind::Float);
            }
            if bytes[f - 1] == b'_' && f < len && bytes[f].is_ascii_alphabetic() {
                let mut s = f + 1;
                while s < len && (bytes[s].is_ascii_alphanumeric() || bytes[s] == b'_') {
                    s += 1;
                }
                consider(s, 11, NumKind::Float);
            }
        }

        self.pos = best_end;
        let slice = &self.source[start..best_end];
        match best_kind {
            NumKind::Invalid => Err(()),
            NumKind::Decimal => Ok(TokenKind::Integer(parse_int_slice(slice, 10, "")?)),
            NumKind::Binary => Ok(TokenKind::Integer(parse_int_slice(slice, 2, "0b")?)),
            NumKind::Octal => Ok(TokenKind::Integer(parse_int_slice(slice, 8, "0o")?)),
            NumKind::Hex => Ok(TokenKind::Integer(parse_int_slice(slice, 16, "0x")?)),
            NumKind::Float => Ok(TokenKind::Float(parse_float_slice(slice)?)),
            NumKind::HexFloat => Ok(TokenKind::Float(parse_hexfloat_slice(slice)?)),
        }
    }
}

impl<'source> Iterator for Scanner<'source> {
    type Item = Result<TokenKind, ()>;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        self.skip_trivia();
        if self.pos >= self.source.len() {
            self.token_start = self.pos;
            return None;
        }
        self.token_start = self.pos;
        Some(self.scan_token())
    }
}

// ===== Numeric & String Helpers =====

#[inline]
fn hex_val(b: u8) -> u8 {
    match b {
        b'0'..=b'9' => b - b'0',
        b'a'..=b'f' => b - b'a' + 10,
        b'A'..=b'F' => b - b'A' + 10,
        _ => 0,
    }
}

#[inline]
fn simple_escape_byte(b: u8) -> Option<u8> {
    match b {
        b'n' => Some(b'\n'),
        b'r' => Some(b'\r'),
        b't' => Some(b'\t'),
        b'0' => Some(b'\0'),
        b'a' => Some(0x07),
        b'b' => Some(0x08),
        b'f' => Some(0x0C),
        b'v' => Some(0x0B),
        b'\\' => Some(b'\\'),
        b'\'' => Some(b'\''),
        b'"' => Some(b'"'),
        _ => None,
    }
}

#[inline]
fn simple_escape_char(b: u8) -> Option<char> {
    simple_escape_byte(b).map(|v| v as char)
}

#[inline]
fn is_non_hex_ascii_letter(b: u8) -> bool {
    matches!(b, b'g'..=b'z' | b'G'..=b'Z')
}

#[inline]
fn is_invalid_binary_char(b: u8) -> bool {
    matches!(b, b'2'..=b'9' | b'a'..=b'f' | b'A'..=b'Z')
}

#[inline]
fn is_invalid_octal_char(b: u8) -> bool {
    matches!(b, b'8'..=b'9' | b'a'..=b'z' | b'A'..=b'Z')
}

#[inline]
fn is_interpolated_prefix(word: &str) -> bool {
    matches!(
        word,
        "f" | "sh" | "rx" | "sql" | "html" | "uri" | "url" | "json" | "xml" | "yaml" | "gql"
    )
}

fn match_decimal_exponent(bytes: &[u8], pos: usize) -> Option<usize> {
    let len = bytes.len();
    if pos >= len || !matches!(bytes[pos], b'e' | b'E') {
        return None;
    }
    let mut k = pos + 1;
    if k < len && matches!(bytes[k], b'+' | b'-') {
        k += 1;
    }
    if k >= len || !bytes[k].is_ascii_digit() {
        return None;
    }
    k += 1;
    while k < len && (bytes[k].is_ascii_digit() || bytes[k] == b'_') {
        k += 1;
    }
    Some(k)
}

fn match_hexfloat(bytes: &[u8], start: usize) -> Option<(usize, bool)> {
    let len = bytes.len();
    let mut k = start + 2;
    if k >= len || !bytes[k].is_ascii_hexdigit() {
        return None;
    }
    k += 1;
    while k < len && (bytes[k].is_ascii_hexdigit() || bytes[k] == b'_') {
        k += 1;
    }
    if k < len && bytes[k] == b'.' {
        k += 1;
        if k >= len || !bytes[k].is_ascii_hexdigit() {
            return None;
        }
        k += 1;
        while k < len && (bytes[k].is_ascii_hexdigit() || bytes[k] == b'_') {
            k += 1;
        }
    }
    if k >= len || !matches!(bytes[k], b'p' | b'P') {
        return None;
    }
    k += 1;
    if k < len && matches!(bytes[k], b'+' | b'-') {
        k += 1;
    }
    if k >= len || !bytes[k].is_ascii_digit() {
        return None;
    }
    k += 1;
    while k < len && (bytes[k].is_ascii_digit() || bytes[k] == b'_') {
        k += 1;
    }
    // Optional `_suffix`: `_[a-zA-Z][a-zA-Z0-9_]*`
    if bytes[k - 1] == b'_' && k < len && bytes[k].is_ascii_alphabetic() {
        let mut s = k + 1;
        while s < len && (bytes[s].is_ascii_alphanumeric() || bytes[s] == b'_') {
            s += 1;
        }
        return Some((s, true));
    }
    Some((k, false))
}

static DIRECT_INT_SUFFIXES: &[&[u8]] = &[
    b"isize", b"usize", b"i128", b"u128", b"i64", b"i32", b"i16", b"u64", b"u32", b"u16", b"i8",
    b"u8",
];

fn match_int_direct_suffix(bytes: &[u8], pos: usize) -> Option<usize> {
    let rem = &bytes[pos..];
    for suf in DIRECT_INT_SUFFIXES {
        if rem.starts_with(suf) {
            return Some(pos + suf.len());
        }
    }
    None
}

fn match_float_direct_suffix(bytes: &[u8], pos: usize) -> Option<usize> {
    let rem = &bytes[pos..];
    if rem.starts_with(b"f32") || rem.starts_with(b"f64") {
        Some(pos + 3)
    } else {
        None
    }
}

static INT_SUFFIX_STRS: &[&str] = &[
    "i128", "i64", "i32", "i16", "i8", "isize", "u128", "u64", "u32", "u16", "u8", "usize",
];
static FLOAT_SUFFIX_STRS: &[&str] = &["f64", "f32"];

fn split_numeric_suffix(s: &str) -> (&str, Maybe<Text>) {
    let is_hex = s.starts_with("0x") || s.starts_with("0X");

    let mut pos = s.len();
    while let Some(idx) = s[..pos].rfind('_') {
        pos = idx;
        if pos + 1 < s.len() {
            let Some(next_char) = s[pos + 1..].chars().next() else {
                break;
            };
            let is_suffix_start = if is_hex {
                next_char.is_alphabetic() && !next_char.is_ascii_hexdigit()
            } else {
                next_char.is_alphabetic()
            };
            if is_suffix_start {
                return (&s[..pos], Some(Text::from(&s[pos + 1..])));
            }
        }
    }

    if !is_hex {
        for suffix in INT_SUFFIX_STRS.iter().chain(FLOAT_SUFFIX_STRS.iter()) {
            if let Some(num_part) = s.strip_suffix(suffix) {
                if !num_part.is_empty()
                    && num_part.as_bytes()[num_part.len() - 1].is_ascii_digit()
                {
                    return (num_part, Some(Text::from(*suffix)));
                }
            }
        }
    }

    (s, None)
}

fn parse_int_slice(s: &str, base: u8, prefix: &str) -> Result<IntegerLiteral, ()> {
    let (num_part, suffix) = split_numeric_suffix(s);
    let num_str = if prefix.is_empty() {
        num_part
    } else {
        num_part.strip_prefix(prefix).ok_or(())?
    };
    Ok(IntegerLiteral {
        raw_value: Text::from(num_str),
        base,
        suffix,
    })
}

fn parse_float_slice(s: &str) -> Result<FloatLiteral, ()> {
    let (num_part, suffix) = split_numeric_suffix(s);
    let raw = if num_part.as_bytes().contains(&b'_') {
        Text::from(num_part.replace('_', ""))
    } else {
        Text::from(num_part)
    };
    let value: f64 = raw.as_str().parse().map_err(|_| ())?;
    Ok(FloatLiteral { value, suffix, raw })
}

fn split_hexfloat_suffix(s: &str) -> (&str, Maybe<Text>) {
    if let Some(p_pos) = s.find(['p', 'P']) {
        let exp_start = p_pos + 1;
        let after_exp = &s[exp_start..];
        let sign_len = usize::from(after_exp.starts_with('+') || after_exp.starts_with('-'));
        let after_sign = &after_exp[sign_len..];

        for (i, c) in after_sign.char_indices() {
            if c.is_ascii_digit() || c == '_' {
                continue;
            }
            if c.is_alphabetic() && i > 0 && after_sign.as_bytes()[i - 1] == b'_' {
                let underscore_pos = exp_start + sign_len + i - 1;
                return (&s[..underscore_pos], Some(Text::from(&s[underscore_pos + 1..])));
            }
            break;
        }
    }
    (s, None)
}

fn parse_hex_mantissa(s: &str) -> Option<f64> {
    if let Some(dot_pos) = s.find('.') {
        let int_part = &s[..dot_pos];
        let frac_part = &s[dot_pos + 1..];
        let int_value = if int_part.is_empty() {
            0.0
        } else {
            u64::from_str_radix(int_part, 16).ok()? as f64
        };
        let mut frac_value = 0.0;
        let mut divisor = 16.0;
        for c in frac_part.chars() {
            let digit = c.to_digit(16)? as f64;
            frac_value += digit / divisor;
            divisor *= 16.0;
        }
        Some(int_value + frac_value)
    } else {
        Some(u64::from_str_radix(s, 16).ok()? as f64)
    }
}

fn parse_hexfloat_slice(s: &str) -> Result<FloatLiteral, ()> {
    let (num_part, suffix) = split_hexfloat_suffix(s);
    let clean = num_part.replace('_', "");
    let hex_part = clean
        .strip_prefix("0x")
        .or_else(|| clean.strip_prefix("0X"))
        .ok_or(())?;
    let p_pos = hex_part.find(['p', 'P']).ok_or(())?;
    let mantissa = parse_hex_mantissa(&hex_part[..p_pos]).ok_or(())?;
    let exponent: i32 = hex_part[p_pos + 1..].parse().map_err(|_| ())?;
    let value = mantissa * (2.0_f64).powi(exponent);
    if value.is_infinite() || (mantissa != 0.0 && value == 0.0) {
        return Err(());
    }
    Ok(FloatLiteral {
        value,
        suffix,
        raw: Text::from(clean),
    })
}

/// Find closing `"""` with quote doubling (`N >= 3` consecutive quotes ->
/// `N - 3` literal quotes + 3 closing quotes).
pub(crate) fn find_closing_triple_quote(remainder: &str) -> Option<(usize, usize)> {
    let bytes = remainder.as_bytes();
    let len = bytes.len();
    let mut pos = 0usize;

    while pos < len {
        if bytes[pos] == b'"' {
            let start = pos;
            while pos < len && bytes[pos] == b'"' {
                pos += 1;
            }
            let quote_count = pos - start;
            if quote_count >= 3 {
                return Some((start + (quote_count - 3), pos));
            }
        } else {
            pos += 1;
        }
    }
    None
}

/// Lenient escape scanning shared by `contract#"..."` and `tag#"..."`.
fn scan_lenient_quoted_body(remainder: &str) -> Option<(Text, usize)> {
    let bytes = remainder.as_bytes();
    let mut i = 0usize;
    let mut has_escape = false;

    while i < bytes.len() {
        match bytes[i] {
            b'"' => {
                let content = &remainder[..i];
                let text = if has_escape {
                    unescape_string(content)
                } else {
                    Text::from(content)
                };
                return Some((text, i + 1));
            }
            b'\\' => {
                has_escape = true;
                i += 1;
                if i >= bytes.len() {
                    return None;
                }
                if bytes[i] == b'\n' {
                    continue;
                }
                match bytes[i] {
                    b'x' => {
                        if i + 3 <= bytes.len()
                            && bytes[i + 1].is_ascii_hexdigit()
                            && bytes[i + 2].is_ascii_hexdigit()
                        {
                            i += 3;
                        } else {
                            i += 1;
                        }
                    }
                    b'u' => {
                        i += 1;
                        if i < bytes.len() && bytes[i] == b'{' {
                            i += 1;
                            while i < bytes.len() && bytes[i] != b'}' {
                                i += 1;
                            }
                            if i < bytes.len() {
                                i += 1;
                            }
                        }
                    }
                    _ => i += 1,
                }
            }
            _ => i += 1,
        }
    }
    None
}

// ===== 1-Byte Tag Enums for Zero-Bloat Unoptimized Stack Frames =====

#[repr(u8)]
#[derive(Clone, Copy)]
enum PunctTag {
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    StarStar,
    EqEq,
    BangEq,
    Lt,
    Gt,
    LtEq,
    GtEq,
    AmpersandAmpersand,
    PipePipe,
    Bang,
    Ampersand,
    Pipe,
    Caret,
    LtLt,
    GtGt,
    Tilde,
    Eq,
    PlusEq,
    MinusEq,
    StarEq,
    SlashEq,
    PercentEq,
    AmpersandEq,
    PipeEq,
    CaretEq,
    LtLtEq,
    GtGtEq,
    DotDotDot,
    DotDot,
    DotDotEq,
    PipeGt,
    Iff,
    RArrow,
    FatArrow,
    QuestionDot,
    QuestionQuestion,
    Question,
    LParen,
    RParen,
    LBracket,
    RBracket,
    LBrace,
    RBrace,
    Comma,
    Semicolon,
    Colon,
    ColonColon,
    Dot,
    At,
    Dollar,
}

#[inline(never)]
fn punct_from_tag(tag: PunctTag) -> TokenKind {
    match tag {
        PunctTag::Plus => TokenKind::Plus,
        PunctTag::Minus => TokenKind::Minus,
        PunctTag::Star => TokenKind::Star,
        PunctTag::Slash => TokenKind::Slash,
        PunctTag::Percent => TokenKind::Percent,
        PunctTag::StarStar => TokenKind::StarStar,
        PunctTag::EqEq => TokenKind::EqEq,
        PunctTag::BangEq => TokenKind::BangEq,
        PunctTag::Lt => TokenKind::Lt,
        PunctTag::Gt => TokenKind::Gt,
        PunctTag::LtEq => TokenKind::LtEq,
        PunctTag::GtEq => TokenKind::GtEq,
        PunctTag::AmpersandAmpersand => TokenKind::AmpersandAmpersand,
        PunctTag::PipePipe => TokenKind::PipePipe,
        PunctTag::Bang => TokenKind::Bang,
        PunctTag::Ampersand => TokenKind::Ampersand,
        PunctTag::Pipe => TokenKind::Pipe,
        PunctTag::Caret => TokenKind::Caret,
        PunctTag::LtLt => TokenKind::LtLt,
        PunctTag::GtGt => TokenKind::GtGt,
        PunctTag::Tilde => TokenKind::Tilde,
        PunctTag::Eq => TokenKind::Eq,
        PunctTag::PlusEq => TokenKind::PlusEq,
        PunctTag::MinusEq => TokenKind::MinusEq,
        PunctTag::StarEq => TokenKind::StarEq,
        PunctTag::SlashEq => TokenKind::SlashEq,
        PunctTag::PercentEq => TokenKind::PercentEq,
        PunctTag::AmpersandEq => TokenKind::AmpersandEq,
        PunctTag::PipeEq => TokenKind::PipeEq,
        PunctTag::CaretEq => TokenKind::CaretEq,
        PunctTag::LtLtEq => TokenKind::LtLtEq,
        PunctTag::GtGtEq => TokenKind::GtGtEq,
        PunctTag::DotDotDot => TokenKind::DotDotDot,
        PunctTag::DotDot => TokenKind::DotDot,
        PunctTag::DotDotEq => TokenKind::DotDotEq,
        PunctTag::PipeGt => TokenKind::PipeGt,
        PunctTag::Iff => TokenKind::Iff,
        PunctTag::RArrow => TokenKind::RArrow,
        PunctTag::FatArrow => TokenKind::FatArrow,
        PunctTag::QuestionDot => TokenKind::QuestionDot,
        PunctTag::QuestionQuestion => TokenKind::QuestionQuestion,
        PunctTag::Question => TokenKind::Question,
        PunctTag::LParen => TokenKind::LParen,
        PunctTag::RParen => TokenKind::RParen,
        PunctTag::LBracket => TokenKind::LBracket,
        PunctTag::RBracket => TokenKind::RBracket,
        PunctTag::LBrace => TokenKind::LBrace,
        PunctTag::RBrace => TokenKind::RBrace,
        PunctTag::Comma => TokenKind::Comma,
        PunctTag::Semicolon => TokenKind::Semicolon,
        PunctTag::Colon => TokenKind::Colon,
        PunctTag::ColonColon => TokenKind::ColonColon,
        PunctTag::Dot => TokenKind::Dot,
        PunctTag::At => TokenKind::At,
        PunctTag::Dollar => TokenKind::Dollar,
    }
}

#[repr(u8)]
#[derive(Clone, Copy)]
enum KeywordTag {
    Err,
    None,
    Ok,
    SelfType,
    Some,
    Affine,
    As,
    Assumption,
    Async,
    Auto,
    Await,
    Axiom,
    Blast,
    Break,
    By,
    Calc,
    Cases,
    Checked,
    Cofix,
    Cog,
    Coinductive,
    Const,
    Context,
    Continue,
    Contradiction,
    Corollary,
    Decreases,
    Defer,
    Else,
    Ensures,
    Errdefer,
    Exists,
    Extends,
    Extern,
    False,
    Ffi,
    Field,
    Finally,
    Fn,
    For,
    Forall,
    Gen,
    Have,
    If,
    Implement,
    Implies,
    In,
    Induction,
    Inductive,
    Inject,
    Internal,
    Invariant,
    Is,
    Layer,
    Lemma,
    Let,
    Lift,
    Linear,
    Link,
    Loop,
    Match,
    Meta,
    Module,
    Mount,
    Move,
    Mut,
    Nursery,
    Obtain,
    Omega,
    ActivePattern,
    Private,
    Proof,
    Protected,
    Protocol,
    Provide,
    Pub,
    Public,
    Pure,
    Qed,
    QuoteKeyword,
    Recover,
    Ref,
    Requires,
    Result,
    Return,
    Ring,
    Select,
    SelfValue,
    Set,
    Show,
    Simp,
    Smt,
    Spawn,
    Stage,
    Static,
    Stream,
    Suffices,
    Super,
    Tensor,
    Theorem,
    Throw,
    Throws,
    Trivial,
    True,
    Try,
    Type,
    Typeof,
    Unknown,
    Unsafe,
    Using,
    View,
    Volatile,
    Where,
    While,
    With,
    Yield,
}

#[inline(never)]
fn lookup_keyword_tag(word: &str) -> Option<KeywordTag> {
    match word.len() {
        2 => match word {
            "Ok" => Some(KeywordTag::Ok),
            "as" => Some(KeywordTag::As),
            "by" => Some(KeywordTag::By),
            "fn" => Some(KeywordTag::Fn),
            "if" => Some(KeywordTag::If),
            "in" => Some(KeywordTag::In),
            "is" => Some(KeywordTag::Is),
            _ => None,
        },
        3 => match word {
            "Err" => Some(KeywordTag::Err),
            "cog" => Some(KeywordTag::Cog),
            "ffi" => Some(KeywordTag::Ffi),
            "for" => Some(KeywordTag::For),
            "gen" => Some(KeywordTag::Gen),
            "let" => Some(KeywordTag::Let),
            "mut" => Some(KeywordTag::Mut),
            "pub" => Some(KeywordTag::Pub),
            "qed" => Some(KeywordTag::Qed),
            "ref" => Some(KeywordTag::Ref),
            "set" => Some(KeywordTag::Set),
            "smt" => Some(KeywordTag::Smt),
            "try" => Some(KeywordTag::Try),
            _ => None,
        },
        4 => match word {
            "None" => Some(KeywordTag::None),
            "Self" => Some(KeywordTag::SelfType),
            "Some" => Some(KeywordTag::Some),
            "auto" => Some(KeywordTag::Auto),
            "calc" => Some(KeywordTag::Calc),
            "else" => Some(KeywordTag::Else),
            "have" => Some(KeywordTag::Have),
            "lift" => Some(KeywordTag::Lift),
            "link" => Some(KeywordTag::Link),
            "loop" => Some(KeywordTag::Loop),
            "meta" => Some(KeywordTag::Meta),
            "move" => Some(KeywordTag::Move),
            "pure" => Some(KeywordTag::Pure),
            "ring" => Some(KeywordTag::Ring),
            "self" => Some(KeywordTag::SelfValue),
            "show" => Some(KeywordTag::Show),
            "simp" => Some(KeywordTag::Simp),
            "true" => Some(KeywordTag::True),
            "type" => Some(KeywordTag::Type),
            "view" => Some(KeywordTag::View),
            "with" => Some(KeywordTag::With),
            _ => None,
        },
        5 => match word {
            "async" => Some(KeywordTag::Async),
            "await" => Some(KeywordTag::Await),
            "axiom" => Some(KeywordTag::Axiom),
            "blast" => Some(KeywordTag::Blast),
            "break" => Some(KeywordTag::Break),
            "cases" => Some(KeywordTag::Cases),
            "cofix" => Some(KeywordTag::Cofix),
            "const" => Some(KeywordTag::Const),
            "crate" => Some(KeywordTag::Cog),
            "defer" => Some(KeywordTag::Defer),
            "false" => Some(KeywordTag::False),
            "field" => Some(KeywordTag::Field),
            "layer" => Some(KeywordTag::Layer),
            "lemma" => Some(KeywordTag::Lemma),
            "match" => Some(KeywordTag::Match),
            "mount" => Some(KeywordTag::Mount),
            "omega" => Some(KeywordTag::Omega),
            "proof" => Some(KeywordTag::Proof),
            "quote" => Some(KeywordTag::QuoteKeyword),
            "spawn" => Some(KeywordTag::Spawn),
            "stage" => Some(KeywordTag::Stage),
            "super" => Some(KeywordTag::Super),
            "throw" => Some(KeywordTag::Throw),
            "using" => Some(KeywordTag::Using),
            "where" => Some(KeywordTag::Where),
            "while" => Some(KeywordTag::While),
            "yield" => Some(KeywordTag::Yield),
            _ => None,
        },
        6 => match word {
            "affine" => Some(KeywordTag::Affine),
            "exists" => Some(KeywordTag::Exists),
            "extern" => Some(KeywordTag::Extern),
            "forall" => Some(KeywordTag::Forall),
            "inject" => Some(KeywordTag::Inject),
            "linear" => Some(KeywordTag::Linear),
            "module" => Some(KeywordTag::Module),
            "obtain" => Some(KeywordTag::Obtain),
            "public" => Some(KeywordTag::Public),
            "result" => Some(KeywordTag::Result),
            "return" => Some(KeywordTag::Return),
            "select" => Some(KeywordTag::Select),
            "static" => Some(KeywordTag::Static),
            "stream" => Some(KeywordTag::Stream),
            "tensor" => Some(KeywordTag::Tensor),
            "throws" => Some(KeywordTag::Throws),
            "typeof" => Some(KeywordTag::Typeof),
            "unsafe" => Some(KeywordTag::Unsafe),
            _ => None,
        },
        7 => match word {
            "checked" => Some(KeywordTag::Checked),
            "context" => Some(KeywordTag::Context),
            "ensures" => Some(KeywordTag::Ensures),
            "extends" => Some(KeywordTag::Extends),
            "finally" => Some(KeywordTag::Finally),
            "implies" => Some(KeywordTag::Implies),
            "nursery" => Some(KeywordTag::Nursery),
            "pattern" => Some(KeywordTag::ActivePattern),
            "private" => Some(KeywordTag::Private),
            "provide" => Some(KeywordTag::Provide),
            "recover" => Some(KeywordTag::Recover),
            "theorem" => Some(KeywordTag::Theorem),
            "trivial" => Some(KeywordTag::Trivial),
            "unknown" => Some(KeywordTag::Unknown),
            _ => None,
        },
        8 => match word {
            "continue" => Some(KeywordTag::Continue),
            "errdefer" => Some(KeywordTag::Errdefer),
            "internal" => Some(KeywordTag::Internal),
            "protocol" => Some(KeywordTag::Protocol),
            "requires" => Some(KeywordTag::Requires),
            "suffices" => Some(KeywordTag::Suffices),
            "volatile" => Some(KeywordTag::Volatile),
            _ => None,
        },
        9 => match word {
            "corollary" => Some(KeywordTag::Corollary),
            "decreases" => Some(KeywordTag::Decreases),
            "implement" => Some(KeywordTag::Implement),
            "induction" => Some(KeywordTag::Induction),
            "inductive" => Some(KeywordTag::Inductive),
            "invariant" => Some(KeywordTag::Invariant),
            "protected" => Some(KeywordTag::Protected),
            _ => None,
        },
        10 => match word {
            "assumption" => Some(KeywordTag::Assumption),
            _ => None,
        },
        11 => match word {
            "coinductive" => Some(KeywordTag::Coinductive),
            _ => None,
        },
        13 => match word {
            "contradiction" => Some(KeywordTag::Contradiction),
            _ => None,
        },
        _ => None,
    }
}

#[inline(never)]
fn keyword_from_tag(tag: KeywordTag) -> TokenKind {
    match tag {
        KeywordTag::Err => TokenKind::Err,
        KeywordTag::None => TokenKind::None,
        KeywordTag::Ok => TokenKind::Ok,
        KeywordTag::SelfType => TokenKind::SelfType,
        KeywordTag::Some => TokenKind::Some,
        KeywordTag::Affine => TokenKind::Affine,
        KeywordTag::As => TokenKind::As,
        KeywordTag::Assumption => TokenKind::Assumption,
        KeywordTag::Async => TokenKind::Async,
        KeywordTag::Auto => TokenKind::Auto,
        KeywordTag::Await => TokenKind::Await,
        KeywordTag::Axiom => TokenKind::Axiom,
        KeywordTag::Blast => TokenKind::Blast,
        KeywordTag::Break => TokenKind::Break,
        KeywordTag::By => TokenKind::By,
        KeywordTag::Calc => TokenKind::Calc,
        KeywordTag::Cases => TokenKind::Cases,
        KeywordTag::Checked => TokenKind::Checked,
        KeywordTag::Cofix => TokenKind::Cofix,
        KeywordTag::Cog => TokenKind::Cog,
        KeywordTag::Coinductive => TokenKind::Coinductive,
        KeywordTag::Const => TokenKind::Const,
        KeywordTag::Context => TokenKind::Context,
        KeywordTag::Continue => TokenKind::Continue,
        KeywordTag::Contradiction => TokenKind::Contradiction,
        KeywordTag::Corollary => TokenKind::Corollary,
        KeywordTag::Decreases => TokenKind::Decreases,
        KeywordTag::Defer => TokenKind::Defer,
        KeywordTag::Else => TokenKind::Else,
        KeywordTag::Ensures => TokenKind::Ensures,
        KeywordTag::Errdefer => TokenKind::Errdefer,
        KeywordTag::Exists => TokenKind::Exists,
        KeywordTag::Extends => TokenKind::Extends,
        KeywordTag::Extern => TokenKind::Extern,
        KeywordTag::False => TokenKind::False,
        KeywordTag::Ffi => TokenKind::Ffi,
        KeywordTag::Field => TokenKind::Field,
        KeywordTag::Finally => TokenKind::Finally,
        KeywordTag::Fn => TokenKind::Fn,
        KeywordTag::For => TokenKind::For,
        KeywordTag::Forall => TokenKind::Forall,
        KeywordTag::Gen => TokenKind::Gen,
        KeywordTag::Have => TokenKind::Have,
        KeywordTag::If => TokenKind::If,
        KeywordTag::Implement => TokenKind::Implement,
        KeywordTag::Implies => TokenKind::Implies,
        KeywordTag::In => TokenKind::In,
        KeywordTag::Induction => TokenKind::Induction,
        KeywordTag::Inductive => TokenKind::Inductive,
        KeywordTag::Inject => TokenKind::Inject,
        KeywordTag::Internal => TokenKind::Internal,
        KeywordTag::Invariant => TokenKind::Invariant,
        KeywordTag::Is => TokenKind::Is,
        KeywordTag::Layer => TokenKind::Layer,
        KeywordTag::Lemma => TokenKind::Lemma,
        KeywordTag::Let => TokenKind::Let,
        KeywordTag::Lift => TokenKind::Lift,
        KeywordTag::Linear => TokenKind::Linear,
        KeywordTag::Link => TokenKind::Link,
        KeywordTag::Loop => TokenKind::Loop,
        KeywordTag::Match => TokenKind::Match,
        KeywordTag::Meta => TokenKind::Meta,
        KeywordTag::Module => TokenKind::Module,
        KeywordTag::Mount => TokenKind::Mount,
        KeywordTag::Move => TokenKind::Move,
        KeywordTag::Mut => TokenKind::Mut,
        KeywordTag::Nursery => TokenKind::Nursery,
        KeywordTag::Obtain => TokenKind::Obtain,
        KeywordTag::Omega => TokenKind::Omega,
        KeywordTag::ActivePattern => TokenKind::ActivePattern,
        KeywordTag::Private => TokenKind::Private,
        KeywordTag::Proof => TokenKind::Proof,
        KeywordTag::Protected => TokenKind::Protected,
        KeywordTag::Protocol => TokenKind::Protocol,
        KeywordTag::Provide => TokenKind::Provide,
        KeywordTag::Pub => TokenKind::Pub,
        KeywordTag::Public => TokenKind::Public,
        KeywordTag::Pure => TokenKind::Pure,
        KeywordTag::Qed => TokenKind::Qed,
        KeywordTag::QuoteKeyword => TokenKind::QuoteKeyword,
        KeywordTag::Recover => TokenKind::Recover,
        KeywordTag::Ref => TokenKind::Ref,
        KeywordTag::Requires => TokenKind::Requires,
        KeywordTag::Result => TokenKind::Result,
        KeywordTag::Return => TokenKind::Return,
        KeywordTag::Ring => TokenKind::Ring,
        KeywordTag::Select => TokenKind::Select,
        KeywordTag::SelfValue => TokenKind::SelfValue,
        KeywordTag::Set => TokenKind::Set,
        KeywordTag::Show => TokenKind::Show,
        KeywordTag::Simp => TokenKind::Simp,
        KeywordTag::Smt => TokenKind::Smt,
        KeywordTag::Spawn => TokenKind::Spawn,
        KeywordTag::Stage => TokenKind::Stage,
        KeywordTag::Static => TokenKind::Static,
        KeywordTag::Stream => TokenKind::Stream,
        KeywordTag::Suffices => TokenKind::Suffices,
        KeywordTag::Super => TokenKind::Super,
        KeywordTag::Tensor => TokenKind::Tensor,
        KeywordTag::Theorem => TokenKind::Theorem,
        KeywordTag::Throw => TokenKind::Throw,
        KeywordTag::Throws => TokenKind::Throws,
        KeywordTag::Trivial => TokenKind::Trivial,
        KeywordTag::True => TokenKind::True,
        KeywordTag::Try => TokenKind::Try,
        KeywordTag::Type => TokenKind::Type,
        KeywordTag::Typeof => TokenKind::Typeof,
        KeywordTag::Unknown => TokenKind::Unknown,
        KeywordTag::Unsafe => TokenKind::Unsafe,
        KeywordTag::Using => TokenKind::Using,
        KeywordTag::View => TokenKind::View,
        KeywordTag::Volatile => TokenKind::Volatile,
        KeywordTag::Where => TokenKind::Where,
        KeywordTag::While => TokenKind::While,
        KeywordTag::With => TokenKind::With,
        KeywordTag::Yield => TokenKind::Yield,
    }
}
