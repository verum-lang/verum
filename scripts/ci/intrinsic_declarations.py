"""Lex Verum @intrinsic sites, independently of the host's target.

Comments are trivia. Literal content is opaque except for interpolated
expressions (grammar §1 and verum_lexer). Do not discard conditional code.
"""
from __future__ import annotations

import pathlib
import re
from collections.abc import Iterator

_COMMENT = re.compile(r"/\*|\*/")
_TOKEN = re.compile(
    r"(?P<space>\s+|//[^\r\n]*)|/\*|\*/"
    r'|(?P<raw>r#{1,4}")'
    r'|(?P<composite>[^\W\d]\w*#[({\[])'
    r'|(?P<quote>(?:[^\W\d]\w*#|b|f|fmt|sh|rx|sql|html|uri|url|json|xml|yaml|gql|graphql|re|regex|email|json5|toml|css|contract)?(?:"""|"))'
    r"""|(?P<char>'(?:[^'\\\r\n]|\\(?:u\{[\da-fA-F]{1,6}\}|x[\da-fA-F]{2}|[nrt0abfv\\'"]))')"""
    r"|(?P<word>'?[^\W\d]\w*)|.", re.DOTALL,
)
_BOUNDARY = re.compile(r'["\\{]')
_BACKSLASHES = re.compile(r'\\+')
_ESCAPE = re.compile(r"""\\(?:[nrt0abfv\\'" \t]|x[\da-fA-F]{2}|u\{[\da-fA-F]{1,6}\}|\r?\n\s*)""")
_CLOSE = {"(": ")", "[": "]", "{": "}"}


def tokens(text: str) -> Iterator[tuple[int, str]]:
    # A closing brace can resume a suspended string. Nested expressions
    # use the same iterative scan as ordinary code.
    stack: list[tuple[str, str]] = []
    i, literal = 0, ""
    while i < len(text):
        if literal:
            event = _BOUNDARY.search(text, i)
            if event is None:
                raise ValueError("unterminated literal")
            pos, i = event.start(), event.end()
            triple = literal.endswith('"""')
            if event[0] == '"':
                if triple:
                    while i < len(text) and text[i] == '"':
                        i += 1
                    if i - pos < 3:
                        continue
                literal = ""
            elif event[0] == "\\" and not triple:
                if i == len(text):
                    raise ValueError("unterminated escape")
                i += 1
            elif literal[0] != '"' and not literal.startswith('b"'):
                tagged = "#" in literal
                if not tagged and text.startswith("{{", pos):
                    i += 1
                elif event[0] == "{" and (not tagged or text[pos-1] == "$"):
                    stack.append(("}", literal))
                    literal = ""
                    yield pos, "{"
            continue

        token = _TOKEN.match(text, i)
        assert token is not None
        begin, i = i, token.end()
        part = token[0]
        if token.lastgroup == "space":
            continue
        if part == "/*":
            depth = 1
            while depth:
                edge = _COMMENT.search(text, i)
                if not edge:
                    raise ValueError("unterminated block comment")
                depth += 1 if edge[0] == "/*" else -1
                i = edge.end()
            continue
        if part in ("*/", "'"):
            raise ValueError(f"unexpected {part!r} at line {text.count(chr(10), 0, begin)+1}")
        if token.lastgroup in ("composite", "raw"):
            end = _CLOSE[part[-1]] if token.lastgroup == "composite" else '"' + part[1:-1]
            i = text.find(end, i)
            if i < 0:
                raise ValueError(f"unterminated {part!r} literal")
            i += len(end)
        elif part == "\\" and text.startswith('"', i) and any(mode for _, mode in stack):
            # The parser unescapes the contents of interpolation expressions.
            # A quote preceded by 1 (mod 4) backslashes closes a nested string.
            for run in _BACKSLASHES.finditer(text, i + 1):
                if len(run[0]) % 4 == 1 and text.startswith('"', run.end()):
                    i = run.end() + 1
                    part = text[begin:i]
                    break
            else:
                raise ValueError("unterminated interpolation string")
        elif token.lastgroup == "quote":
            literal = part
        elif part in _CLOSE:
            stack.append((_CLOSE[part], ""))
        elif part in (")", "]", "}"):
            if not stack or stack[-1][0] != part:
                raise ValueError(f"unmatched {part!r} at line {text.count(chr(10), 0, begin)+1}")
            _, literal = stack.pop()
        yield begin, part
    if stack or literal:
        raise ValueError("unterminated literal or delimiter")


def _key(text: str, start: int, opening: str) -> str:
    if opening.startswith(r'\"'):
        text = opening.replace(r'\\', '\\').replace(r'\"', '"')
        start, opening = 0, '"'
    i = start + len(opening)
    if opening == '"""':
        end = re.compile(r'"{3,}').search(text, i)
        if end:
            return text[i:end.end()-3]
    elif opening == '"':
        chars = []
        while i < len(text):
            if text[i] == '"':
                return "".join(chars)
            if text[i] != "\\":
                chars.append(text[i])
                i += 1
                continue
            esc = _ESCAPE.match(text, i)
            if not esc:
                raise ValueError("invalid intrinsic key escape")
            code = esc[0][1:]
            if code[0] == "x":
                chars.append(chr(int(code[1:], 16)))
            elif code[0] == "u":
                chars.append(chr(int(code[2:-1], 16)))
            elif code[0] not in "\r\n":
                chars.append(dict(zip("nrt0abfv", "\n\r\t\0\a\b\f\v")).get(code, code))
            i = esc.end()
    raise ValueError("expected a literal Text intrinsic key")


def declarations(text: str) -> Iterator[tuple[int, str]]:
    """Yield (source position, namespaced key) in source order."""
    stream = tokens(text)
    last_pos, last = 0, ""
    for pos, token in stream:
        if last == "@" and token == "intrinsic":
            if next(stream, (0, ""))[1] != "(":
                raise ValueError("expected '(' after @intrinsic")
            key = _key(text, *next(stream, (0, "")))
            if next(stream, (0, ""))[1] not in (",", ")"):
                raise ValueError("expected a literal first argument to @intrinsic")
            if key.startswith("verum."):
                if not re.fullmatch(r"verum\.[A-Za-z0-9_.]+", key):
                    raise ValueError(f"invalid namespaced intrinsic {key!r}")
                yield last_pos, key
        last_pos, last = pos, token


def sources(root: pathlib.Path) -> Iterator[tuple[pathlib.Path, str, list[tuple[int, str]]]]:
    for path in sorted(root.rglob("*.vr")):
        try:
            text = path.read_text(encoding="utf-8")
            if "intrinsic" in text:
                yield path, text, list(declarations(text))
        except (OSError, ValueError) as exc:
            raise ValueError(f"{path}: {exc}") from exc
