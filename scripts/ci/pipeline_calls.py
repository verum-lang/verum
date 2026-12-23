"""Extract calls in production CompilationPipeline methods for both phase gates.

The graph records syntactic edges. It cannot establish that an edge executes
for a particular option, input, control-flow path or feature combination.
"""
from __future__ import annotations

import re
from pathlib import Path

from check_panic_surface_ratchet import (
    FN_RE, blank_non_code, item_body_end, strip_cfg_test_regions,
)

PIPELINE = Path(__file__).resolve().parents[2] / "crates/verum_compiler/src/pipeline"
PIPELINE_RS = PIPELINE.with_suffix(".rs")
IMPLEMENTATION = re.compile(r"\bimpl\s*(?:<[^>{}]*>\s*)?(?:super::)?CompilationPipeline\b")
CALL = re.compile(r"\b(?:self\s*\.|Self\s*::)\s*([a-z_]\w*)\s*\(")


def methods(text: str) -> dict[str, str]:
    """Mask comments, strings and cfg(test) before finding balanced bodies."""
    source = strip_cfg_test_regions(blank_non_code(text))
    result = {}
    for impl in IMPLEMENTATION.finditer(source):
        end = item_body_end(source, impl.end())
        if end is None:
            raise ValueError("unterminated CompilationPipeline impl")
        position = impl.end()
        while definition := FN_RE.search(source, position, end):
            name = definition[1]
            position = item_body_end(source, definition.end())
            if position is None or position > end:
                raise ValueError(f"cannot bound CompilationPipeline::{name}")
            # Include both definitions when conditional compilation supplies
            # alternatives, e.g. phase_verify with and without SMT.
            body = source[definition.end():position]
            result[name] = result.get(name, "") + "\n" + body
    return result


def load_methods(paths) -> dict[str, str]:
    result = {}
    for path in paths:
        for name, body in methods(path.read_text(encoding="utf-8")).items():
            result[name] = result.get(name, "") + "\n" + body
    return result


def calls(body: str) -> set[str]:
    return set(CALL.findall(body))
