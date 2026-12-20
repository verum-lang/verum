#!/usr/bin/env python3
"""Unit tests for scripts/ci/check_core_rings.py comment/literal masking (T5687)."""

from __future__ import annotations

import importlib.util
import sys
import unittest
from pathlib import Path

REPO = Path(__file__).resolve().parents[3]
SCRIPT = REPO / "scripts" / "ci" / "check_core_rings.py"

spec = importlib.util.spec_from_file_location("check_core_rings", SCRIPT)
assert spec is not None and spec.loader is not None
rings = importlib.util.module_from_spec(spec)
spec.loader.exec_module(rings)


def extract_mounts_with_lines(src: str) -> list[tuple[int, str]]:
    masked = rings.strip_comments(src)
    found: list[tuple[int, str]] = []
    for m in rings.MOUNT_RE.finditer(masked):
        line = masked[: m.start()].count("\n") + 1
        found.append((line, " ".join(m.group(1).split())))
    return found


class CheckCoreRingsMaskingTests(unittest.TestCase):
    def test_quoted_mount_in_plain_string_is_ignored(self) -> None:
        src = (
            'let s = "mount core.net.tcp.*;";\n'
            'let e = "escaped \\" mount core.net.http.*;";\n'
            "mount core.base.maybe.Maybe;\n"
        )
        self.assertEqual(
            extract_mounts_with_lines(src),
            [(3, "core.base.maybe.Maybe")],
        )

    def test_quoted_mount_in_triple_quoted_and_raw_strings_is_ignored(self) -> None:
        src = (
            'let a = """\n'
            "mount core.net.tcp.*;\n"
            '"""" ;\n'
            'let b = r#"mount core.net.tls.*;"#;\n'
            'let c = r##"has "# and mount core.database.postgres.*;"##;\n'
            'let d = sql#"""\n'
            "mount core.net.quic.*;\n"
            '""";\n'
            'let f = f"prefix {x} mount core.mesh.*;";\n'
            "mount core.collections.list.List;\n"
        )
        self.assertEqual(
            extract_mounts_with_lines(src),
            [(10, "core.collections.list.List")],
        )

    def test_block_comment_newlines_preserve_line_numbers(self) -> None:
        src = (
            "/* line 1\n"
            "   mount core.net.tcp.*;\n"
            "   /* nested line 3\n"
            "      mount core.net.http.*;\n"
            "   */\n"
            "   still in outer comment: mount core.net.tls.*;\n"
            "*/\n"
            "mount core.base.result.Result;\n"
        )
        self.assertEqual(
            extract_mounts_with_lines(src),
            [(8, "core.base.result.Result")],
        )

    def test_line_comments_and_char_literals_do_not_hide_real_mounts(self) -> None:
        src = (
            '// mount core.net.tcp.*; "unclosed quote in comment\n'
            "let q = '\"';\n"
            "let sq = '\\'';\n"
            "mount core.base.ordering.Ordering;\n"
        )
        self.assertEqual(
            extract_mounts_with_lines(src),
            [(4, "core.base.ordering.Ordering")],
        )

    def test_real_core_mounts_remain_visible_on_sample_modules(self) -> None:
        core_mod = rings.CORE / "mod.vr"
        reexports = rings.root_reexports()
        self.assertIn("base.maybe", reexports)
        self.assertIn("collections.list", reexports)
        self.assertIn("text.text", reexports)

        # Ensure real mount statements in core/base/panic.vr and core/collections/list.vr remain visible.
        list_vr = (rings.CORE / "collections" / "list.vr").read_text(errors="replace")
        mounts = [m for _, m in extract_mounts_with_lines(list_vr)]
        self.assertTrue(any("mem.allocator" in m for m in mounts), mounts)
        self.assertTrue(core_mod.is_file())


if __name__ == "__main__":
    unittest.main()
