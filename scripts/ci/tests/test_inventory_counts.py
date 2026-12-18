"""A single stale count must fail without charging a suite for its children."""

from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import json
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import check_inventory as inventory


class SuiteCounts(unittest.TestCase):
    def check(self, claim, status="**unverified**"):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            child = root / "outer" / "nested"
            child.mkdir(parents=True)
            test = '@ignore("unsupported")\n@test\nfn deferred() {}\n'
            (child / "unit_test.vr").write_text('@test @ignored("unsupported") fn second() {}\n')
            (child.parent / "unit_test.vr").write_text(
                '/*\n@ignore\n@test fn prose() {}\n*/\nconst S = """\n@ignore\n""";\n'
                "// @ignore in a comment\n@ignored_example\n@test\nfn active() {}\n" + test
            )
            index = root / "INVENTORY.md"
            index.write_text(
                f"| `outer` | {status} {claim} |\n"
                "| `outer/nested` | **partial** 1 @ignore attribute. |\n"
            )
            log = StringIO()
            with patch.object(inventory, "CORE_TESTS", root), \
                 patch.object(inventory, "INVENTORY", index), \
                 patch.object(sys, "argv", ["check_inventory.py", "--structural-only"]), \
                 redirect_stdout(log):
                result = inventory.main()
            return result, log.getvalue()

    def test_exact_count_uses_only_direct_attributes(self):
        for claim in ("1 @ignore pin", "LB-3 @ignore'd, 1 @ignore pin", "A-1..3 @ignored"):
            with self.subTest(claim=claim):
                status, log = self.check(claim)
                self.assertEqual(status, 0, log)

    def test_one_missing_or_extra_attribute_fails(self):
        for claim in ("0 @ignore pins", "2 @ignored", "LB-1 @ignore'd, 3 @ignore pins"):
            with self.subTest(claim=claim):
                status, log = self.check(claim)
                self.assertEqual(status, 1, log)
                self.assertIn("S5 pin count `outer`", log)
                self.assertNotIn("S5 pin count `outer/nested`", log)

    def test_older_counts_do_not_change_the_current_claim(self):
        status, log = self.check("1 @ignore pin. Formerly 4 @ignore pins.")
        self.assertEqual(status, 0, log)
        status, log = self.check("Formerly 4 @ignore pins.")
        self.assertEqual(status, 0, log)

    def test_an_explicit_status_remains_required(self):
        status, log = self.check("1 @ignore pin", status="")
        self.assertEqual(status, 1, log)
        self.assertIn("S4 unclaimed row", log)


class SuiteStream(unittest.TestCase):
    header = dict(event="suite", selected=2, ignored=1, total=3, tier="interpret")
    ok = dict(event="test", name="outer/unit::a", outcome="ok")
    skipped = dict(event="test", name="outer/unit::b", outcome="ignored")
    error = dict(event="test", name="outer/nested/unit::a", outcome="compile-error", exit_code=102)
    summary = dict(event="summary", passed=1, failed=1, ignored=1, total=3)

    def parse(self, rows, tier="interpret", expected=None):
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / "results.jsonl"
            path.write_text("".join((row if isinstance(row, str) else json.dumps(row))
                                    + "\n" for row in rows))
            return inventory.load_results(path, tier, expected)

    def test_separate_active_and_skipped_rows_in_both_tiers(self):
        for tier in ("interpret", "aot"):
            counts, error = self.parse([
                dict(self.header, tier=tier), self.ok, self.error, self.skipped,
                self.summary, "error: 1 of 3 tests failed (1 passed)",
            ], tier)
            self.assertIsNone(error)
            self.assertEqual(counts["outer"], {"ok": 1, "ignored": 1})
            self.assertEqual(counts["outer/nested"], {"compile-error": 1})

    def test_skipped_or_duplicate_row_cannot_replace_a_selected_result(self):
        for rows in ([self.ok, self.skipped], [self.ok, self.ok, self.skipped],
                     [self.ok, self.skipped, dict(self.error, outcome="ignored", exit_code=None)]):
            with self.subTest(rows=rows):
                _, error = self.parse([self.header, *rows, self.summary])
                self.assertIsNotNone(error)

    def test_renamed_test_cannot_fill_a_missing_slot(self):
        rows = [self.header, self.ok, self.error, self.skipped, self.summary]
        names = [row["name"] for row in rows[1:-1]]
        self.assertIsNone(self.parse(rows, expected=names)[1])
        for other in (names + [names[0]], names[:-1], names[:-1] + ["outer/unit::z"]):
            self.assertIsNotNone(self.parse(rows, expected=other)[1])

    def test_require_one_consistent_run(self):
        rows = [self.header, self.ok, self.error, self.skipped, self.summary]
        for stream in ([], rows[1:], rows[:-1], rows + rows, rows + [self.ok],
                       [self.header, *rows], [dict(self.header, tier="aot"), *rows[1:]],
                       [dict(self.header, total=2), *rows[1:]],
                       [dict(self.header, ignored=True), *rows[1:]],
                       [*rows[:-1], dict(self.summary, passed=2, failed=0)],
                       [*rows[:-1], dict(self.summary, ignored=False)],
                       [*rows[:-1], dict(self.summary, total=4)]):
            with self.subTest(stream=stream):
                self.assertIsNotNone(self.parse(stream)[1])

    def test_reject_unreadable_or_contradictory_events(self):
        for bad in ("{", '{"event":"test","event":"summary"}',
                    dict(self.ok, name=""), dict(self.ok, event="other"),
                    dict(self.ok, outcome="unknown"), dict(self.ok, exit_code=1),
                    dict(self.ok, signal=6), dict(self.ok, exit_code=False)):
            with self.subTest(bad=bad):
                _, error = self.parse([self.header, bad, self.error, self.skipped, self.summary])
                self.assertIsNotNone(error)


if __name__ == "__main__":
    unittest.main()
