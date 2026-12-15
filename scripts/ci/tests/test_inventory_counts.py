"""A single stale count must fail without charging a suite for its children."""

from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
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


if __name__ == "__main__":
    unittest.main()
