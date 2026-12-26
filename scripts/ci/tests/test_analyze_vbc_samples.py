"""Regression coverage for inclusive versus terminal sample mass."""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from analyze_vbc_samples import scan, summarize

TREE = """Analysis of sampling verum (pid 112) every 2 milliseconds
Process: verum
Call graph:
    1000 Thread_1
    + 1000 __ulock_wait  (in libsystem_kernel.dylib)
    10 Thread_2: verum-main
      10 _RNvNtCsa_9verum_vbc14dispatch_table21dispatch_loop_outcome  (in verum)
      + 6 verum_vbc::handle_call_method  (in verum)
      + ! 5 verum_vbc::bound_protocol_method  (in verum)
      + !   4 verum_vbc::protocol_member_owner  (in verum)
      + !     3 verum_vbc::protocol_member_owner  (in verum)
      + !       2 _platform_memcmp  (in libsystem_platform.dylib)
      + 2 verum_vbc::handle_call  (in verum)
      +   1 verum_vbc::dispatch_loop_outcome  (in verum)
Total number in stack (recursive counted multiple, when >=5):
    8000 verum_vbc::bound_protocol_method  (in verum)
Binary Images:
       0x100000 - 0x200000 +verum (0) <01234567-1234-5678-9012-123456789ABC> /usr/bin/verum
"""


class SampleTest(unittest.TestCase):
    def test_inclusive_deduplicates_recursion_and_ignores_waiter_and_totals(self):
        row = scan(TREE)
        self.assertEqual(row["stacks"], 10)
        self.assertEqual(row["inclusive"], {
            "dispatch": 10, "method": 6, "protocol": 5, "owner": 4, "call": 2,
        })
        self.assertEqual(row["deepest"], {
            "dispatch": 3, "method": 1, "protocol": 1, "owner": 4, "call": 1,
        })
        self.assertEqual(row["dispatcher_leaf"], 3)
        self.assertEqual(sum(row["deepest"].values()), 10)

    def test_unknown_child_is_not_dispatcher_self_time(self):
        row = scan(TREE.replace("verum_vbc::handle_call  ", "other::handle_call  "))
        self.assertEqual(row["dispatcher_leaf"], 3)
        self.assertEqual(row["deepest"]["dispatch"], 4)
        self.assertNotIn("call", row["inclusive"])

    def test_bad_or_unsymbolized_input_is_not_zero_cost(self):
        for data in ("", TREE.split("Total number")[0], TREE.replace("10 Thread_2", "8 Thread_2"),
                     TREE.replace("+ !   4", "+ !     4"), TREE.replace("verum_vbc", "other"),
                     TREE.replace("verum_vbc::bound_protocol_method", "???"),
                     TREE.replace("1000 __ulock_wait  (in libsystem_kernel.dylib)", "1000 ???  (in verum)"),
                     TREE.replace("1000 __ulock_wait", "1000 Thread_3"),
                     TREE.replace("+ 2 verum", "+ 6 verum")):
            with self.subTest(data=data), self.assertRaises(ValueError):
                scan(data)

    def test_multiple_vms_and_independent_threads(self):
        tree = TREE.replace("1000 __ulock_wait", "1000 verum_vbc::dispatch_loop_outcome")
        row = scan(tree)
        self.assertEqual(row["stacks"], 1010)
        self.assertEqual(row["dispatcher_leaf"], 1003)

    def test_incompatible_windows_cannot_enter_pool_even_if_short(self):
        with tempfile.TemporaryDirectory() as temp:
            first, other = (Path(temp) / name for name in ("good", "other"))
            first.write_text(TREE)
            for edit in ("every 2", "01234567-", "sampling verum", "Binary Images:"):
                other.write_text(TREE.replace(edit, edit.replace("2", "3") if "2" in edit else "?"))
                with self.subTest(edit=edit), self.assertRaises(ValueError):
                    summarize([first, other], 9)

    def test_exclusion_is_explicit_and_repeated_input_is_an_error(self):
        with tempfile.TemporaryDirectory() as temp:
            first, small = (Path(temp) / name for name in ("good", "short"))
            first.write_text(TREE)
            small.write_text(TREE.replace("10 _RN", "8 _RN"))
            row = summarize([first, small], 9)
            self.assertEqual(row["combined"]["stacks"], 10)
            self.assertEqual(row["interval_ms"], 2)
            self.assertEqual(row["image_uuid"], "01234567-1234-5678-9012-123456789abc")
            self.assertFalse(row["windows"][1]["included"])
            self.assertEqual(row["windows"][1]["stacks"], 8)
            with self.assertRaises(ValueError):
                summarize([first, first], 1)
            with self.assertRaises(ValueError):
                summarize([first], 11)
            with self.assertRaises(ValueError):
                summarize([first], 0)


if __name__ == "__main__":
    unittest.main()
