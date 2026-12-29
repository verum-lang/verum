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

UUID = "01234567-1234-5678-9012-123456789ABC"
PROBE = (TREE.replace("sampling verum", "sampling scoped")
         .replace("Process: verum", "Process: scoped [112]")
         .replace("+verum", "+scoped").replace("(in verum)", "(in scoped)"))


def graph(*rows):
    # The isolated thread wrapper has one observation outside the outcome.
    total = sum(weight for depth, weight, _ in rows if not depth) + 1
    lines = [f"    {total} Thread_1",
             f"      {total} verum_vbc::dispatch_loop_table_with_entry_depth  (in verum)"]
    for depth, weight, name in rows:
        symbol = name if name.startswith("_R") else f"verum_vbc::interpreter::{name}"
        lines.append(f"{'  ' * (depth + 4)}{weight} {symbol}  (in verum)")
    return "\nCall graph:\n" + "\n".join(lines) + "\nBinary Images:\n"


LOOP = "dispatch_table::dispatch_loop_outcome"
SELECT = "iteration::execute_selected"
VARIANT = "extended::make_variant_with"
SLOT = "scalar_run::indexed_reads::execute_slot"


class SampleTest(unittest.TestCase):
    def test_dispatch_self_excludes_unclassified_children_and_other_images(self):
        raw = graph((0, 11, LOOP), (1, 6, "unknown"), (2, 2, "unknown"),
                    (1, 3, SELECT), (2, 1, "unknown"))
        same = "verum_vbc::interpreter::unknown"
        raw = raw.replace(f"2 {same}  (in verum)", f"2 {same}  (in other)")
        report = scan(raw)
        leaves = report["leaves"]
        self.assertEqual(sum(r["stacks"] for r in leaves), report["stacks"])
        self.assertEqual(report["dispatcher_leaf"], 3)
        child = next(r for r in leaves if r["image"] == "other")
        self.assertEqual(child["via"], {"image": "verum", "symbol": same})
        self.assertTrue(all(r["via"] is None for r in leaves if r["leaf_region"]))
        self.assertEqual(report["deepest"], {"dispatch": 9, "execute_selected": 3})
        self.assertEqual(
            {(r["region"], r["image"]): r["stacks"] for r in leaves
             if r["symbol"] == same and r["leaf_region"] is None},
            {("dispatch", "verum"): 4, ("dispatch", "other"): 2, ("execute_selected", "verum"): 1},
        )

    def test_shared_leaf_keeps_paths_distinct_until_a_new_region(self):
        raw = graph((0, 10, LOOP),
                    (1, 7, "first"), (2, 2, "middle"), (3, 2, "shared"),
                    (2, 5, SELECT), (3, 5, "third"), (4, 5, "shared"),
                    (1, 3, "second"), (2, 3, "shared"))
        leaves = [r for r in scan(raw)["leaves"] if r["symbol"].endswith("::shared")]
        self.assertCountEqual(
            [(r["region"], r["via"]["symbol"].split("::")[-1], r["stacks"]) for r in leaves],
            [("dispatch", "first", 2), ("dispatch", "second", 3), ("execute_selected", "third", 5)],
        )

    def test_leaf_totals_reconcile_per_region_across_windows(self):
        with tempfile.TemporaryDirectory() as temp:
            a, b, short = (Path(temp) / name for name in ("a", "b", "short"))
            a.write_text(TREE)
            b.write_text(TREE.replace("_platform_memcmp", "<deduplicated_symbol>")
                         .replace("(in libsystem_platform.dylib)", "(in verum)"))
            short.write_text(TREE.replace("10 _RN", "8 _RN"))
            result = summarize([a, b, short], 9)
            report = result["combined"]
            rows = report["leaves"]
            self.assertEqual(report["stacks"], 20)
            self.assertEqual(sum(r["stacks"] for r in rows), 20)
            self.assertEqual(sum(r["stacks"] for r in rows if r["leaf_region"] == "dispatch"),
                             report["dispatcher_leaf"])
            for region, count in report["deepest"].items():
                self.assertEqual(sum(r["stacks"] for r in rows if r["region"] == region), count)
            self.assertEqual(sum(r["stacks"] for r in rows if r["symbol"] == "<deduplicated_symbol>"), 2)
            self.assertEqual([r["stacks"] for r in rows if r["symbol"] == "verum_vbc::handle_call"], [2])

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
                     TREE.replace("Thread_2", "Thread_bad"),
                     TREE.replace("1000 __ulock_wait", "1000 Thread_3"),
                     TREE.replace("+ 2 verum", "+ 6 verum")):
            with self.subTest(data=data), self.assertRaises(ValueError):
                scan(data)

    def test_multiple_vms_and_independent_threads(self):
        tree = TREE.replace("__ulock_wait  (in libsystem_kernel.dylib)",
                            "verum_vbc::dispatch_loop_outcome  (in verum)")
        row = scan(tree)
        self.assertEqual(row["stacks"], 1010)
        self.assertEqual(row["dispatcher_leaf"], 1003)
        self.assertEqual(row["outcome"]["stacks"], 1010)
        self.assertEqual(row["outcome"]["nested_stacks"], 1)

    def test_overlapping_branches_repetitions_and_sibling_residuals(self):
        data = graph(
            (0, 31, LOOP),
            (1, 16, SELECT),
            (2, 14, VARIANT),
            (3, 11, VARIANT),
            (4, 8, SLOT),
            (5, 5, SLOT),
            (2, 1, SLOT),
            (1, 5, "extended::make_variant_typed"),
            (2, 3, "extended::finish_transient"),
            (3, 2, SLOT),
            (1, 7, "iteration::cycle::batch::run"),
            (2, 4, SLOT),
        )
        row = scan(data)
        self.assertEqual(row["stacks"], 32)
        self.assertEqual(sum(row["deepest"].values()), 32)
        outcome = row["outcome"]
        self.assertEqual(outcome["stacks"], 31)
        self.assertEqual(outcome["intersections"], {
            "execute_selected": 16, "make_variant": 19, "execute_slot": 15,
            "execute_selected+make_variant": 14, "make_variant+execute_slot": 10,
            "execute_selected+execute_slot": 9, "execute_selected+make_variant+execute_slot": 8,
        })
        self.assertEqual(outcome["exclusive"], {
            "execute_selected": 1, "make_variant": 3, "execute_slot": 4,
            "execute_selected+make_variant": 6, "make_variant+execute_slot": 2,
            "execute_selected+execute_slot": 1, "execute_selected+make_variant+execute_slot": 8,
            "none": 6,
        })
        self.assertEqual(sum(outcome["exclusive"].values()), 31)
        self.assertEqual(sum(outcome["paths"].values()), 31)
        self.assertEqual(outcome["paths"]["batch_run>execute_slot"], 4)
        self.assertEqual(outcome["paths"]["make_variant_typed>finish_transient>execute_slot"], 2)

    def test_innermost_outcome_never_joins_an_outer_selection_to_inner_reads(self):
        row = scan(graph((0, 11, LOOP), (1, 10, SELECT), (2, 9, LOOP), (3, 8, LOOP),
                         (4, 7, SLOT), (2, 1, VARIANT)))
        self.assertEqual(row["inclusive"]["execute_selected"], 10)
        outcome = row["outcome"]
        self.assertEqual(outcome["stacks"], 11)
        self.assertEqual(outcome["nested_stacks"], 9)
        self.assertEqual(outcome["intersections"]["execute_selected+execute_slot"], 0)
        self.assertEqual(outcome["paths"], {
            "none": 3, "execute_slot": 7, "execute_selected>make_variant_with": 1,
        })

    def test_raw_and_demangled_symbols_ignore_generic_arguments_closures_and_prefixes(self):
        prefix = "_RNvNtNtNtNtCs2LE17cmsqJe_9verum_vbc11interpreter14dispatch_table8handlers"
        raw = graph(
            (0, 9, LOOP),
            (1, 7, prefix.replace("_RN", "_RIN") +
             "8extended17make_variant_withNCNvNtB4_9iteration16execute_selecteds6_0NCB1E_s7_0EBa_"),
            (1, 1, prefix.replace("_RN", "_RNCN") + "9iteration16execute_selecteds6_0Bb_"),
            (1, 1, prefix + "8extended27validate_make_variant_typed"),
        )
        readable = graph((0, 9, LOOP), (1, 7, VARIANT + "::<" + SELECT + "::{closure#8}>"),
                         (1, 1, SELECT + "::{closure#8}"),
                         (1, 1, "extended::validate_make_variant_typed"))
        left, right = scan(raw), scan(readable)
        for result, spelling in [(left, prefix.replace("_RN", "_RIN")), (right, VARIANT)]:
            self.assertIn(spelling, result["leaves"][0]["symbol"])
            for frame in result["leaves"]:
                del frame["symbol"]
                if frame["via"]:
                    del frame["via"]["symbol"]
        self.assertEqual(left, right)
        self.assertEqual(scan(raw)["outcome"]["paths"], {"make_variant_with": 7, "none": 2})
        other = graph((0, 4, LOOP), (1, 2, "unrelated::execute_slot"),
                      (1, 1, SELECT + "_helper"), (1, 1, "transient::prepare::<" + SELECT + ">"))
        self.assertEqual(scan(other)["outcome"]["exclusive"]["none"], 4)

    def test_only_selected_image_counts_and_deduplicated_frames_are_visible(self):
        foreign = TREE.replace("::handle_call  (in verum)", "::handle_call  (in plugin)")
        self.assertNotIn("call", scan(foreign)["inclusive"])
        opaque = TREE.replace("verum_vbc::bound_protocol_method", "<deduplicated_symbol>")
        self.assertEqual(scan(opaque)["deduplicated_stacks"], 5)
        for bad in ("missing-image", "???  (in verum)", "0xdead  (in verum)"):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                scan(TREE.replace("verum_vbc::handle_call  (in verum)", bad))

    def test_candidate_lookup_and_planning_are_separate_from_consumption(self):
        row = scan(graph((0, 7, LOOP), (1, 4, "iteration::prepare_entry"),
                         (1, 2, "scalar_run::indexed_reads::field_candidate"),
                         (1, 1, "scalar_run::indexed_reads::execute")))
        self.assertEqual(row["outcome"]["paths"], {
            "prepare_entry": 4, "indexed_field_candidate": 2, "indexed_execute": 1,
        })
        self.assertEqual(row["outcome"]["exclusive"]["none"], 7)

    def test_probes_require_explicit_process_and_uuid_even_if_below_threshold(self):
        with tempfile.TemporaryDirectory() as temp:
            first, short = (Path(temp) / name for name in ("first", "short"))
            first.write_text(PROBE)
            short.write_text(PROBE.replace("10 _RN", "8 _RN"))
            options = dict(probe_image="scoped", image_uuid=UUID.lower())
            report = summarize([first, short], 9, **options)
            self.assertEqual((report["image"], report["role"]), ("scoped", "probe"))
            self.assertEqual(report["combined"]["outcome"], report["windows"][0]["outcome"])
            combined = summarize([first, short], 1, **options)["combined"]
            self.assertEqual(combined["outcome"]["stacks"], 18)
            self.assertEqual(combined["outcome"]["paths"], {"none": 18})
            self.assertEqual(combined["outcome"]["nested_stacks"], 2)
            for invalid in ({}, {"probe_image": "scoped"}, {"image_uuid": UUID},
                            {"probe_image": "scoped", "image_uuid": "ffff" + UUID[4:]}):
                with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                    summarize([first], 1, **invalid)
            for old, new in (("sampling scoped", "sampling verum"), ("[112]", "[113]"),
                             ("+scoped", "+verum"), ("Process: scoped", "Process: other"),
                             (UUID, UUID.replace("1", "2")), (UUID, "broken"),
                             ("(in scoped)", "(in verum)"), ("verum_vbc::handle_call  ", "???  ")):
                with self.subTest(old=old, new=new), self.assertRaises(ValueError):
                    short.write_text(PROBE.replace("10 _RN", "8 _RN").replace(old, new))
                    summarize([first, short], 9, **options)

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
