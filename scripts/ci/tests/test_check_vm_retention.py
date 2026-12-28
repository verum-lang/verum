"""Check one-VM accounting independently of the Rust build and application sources."""

import contextlib
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import check_vm_retention as retention


PAYLOAD = "40c17b0efeaeb96abbc5ec341d32827cf5efd52cd7d72ab0b7534232012ffc56"
OUTPUT = b"fixture\xff\r\n"
STEPS = 88_902_780


def heap(live, objects, peak, count, size):
    return dict(allocated=live, object_count=objects, peak_bytes=peak,
                total_allocs=count, total_frees=count - objects, total_bytes=size,
                published_allocs=count, published_bytes=size, elided_allocs=0, elided_bytes=0,
                cbgr_validations=0, cbgr_failures=0, generation_mismatches=0,
                epoch_violations=0, collections=0)


def tables(entries, capacity):
    return {name: dict(entries=entries if name == "boxed_i64" else 0,
                       capacity_bytes=capacity if name == "boxed_i64" else 0)
            for name in ("boxed_i64", "boxed_i128", "thin_refs", "fat_refs")}


def measurement(i):
    # A measured 12-entry trace. Only timing and the application's stdout are synthetic.
    after = heap(1_403_256 + i * 1_351_931, 2070 + i * 1172, 2_343_073 + i * 1_351_931,
                 1_412_624 + i * 1_411_716, 64_617_484 + i * 64_565_727)
    return dict(
        payload_blake3=PAYLOAD, entry="@script", entry_index=19152, retained_image_facts=True,
        vbc_len=9_033_177, decoded_len=22_373_207, entries=12, invocation=i + 1,
        max_instructions=1_000_000_000, cumulative_limit=1_000_000_000 + i * STEPS,
        timeout_ms_per_invocation=300_000, ctor_instructions=2665, entry_instructions=STEPS,
        load_ns=5, load_cpu_ns=10, ctors_ns=1, ctors_cpu_ns=None,
        load_phases={k: dict(elapsed_ns=1, cpu_ns=2) for k in (
            "read_and_verify", "decompress", "decode_and_validate", "prepare_dispatch", "entry_and_vm")},
        execution_ns=200 + i, execution_cpu_ns=None,
        vm_heap=dict(after_ctors=heap(50_639, 887, 50_639, 898, 51_111), after_entry=after),
        thread_value_tables=dict(after_ctors=tables(1, 32), after_entry=tables(193, 2048)),
    )


def encoded(rows):
    return b"".join(json.dumps(row).encode() + b"\n" for row in rows)


def analyze(rows, stdout=OUTPUT * 12, **kwargs):
    stderr = rows if isinstance(rows, bytes) else encoded(rows)
    return retention.analyze(io.BytesIO(stderr), io.BytesIO(stdout), OUTPUT,
                             payload_blake3=PAYLOAD, entry="@script", **kwargs)


class Retention(unittest.TestCase):
    def setUp(self):
        self.rows = [measurement(i) for i in range(12)]

    def test_growth_from_first_entry_and_inclusive_limits(self):
        report = analyze(self.rows, max_growth_bytes=14_871_241, max_growth_objects=12_892)
        self.assertEqual(report["growth"], {"bytes": 14_871_241, "objects": 12_892})
        self.assertEqual(report["max_growth"], report["growth"])
        self.assertEqual(report["status"], "ok")
        self.assertEqual(report["samples"][0]["delta_bytes"], 1_352_617)
        self.assertEqual(report["samples"][1]["delta_objects"], 1172)
        self.assertEqual(report["samples"][-1]["table_entries"], 193)
        self.assertEqual(analyze(self.rows, max_growth_objects=12_891)["exceeded"], ["objects"])

    def test_growth_budget_applies_to_each_boundary(self):
        spike = self.rows[10]["vm_heap"]["after_entry"]
        spike["allocated"] += 1_500_000
        spike["peak_bytes"] = spike["allocated"]
        spike["object_count"] += 2000
        spike["total_frees"] -= 2000
        report = analyze(self.rows, max_growth_bytes=14_871_241, max_growth_objects=12_892)
        self.assertEqual(report["status"], "over_budget")
        self.assertEqual(report["exceeded"], ["bytes", "objects"])
        self.assertEqual(report["max_growth"], {"bytes": 15_019_310, "objects": 13_720})
        self.assertLess(report["samples"][-1]["delta_bytes"], 0)

    def test_two_entries_with_elided_pairs(self):
        rows = self.rows[:2]
        for i, row in enumerate(rows):
            row["entries"] = 2
            after = row["vm_heap"]["after_entry"]
            for unit, delta in (("allocs", i + 1), ("bytes", 32 * (i + 1))):
                after["elided_" + unit] = delta
                after["published_" + unit] -= delta
        self.assertEqual(analyze(rows, OUTPUT * 2, entries=2)["growth"]["bytes"], 1_351_931)
        after["elided_allocs"] = 0
        after["published_allocs"] = after["total_allocs"]
        with self.assertRaisesRegex(ValueError, "elided_allocs decreased"):
            analyze(rows, OUTPUT * 2, entries=2)

    def test_identity_steps_and_counter_mutations(self):
        for key, value in (
            ("payload_blake3", "a" * 64), ("entry", "other.main"), ("entry_index", 6),
            ("retained_image_facts", 1), ("entries", 13), ("invocation", 7), ("vbc_len", 4),
            ("decoded_len", 67_108_865), ("ctor_instructions", 0), ("entry_instructions", STEPS + 1),
            ("max_instructions", 0), ("cumulative_limit", 1_000_000_000),
            ("timeout_ms_per_invocation", 301_000), ("load_cpu_ns", 11), ("unknown", 1),
            ("vm_heap.after_ctors.allocated", 50_640), ("vm_heap.after_ctors.collections", False),
            ("vm_heap.after_ctors.cbgr_failures", 1), ("vm_heap.after_entry.generation_mismatches", 1),
            ("vm_heap.after_entry.epoch_violations", 1), ("vm_heap.after_entry.cbgr_failures", 1),
            ("vm_heap.after_entry.cbgr_validations", 0.0), ("vm_heap.after_entry.collections", 1 << 64),
            ("vm_heap.after_entry.total_allocs", -1), ("vm_heap.after_entry.total_bytes", 1),
            ("vm_heap.after_entry.allocated", 8), ("vm_heap.after_entry.total_frees", 3),
            ("vm_heap.after_entry.peak_bytes", 1 << 60), ("vm_heap.after_entry.peak_bytes", 0),
            ("thread_value_tables.after_entry.thin_refs.entries", 1),
            ("thread_value_tables.after_entry.boxed_i64.entries", 192),
            ("thread_value_tables.after_ctors.boxed_i64.entries", True),
        ):
            with self.subTest(key=key, value=value), self.assertRaises(ValueError):
                row = self.rows[5] = measurement(5)
                *path, field = key.split(".")
                for part in path:
                    row = row[part]
                row[field] = value
                analyze(self.rows)

    def test_inconsistent_transitions_even_with_balanced_snapshots(self):
        before, now = [row["vm_heap"]["after_entry"] for row in self.rows[:2]]
        now["total_frees"] = before["total_frees"]
        now["total_allocs"] = now["published_allocs"] = now["total_frees"] + now["object_count"]
        with self.assertRaisesRegex(ValueError, "freed"):
            analyze(self.rows)
        self.rows[1] = measurement(1)
        before["cbgr_validations"] = 1
        with self.assertRaisesRegex(ValueError, "cbgr_validations decreased"):
            analyze(self.rows)

    def test_consistent_but_untrusted_runs(self):
        for key, value in (("payload_blake3", "0" * 64), ("entry", "unrelated.main"),
                           ("entry_instructions", 0), ("ctor_instructions", 1_000_000_000 - STEPS + 1)):
            with self.subTest(key=key), self.assertRaises(ValueError):
                analyze([dict(row, **{key: value}) for row in self.rows])

    def test_peak_cannot_decrease_even_when_above_live_bytes(self):
        self.rows[0]["vm_heap"]["after_entry"]["peak_bytes"] = 4_000_000
        with self.assertRaisesRegex(ValueError, "peak_bytes decreased"):
            analyze(self.rows)

    def test_malformed_incomplete_or_mixed_runs(self):
        data = encoded(self.rows)
        for raw in (data[:-1], data + b"\n", data + data, b"[]\n", b"warning\n" + data,
                    b'{"invocation": 1,' + data[1:], encoded(self.rows[1:]),
                    encoded(self.rows[:-1]), encoded(self.rows[::-1])):
            with self.subTest(prefix=raw[:30]), self.assertRaises(ValueError):
                analyze(raw)
        for stdout in (OUTPUT * 11, OUTPUT * 12 + b"\n", OUTPUT * 4 + b"x" + OUTPUT * 8):
            with self.assertRaisesRegex(ValueError, "stdout"):
                analyze(self.rows, stdout)

    def test_cli_exit_codes(self):
        with tempfile.TemporaryDirectory() as temp:
            args = ["--payload-blake3", PAYLOAD, "--entry", "@script"]
            for name, data in (("stderr", encoded(self.rows)), ("stdout", OUTPUT * 12),
                               ("expected", OUTPUT)):
                path = Path(temp) / name
                path.write_bytes(data)
                args += ["--" + name, str(path)]
            for extra, code in (([], 0), (["--max-growth-bytes", "0"], 1),
                                (["--max-growth-objects", "-1"], 2), (["--entries", "257"], 2)):
                out = io.StringIO()
                with contextlib.redirect_stdout(out), contextlib.redirect_stderr(io.StringIO()):
                    self.assertEqual(retention.main(args + extra), code)
                if code == 2:
                    self.assertEqual(out.getvalue(), "")
                else:
                    self.assertEqual(json.loads(out.getvalue())["status"], "over_budget" if code else "ok")


if __name__ == "__main__":
    unittest.main()
