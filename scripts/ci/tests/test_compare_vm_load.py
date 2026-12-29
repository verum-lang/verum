"""Single-entry paired load qualification without a Rust build or VM."""
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import compare_vm_load as load


class LoadComparison(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)

        def file(name, data):
            path = root / name
            path.write_bytes(data)
            return path, load.bench.digest(path)

        image, sha = file("image", b"\x01\0\0\0\x10a")
        answer, result = file("answer", b"ok\n")
        _, source = file("input", b"123")
        pin = dict(payload_blake3="f" * 64, image_sha256=sha, result=result,
                   inputs={"input": source}, vbc_len=6, decoded_len=1, entry="@script")
        self.args = dict(base=file("old", b"a"), candidate=file("new", b"b"),
                         manifest=file("manifest", json.dumps(pin).encode()),
                         image=image, expected=answer, app=root, rounds=2)

    def observe(self, args, app, home, timeout, **options):
        self.assertEqual([f.name for f in app.iterdir()], ["input"])
        self.assertEqual((app / "input").read_bytes(), b"123")
        self.assertNotEqual(app, home)
        old = Path(args[0]).name == "old"
        phases = {key: dict(cpu_ns=2, elapsed_ns=4) for key in load.vm.PHASES}
        phases["decompress"]["cpu_ns"] = 6 if old else 3
        empty = dict.fromkeys(load.vm.HEAP, 0)
        tables = {key: dict(entries=0, capacity_bytes=0) for key in load.vm.SLOTS}
        row = dict(payload_blake3=args[4], vbc_len=int(args[5]), decoded_len=int(args[6]),
                   entry=args[7], entries=1, invocation=1, retained_image_facts=True,
                   entry_index=2, entry_instructions=4, ctor_instructions=0,
                   max_instructions=10**9, cumulative_limit=10**9, timeout_ms_per_invocation=300000,
                   vm_heap=dict(after_ctors=empty, after_entry=empty),
                   thread_value_tables=dict(after_ctors=tables, after_entry=tables),
                   load_phases=phases, load_cpu_ns=14 if old else 11, load_ns=20,
                   ctors_ns=0, ctors_cpu_ns=None, execution_ns=1, execution_cpu_ns=0)
        return dict(rc=0, process_ms=10), b"ok\n", json.dumps(row).encode() + b"\n"

    def test_balanced_pairs_keep_zero_and_missing_clocks_distinct(self):
        with patch.object(load.bench, "observe", side_effect=self.observe) as observer:
            report = load.run(**self.args)
        launches = [Path(c.args[0][0]).name for c in observer.call_args_list]
        self.assertEqual(launches, ["old", "new", "new", "old"])
        stats = report["summary"]
        self.assertEqual(stats["decompress_cpu_ns"]["ratio"], 0.5)
        self.assertEqual(stats["load_cpu_ns"]["delta"], -3)
        self.assertIsNone(stats["ctors_cpu_ns"])
        self.assertEqual(stats["execution_cpu_ns"]["delta"], 0)
        self.assertIsNone(stats["execution_cpu_ns"]["ratio"])

    def test_unconfirmed_hashes_reject_before_launch(self):
        with patch.object(load.bench, "observe") as observer:
            for key in ("base", "candidate", "manifest", "expected", "image"):
                args = self.args.copy()
                args[key] = ((args[key][0], "0" * 64) if key in ("base", "candidate", "manifest")
                             else args["base"][0])
                with self.subTest(key=key), self.assertRaisesRegex(ValueError, "SHA-256"):
                    load.run(**args)
            observer.assert_not_called()

    def test_mismatched_probe_evidence_is_rejected(self):
        for field, value in (("payload_blake3", "0" * 64), ("entry_instructions", 5),
                             ("load_cpu_ns", 99), ("heap_census", {})):
            def changed(*args, **kw):
                process, out, err = self.observe(*args, **kw)
                row = json.loads(err)
                if Path(args[0][0]).name == "new":
                    row[field] = value
                return process, out, json.dumps(row).encode() + b"\n"

            with self.subTest(field=field), patch.object(load.bench, "observe", side_effect=changed):
                with self.assertRaises(ValueError):
                    load.run(**self.args)

    def test_fault_counters_are_opt_in(self):
        home = self.args["app"]
        for enabled in (True, False):
            stats, _, _ = load.bench.observe([sys.executable, "-I", "-c", "pass"], home,
                                             home, 10, record_faults=enabled)
            self.assertEqual(stats["rc"], 0)
            for key in ("minor_faults", "major_faults"):
                self.assertEqual(key in stats, enabled and hasattr(os, "wait4"))

    def test_candidate_replaced_after_launch_invalidates_comparison(self):
        def replace(*args, **kw):
            self.args["candidate"][0].write_bytes(b"replaced")
            return self.observe(*args, **kw)
        with patch.object(load.bench, "observe", side_effect=replace):
            with self.assertRaisesRegex(ValueError, "SHA-256"):
                load.run(**self.args)


if __name__ == "__main__":
    unittest.main()
