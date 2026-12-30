"""Exercise the byte-range CLI gate with the retention checker's existing fixture."""
import contextlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent), str(HERE)]
import check_byte_ranges as gate
import test_check_vm_retention as fixture


class ByteRanges(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.cli, self.probe = self.root / "verum", self.root / "probe"
        for path in (self.cli, self.probe):
            path.write_bytes(path.name.encode())

    def test_search_oracle_includes_empty_endpoints_and_embedded_nul(self):
        lines = gate.oracle().splitlines()
        self.assertEqual(len(lines), 231 * 4)
        empty = [b"true", b"true", b"0", b"20"]
        self.assertEqual(lines[:4], empty)
        self.assertEqual(lines[-4:], empty)
        self.assertEqual(lines[80:84], [b"true", b"true", b"0", b"0"])  # [0,20)
        self.assertEqual(lines[168:172], [b"false", b"false", b"2", b"16"])  # [2,3)

    def test_kmp_matches_at_the_boundary_and_an_absent_needle(self):
        lines = gate.kmp_oracle().splitlines()
        self.assertEqual(len(lines), 30)
        self.assertEqual(lines[12:21], [b"7", b"7", b"-1", b"8", b"8", b"-1", b"-1", b"-1", b"-1"])
        self.assertEqual(lines[21:], [b"11", b"16", b"-1", b"16", b"16", b"-1", b"8", b"8", b"1"])
        self.assertEqual(self.invoke(case="kmp", flat=True), (0, 2))
        self.assertEqual(self.invoke(case="kmp"), (1, 2))
        self.assertEqual(self.invoke(case="kmp", flat=True, false_hit=True), (2, 2))
        self.assertFalse((self.out / "report.json").exists())

    def invoke(self, *, meta=None, route=b"interpreter", wrong=False, mutate=False, fail=False, flat=False,
               case="ranges", false_hit=False):
        self.out = self.root / str(len(list(self.root.iterdir())))
        home = self.out / "home"
        image = home / ".verum/script-cache/item/cog.vbc"
        answer = gate.CASES[case]()
        entry = case + ".main"

        def capture(cmd, *, cwd, env, **kwargs):
            self.assertEqual((cwd, Path(env["HOME"])), (self.out, home))
            if cmd[0] == self.cli:
                self.assertEqual(cmd[1:], ["run", "--interp", case + ".vr"])
                source = cwd / (case + ".vr")
                image.parent.mkdir(parents=True)
                image.write_bytes(b"\x01\0\0\0\x10a")
                data = dict(source_path=str(source), source_len=source.stat().st_size,
                            payload_digest=list(bytes.fromhex(fixture.PAYLOAD)), vbc_len=6, decoded_len=1)
                data.update(meta or {})
                image.with_name("meta.toml").write_text("".join(f"{k}={json.dumps(v)}\n" for k, v in data.items()))
                return subprocess.CompletedProcess(cmd, 0, answer[:-1] if wrong else answer,
                                                   f"Running {case}.vr (".encode() + route + b")\n")
            self.assertEqual(cmd, [self.probe, "--entries", "2", image, fixture.PAYLOAD, "6", "1", entry])
            if fail:
                return subprocess.CompletedProcess(cmd, 3, b"", b"probe stopped")
            if mutate:
                image.write_bytes(b"\x01\0\0\0\x10b")
            rows = [dict(fixture.measurement(i), entry=entry, entries=2,
                         vbc_len=6, decoded_len=1) for i in range(2)]
            if flat:
                rows[1]["vm_heap"] = rows[0]["vm_heap"]
            second = answer.splitlines(keepends=True)
            if false_hit:
                # Keep the byte count unchanged. Only the second invocation
                # claims a match for the absent needle.
                second[18] = b"10\n"
            return subprocess.CompletedProcess(cmd, 0, answer + b"".join(second), fixture.encoded(rows))

        argv = ["check_byte_ranges", str(self.cli), str(self.probe), str(self.out), "--entries", "2"]
        if case != "ranges":
            argv.extend(["--case", case])
        with (patch.object(gate.subprocess, "run", side_effect=capture) as calls, patch.object(sys, "argv", argv),
              contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO())):
            return gate.main(), calls.call_count

    def test_valid_growth_has_a_report_and_strict_heap_and_table_budgets(self):
        for flat in (False, True):
            with self.subTest(flat=flat):
                self.assertEqual(self.invoke(flat=flat), (0 if flat else 1, 2))
                report = json.loads((self.out / "report.json").read_bytes())
                self.assertEqual(report["budgets"], dict(bytes=0, objects=0, table_entries=0, table_capacity_bytes=0))
                self.assertEqual(report["exceeded"], [] if flat else ["bytes", "objects"])

    def test_wrong_route_output_or_cache_never_reaches_replay(self):
        for kwargs in (dict(route=b"cached VBC"), dict(wrong=True), dict(meta={"source_path": str(self.cli)}),
                       dict(meta={"vbc_len": 7}), dict(meta={"decoded_len": 2}), dict(meta={"payload_digest": 32}),
                       dict(meta={"payload_digest": [True] * 32}), dict(meta={"payload_digest": [0] * 31})):
            with self.subTest(kwargs=kwargs):
                self.assertEqual(self.invoke(**kwargs), (2, 1))
                self.assertFalse((self.out / "report.json").exists())

    def test_changed_image_or_failed_probe_is_invalid_and_keeps_raw_output(self):
        self.assertEqual(self.invoke(mutate=True), (2, 2))
        self.assertFalse((self.out / "report.json").exists())
        self.assertEqual(self.invoke(fail=True), (2, 2))
        self.assertEqual((self.out / "vm.stderr").read_bytes(), b"probe stopped")
        self.assertFalse((self.out / "report.json").exists())


if __name__ == "__main__":
    unittest.main()
