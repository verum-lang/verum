#!/usr/bin/env python3
"""Exercise the stdlib gates from another directory with a controlled decoder."""

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

CI = Path(__file__).resolve().parents[1]
MAKEFILE = CI.parents[1] / "Makefile"
SIZE = CI / "check_archive_size.py"
PANIC = CI / "check_archive_panic_stubs.py"
RUNTIME = CI / "check_archive_runtime_gaps.py"
RUNTIME_MARKER = "implemented"
MIB = 1024 * 1024
REPORT = dict(is_stdlib=True, module_count=2, modules_scanned=2,
              string_count=5, match_count=0, matches=[])
BOOTSTRAP = "verum_stdlib_precompiler: 3 modules, 12 functions in 1.234s, 1234 bytes\n"
CLI_BANNER = "         \x1b[1;36m-->\x1b[0m Precompiling stdlib to VBC archive\n"
CLI_TOTALS = ("\x1b[1mModules compiled\x1b[0m 3\nFunctions compiled 12\n"
              "Archive size 1234 bytes\n    Duration 1.23s\n")
CLI_COUNT = "\x1b[1mModules with unavailable operations\x1b[0m {}\n"
# Three source sites exercise the count of two distinct lexical owners.
SITES = [
    dict(function="first", module="core.alpha", offset=17, operation='@intrinsic("test.first")'),
    dict(function="second", module="core.alpha", offset=43, operation='@intrinsic("test.second")'),
    dict(function="third", module="core.beta", offset=19, operation="@builtin_missing"),
]


def roster(affected, operations):
    report = dict(affected_modules=affected, operations=operations)
    return "[stdlib-unavailable] " + json.dumps(report, separators=(",", ":")) + "\n"


class ArchiveInspectionTests(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory(prefix="archive gates ")
        self.addCleanup(scratch.cleanup)
        self.cwd = Path(scratch.name).resolve()
        self.target = self.cwd / "private target"
        self.archive = self.target / "precompiled-stdlib" / "runtime.vbca"
        self.archive.parent.mkdir(parents=True)
        self.resize(6 * MIB)
        self.env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1",
                        CARGO_TARGET_DIR=self.target.name, VERUM_BIN=sys.executable)
        # With Python as the selected decoder, vbc-version is its script.
        # Rust's vbc_version_archive tests cover real compressed members.
        self.decoder = self.cwd / "vbc-version"
        self.reply(REPORT)

    def resize(self, size):
        with self.archive.open("wb") as file:
            file.truncate(size)

    def reply(self, report, extra="", *, marker="compiled to panic-stub:"):
        self.decoder.write_text(
            "import sys\n"
            f"assert sys.argv[2:] == ['--find-strings', {marker!r}]\n"
            "with open('calls', 'a') as log: print(sys.argv[1], file=log)\n"
            f"{extra}\n"
            f"print({json.dumps(report)!r})\n",
            encoding="utf-8",
        )

    def command(self, *args):
        return subprocess.run(
            list(args), cwd=self.cwd, env=self.env, stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT, text=True, timeout=30,
        )

    def test_runtime_markers_are_distinct_from_sites_and_members(self):
        msg = "TEST_POOL is not implemented in this runtime"
        delayed = "tensor-level test() is not yet implemented — see tests"
        rows = [dict(module="math", id=4, text=msg),
                dict(module="other", id=4, text=msg),
                dict(module="math", id=200, text=delayed),
                dict(module="math", id=100, text="Example: " + msg)]
        self.reply({**REPORT, "string_count": 8, "match_count": len(rows), "matches": rows},
                   marker=RUNTIME_MARKER)
        source = self.cwd / "core"
        source.mkdir()
        (source / "math.vr").write_text(
            f'fn a() {{\n    panic("{msg}")\n}}\n'
            f'fn b() {{\n    panic("{msg}");\n}}\n// panic("{msg}")\n'
        )
        result = self.command(sys.executable, RUNTIME, "--source", source, "--check")
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn("distinct operations=2, archive members=2", result.stdout)
        self.assertIn("tensor-level test() [math]", result.stdout)
        self.assertIn("no matching source line", result.stdout)
        self.assertIn("math.vr:2, math.vr:5", result.stdout)
        self.assertNotIn("math.vr:7", result.stdout)
        self.assertIn("TEST_POOL [math, other]", result.stdout)
        # A missing source hint cannot turn a marker in the binary into a pass.
        self.assertEqual(self.command(sys.executable, RUNTIME, "--check").returncode, 1)
        report = self.command("make", "-f", MAKEFILE, "report-archive-runtime-gaps")
        self.assertEqual(report.returncode, 0, report.stdout)
        self.assertIn("::warning::", report.stdout)
        gate = self.command("make", "-f", MAKEFILE, "check-archive-runtime-gaps")
        self.assertNotEqual(gate.returncode, 0, gate.stdout)
        self.assertIn("distinct operations=2, archive members=2", gate.stdout)

    def test_qualified_runtime_marker_is_not_hidden_by_member_name(self):
        operation = "core.math.internal.MLIR_EMIT"
        rows = [dict(module="other", id=7, text=operation + " is not implemented in this runtime")]
        self.reply({**REPORT, "match_count": 1, "matches": rows}, marker=RUNTIME_MARKER)
        result = self.command(sys.executable, RUNTIME, "--check")
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn(operation + " [other]", result.stdout)

    def test_formatted_fragments_and_system_errors_remain_visible_for_review(self):
        rows = [
            dict(module="os", id=4, text="ENOSYS: Function not implemented"),
            dict(module="lib", id=8, text="lib: write is not yet implemented (bytes="),
            dict(module="lib", id=99, text="unimplemented"),
        ]
        self.reply({**REPORT, "match_count": len(rows), "matches": rows}, marker=RUNTIME_MARKER)
        result = self.command(sys.executable, RUNTIME, "--check")
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertIn("distinct operations=0", result.stdout)
        self.assertIn("manual review (2 strings)", result.stdout)
        self.assertIn("'lib' string 8", result.stdout)
        self.assertIn("ENOSYS", result.stdout)

    def test_runtime_markers_reject_partial_or_unrelated_scans(self):
        for bad in (dict(modules_scanned=1),
                    dict(match_count=1, matches=[
                        dict(module="other", id=4, text="compiled to panic-stub: bad")
                    ])):
            self.reply({**REPORT, **bad}, marker=RUNTIME_MARKER)
            result = self.command(sys.executable, RUNTIME)
            self.assertEqual(result.returncode, 2, result.stdout)
            self.assertNotIn("distinct operations=0", result.stdout)
            gate = self.command("make", "-f", MAKEFILE, "check-archive-runtime-gaps")
            self.assertNotEqual(gate.returncode, 0, gate.stdout)
            self.assertIn("cannot verify runtime markers", gate.stdout)
        self.reply(REPORT, marker=RUNTIME_MARKER)
        gate = self.command("make", "-f", MAKEFILE, "check-archive-runtime-gaps")
        self.assertEqual(gate.returncode, 0, gate.stdout)
        self.assertIn("distinct operations=0, archive members=0", gate.stdout)
        clean = self.command(sys.executable, RUNTIME, "--check")
        self.assertEqual(clean.returncode, 0, clean.stdout)
        self.assertNotIn("::warning::", clean.stdout)

    def test_release_summary_reports_operation_counts_separately_from_stubs(self):
        tool = CI / "summarize_stdlib_build.py"
        build = self.cwd / "cargo.log"
        summary = self.cwd / "summary.md"
        archive = "ab" * 32
        counts = (f"warning: verum_compiler@0.1.0: Stdlib availability archive={archive} "
                  "unavailable_operations=210 affected_modules=28\n")
        end = "    Finished `release` profile [optimized + debuginfo] target(s) in 2.18s\n"
        build.write_text("0 panic-stub(s)\n" + counts + end)
        output = self.command(sys.executable, tool, build, "--summary", summary)
        self.assertEqual(output.returncode, 0, output.stdout)
        self.assertIn("::warning::Incomplete", output.stdout)
        self.assertIn("210 unavailable operations in 28 modules", summary.read_text())
        self.assertIn(archive, summary.read_text())
        self.assertEqual(self.command(sys.executable, tool, build, "--check").returncode, 1)
        clean = counts.replace("=210 ", "=0 ").replace("=28\n", "=0\n")
        for prefix in ("", "       Fresh verum_compiler v0.1.0\n"):
            build.write_text(prefix + clean + end)
            result = self.command(sys.executable, tool, build, "--check")
            self.assertEqual(result.returncode, 0, result.stdout)
            self.assertIn("zero unavailable operations", result.stdout)
            self.assertIn("report-archive-runtime-gaps", result.stdout)
            self.assertIn("separate client tests", result.stdout)

    def test_release_summary_rejects_a_previous_or_absent_archive_even_with_counts(self):
        tool = CI / "summarize_stdlib_build.py"
        build = self.cwd / "cargo.log"
        summary = self.cwd / "summary.md"
        prefix = "warning: verum_compiler@0.1.0: "
        counts = (prefix + "Stdlib availability archive=" + "b7" * 32
                  + " unavailable_operations=0 affected_modules=0\n")
        end = "    Finished `release` profile [optimized + debuginfo] target(s) in 115m 19s\n"
        stale = ("verum_stdlib_precompiler exited with exit status: 1. "
                 "Using STALE stdlib because VERUM_ALLOW_STALE_STDLIB is set.")
        for warning, reason in (
            (stale, "previous"),
            (stale.replace("exited with exit status: 1", "invocation failed: unavailable"), "previous"),
            ("Source-only stdlib bootstrap: automatic refresh disabled and no matching "
             "stdlib receipt and checksum", "no embedded archive"),
            ("core/ directory not found — embedded stdlib disabled", "no embedded archive"),
        ):
            with self.subTest(warning=warning):
                build.write_text(prefix + warning + "\n" + counts + end, encoding="utf-8")
                summary.write_text("")
                output = self.command(sys.executable, tool, build, "--check", "--summary", summary)
                self.assertEqual(output.returncode, 2, output.stdout)
                self.assertIn("::warning::Unknown", output.stdout)
                self.assertIn(reason, summary.read_text())
                self.assertNotIn("zero unavailable operations", summary.read_text())

        # A matching cache hit and unrelated diagnostics do not invalidate a receipt.
        build.write_text("warning: other@0.1.0: " + stale + "\n" + prefix
                         + "Stdlib precompile cache HIT (blake3 1234567890abcdef)\n"
                         + counts + end)
        okay = self.command(sys.executable, tool, build, "--check")
        self.assertEqual(okay.returncode, 0, okay.stdout)
        self.assertIn("zero unavailable operations", okay.stdout)

    def test_release_summary_never_turns_missing_or_contradictory_evidence_into_zero(self):
        tool = CI / "summarize_stdlib_build.py"
        build = self.cwd / "cargo.log"
        end = "    Finished `release` profile [optimized] target(s) in 2s\n"
        line = ("warning: verum_compiler@1.0.0: Stdlib availability archive=" + "0" * 64
                + " unavailable_operations=0 affected_modules=0\n")
        missing = self.command(sys.executable, tool, build, "--check")
        self.assertEqual(missing.returncode, 2)
        for report in (
            "", end, line, end + line, line + end + end, line * 2 + end,
            line.replace("=0", "=unknown") + end, line.replace("0" * 64, "short") + end,
            line.replace("verum_compiler@", "other@") + end,
            line.replace("modules=0", "modules=1") + end,
            line.replace("operations=0", "operations=1") + end,
            line.replace("=0", "=2").replace("modules=2", "modules=3") + end,
            line.replace("=0", "=18446744073709551616") + end,
            line.replace("=0", "=-1") + end,
        ):
            with self.subTest(report=report):
                build.write_text(report)
                output = self.command(sys.executable, tool, build, "--check")
                self.assertEqual(output.returncode, 2, output.stdout)
                self.assertIn("Unknown", output.stdout)
                self.assertNotIn("zero unavailable operations", output.stdout)


    def test_private_target_and_explicit_overrides(self):
        self.env.update(VERUM_BIN="missing-decoder")
        for gate in (SIZE, PANIC):
            result = self.command(sys.executable, gate, "--verum", sys.executable)
            self.assertEqual(result.returncode, 0, result.stdout)
            self.assertIn("decoded 2/2 modules", result.stdout)
        other = self.cwd / "selected archive.vbca"
        self.archive.rename(other)
        result = self.command(sys.executable, SIZE, other.name, "--verum", sys.executable, "--check")
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertEqual((self.cwd / "calls").read_text().splitlines(),
                         [str(self.archive), str(self.archive), str(other)])

    def test_only_a_private_target_can_supply_the_decoder_implicitly(self):
        self.env.pop("VERUM_BIN")
        # A conflicting installed version must never validate this build.
        (self.cwd / "verum").symlink_to(sys.executable)
        self.env["PATH"] = str(self.cwd)
        for target in ("", str(CI.parents[1] / "target"), self.target.name):
            self.env["CARGO_TARGET_DIR"] = target
            result = self.command(sys.executable, SIZE, self.archive)
            self.assertEqual(result.returncode, 2, result.stdout)
            self.assertIn("VERUM_BIN", result.stdout)
        self.assertFalse((self.cwd / "calls").exists())
        binary = self.target / "release" / ("verum.exe" if os.name == "nt" else "verum")
        binary.parent.mkdir()
        binary.symlink_to(sys.executable)
        result = self.command(sys.executable, SIZE, "--check")
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertEqual((self.cwd / "calls").read_text().strip(), str(self.archive))

    def test_selected_cargo_binary_implies_its_own_archive(self):
        self.env.pop("CARGO_TARGET_DIR")
        for profile, name in (("debug", "verum"), ("release", "verum.exe")):
            binary = self.target / profile / name
            binary.parent.mkdir()
            binary.symlink_to(sys.executable)
            result = self.command(sys.executable, SIZE, "--verum", binary.relative_to(self.cwd), "--check")
            self.assertEqual(result.returncode, 0, result.stdout)
        # No guessing the repository's shared archive for a standalone CLI.
        result = self.command(sys.executable, SIZE)
        self.assertEqual(result.returncode, 2, result.stdout)
        self.assertIn("explicit archive path", result.stdout)
        self.env.pop("VERUM_BIN")
        result = self.command(sys.executable, SIZE)
        self.assertEqual(result.returncode, 2, result.stdout)
        self.assertIn("private CARGO_TARGET_DIR", result.stdout)
        self.assertEqual((self.cwd / "calls").read_text().splitlines(), [str(self.archive)] * 2)

    def test_rejects_bad_decoder_or_incomplete_scan_at_a_valid_size(self):
        for gate in (SIZE, PANIC):
            for case, message in (
                ("raise SystemExit(4)", "decoder exited with 4"),
                ("raise SystemExit(0)", "Expecting value"),
                ("open(sys.argv[1], 'w').close()", "archive changed"),
            ):
                self.resize(6 * MIB)
                self.reply(REPORT, case)
                result = self.command(sys.executable, gate)
                self.assertEqual(result.returncode, 2, result.stdout)
                self.assertIn(message, result.stdout)
            self.resize(6 * MIB)
            for fields in ({"is_stdlib": False}, {"modules_scanned": 1}, {"matches": None}):
                self.reply({**REPORT, **fields})
                result = self.command(sys.executable, gate)
                self.assertEqual(result.returncode, 2, result.stdout)
            result = self.command(sys.executable, gate, "--verum", "missing-decoder")
            self.assertEqual(result.returncode, 2, result.stdout)
            self.assertIn("missing-decoder", result.stdout)
            # The decoder exists but cannot be launched.
            result = self.command(sys.executable, gate, "--verum", self.decoder)
            self.assertEqual(result.returncode, 2, result.stdout)
            self.assertIn(self.decoder.name, result.stdout)

    def test_make_refuses_a_failed_bake_even_with_a_same_named_file(self):
        (self.cwd / "check-bake-diagnostics").touch()
        log = self.cwd / "failed bake.log"
        log.write_text("verum_stdlib_precompiler: precompile_stdlib failed\n", encoding="utf-8")
        result = self.command("make", "-f", MAKEFILE, "check-bake-diagnostics", f"BAKE_LOG={log}")
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertIn("lacks a successful precompile summary", result.stdout)

    def test_completed_bake_refuses_even_previously_allowed_skips(self):
        log = self.cwd / "complete bake.log"
        summary = roster(0, []) + BOOTSTRAP
        for warning, status, message in (
            ("", 0, "stubbed function(s): 0"),
            ("[lenient] SKIP top-level fn id_geometric: missing body", 1, "NEW id_geometric"),
            ("[lenient] SKIP compose_geometric (bug-class): missing body", 1, "NEW compose_geometric"),
            ("FIELD-GUESS-HARD-1", 1, "FIELD-GUESS-HARD-1 rose to 1"),
            ("[lenient] SKIP unreadable", 2, "SKIP_NAME cannot read"),
        ):
            log.write_text(f"{warning}\n{summary}", encoding="utf-8")
            result = self.command(sys.executable, CI / "check_bake_diagnostics.py", log, "--check")
            self.assertEqual(result.returncode, status, result.stdout)
            self.assertIn(message, result.stdout)

    def bake(self, text, check):
        log = self.cwd / "precompile diagnostics.log"
        log.write_text(text, encoding="utf-8")
        args = ["--check"] if check else []
        return self.command(sys.executable, CI / "check_bake_diagnostics.py", log, *args)

    def test_unavailable_modules_fail_the_gate_but_allow_inspection(self):
        for affected, operations in ((0, []), (2, SITES)):
            report = roster(affected, operations)
            cli = CLI_BANNER + CLI_TOTALS + CLI_COUNT.format(affected)
            plain = cli.replace("\x1b[1;36m", "").replace("\x1b[1m", "").replace("\x1b[0m", "")
            for producer, text in (
                ("bootstrap", report + BOOTSTRAP),
                ("cli", cli),
                ("cli without colour", plain),
                ("verbose cli", cli + report),
            ):
                for check in (False, True):
                    with self.subTest(producer=producer, affected=affected, check=check):
                        result = self.bake(text, check)
                        expected = 1 if check and affected else 0
                        self.assertEqual(result.returncode, expected, result.stdout)
                        if affected:
                            self.assertIn("unavailable", result.stdout.lower())
                            self.assertRegex(result.stdout, rf"\b{affected}\b")

    def test_bake_requires_one_complete_consistent_availability_report(self):
        clean = roster(0, [])
        failures = roster(2, SITES)
        cli = CLI_BANNER + CLI_TOTALS
        count = CLI_COUNT.format(0)
        for reason, text in (
            ("missing bootstrap report", BOOTSTRAP),
            ("missing bootstrap totals", clean),
            ("late bootstrap report", BOOTSTRAP + clean),
            ("duplicate bootstrap report", clean + clean + BOOTSTRAP),
            ("duplicate bootstrap totals", clean + BOOTSTRAP + BOOTSTRAP),
            ("malformed JSON", "[stdlib-unavailable] {\n" + BOOTSTRAP),
            ("incomplete JSON", '[stdlib-unavailable] {"affected_modules":0}\n' + BOOTSTRAP),
            ("boolean module count", roster(False, []) + BOOTSTRAP),
            ("wrong operations type", roster(0, {}) + BOOTSTRAP),
            ("missing site owner", roster(1, [{}]) + BOOTSTRAP),
            ("false clean report", roster(0, SITES) + BOOTSTRAP),
            ("site count as module count", roster(3, SITES) + BOOTSTRAP),
            ("missing CLI banner", CLI_TOTALS + count),
            ("missing CLI count", cli + clean),
            ("early CLI count", CLI_BANNER + count + CLI_TOTALS),
            ("negative CLI count", cli + CLI_COUNT.format(-1)),
            ("duplicate CLI count", cli + count + count),
            ("duplicate CLI totals", cli + CLI_TOTALS + count),
            ("duplicate CLI report", cli + count + clean + clean),
            ("CLI hides unavailable sites", cli + count + failures),
            ("CLI contradicts empty roster", cli + CLI_COUNT.format(2) + clean),
            ("mixed producers", clean + BOOTSTRAP + cli + count),
        ):
            for check in (False, True):
                with self.subTest(reason=reason, check=check):
                    result = self.bake(text, check)
                    self.assertEqual(result.returncode, 2, result.stdout)

    def test_size_limits_inclusive_to_the_byte(self):
        for size, expected in ((5 * MIB - 1, 1), (5 * MIB, 0), (30 * MIB, 0), (30 * MIB + 1, 1)):
            self.resize(size)
            result = self.command(sys.executable, SIZE, "--check")
            self.assertEqual(result.returncode, expected, result.stdout)

    def test_make_defaults_and_joint_checks_decode_once(self):
        result = self.command("make", "-f", MAKEFILE, "check-archive-size")
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertIn(str(self.archive), result.stdout)
        other = self.cwd / "oversize archive.vbca"
        self.resize(31 * MIB)
        self.archive.rename(other)
        row = dict(module="core.math", id=4, text="[lenient] Functor.apply compiled to panic-stub: reason")
        self.reply({**REPORT, "match_count": 1, "matches": [row]})
        result = self.command("make", "-f", MAKEFILE, "-j2", "check-archive-panic-stubs",
                              "check-archive-size", f"ARCHIVE={other.name}", f"VERUM_BIN={sys.executable}")
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertIn("over the 30.0 MiB ceiling", result.stdout)
        self.assertIn("Functor.apply", result.stdout)
        self.assertEqual((self.cwd / "calls").read_text().splitlines(),
                         [str(self.archive), str(other)])


if __name__ == "__main__":
    unittest.main()
