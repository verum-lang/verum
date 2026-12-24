#!/usr/bin/env python3
"""Use the real report writers and a tiny non-runnable Linux release payload."""

import contextlib
import io
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import check_release_evidence as gate
import check_stdlib_sources as sources
import test_release_assets as fixtures


TAG = "v1.2.3"


def write(path, value):
    path.write_text(json.dumps(value), encoding="utf-8")


class ReleaseEvidence(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        root = Path(temp.name)
        self.core, self.dist, self.reports = root / "core", root / "dist", root / "reports"
        for directory in (self.core, self.dist, self.reports):
            directory.mkdir()
        self.manifest = root / "manifest.tsv"
        self.manifest.write_text("core/law.vr\tclean\t1\t0\t1\n")
        (self.core / "law.vr").write_text("theorem law(x: Int) ensures x + 0 == x proof by auto;")
        (self.core / "helper.vr").write_text("fn id(x: Int) -> Int ensures result == x { x }")
        (self.core / "plain.vr").write_text("fn inc(x: Int) -> Int { x + 1 }")
        for key, value in [("ROOT", str(root)), ("DEFAULT_MANIFEST", str(self.manifest))]:
            override = patch.object(gate.proofs, key, value)
            override.start()
            self.addCleanup(override.stop)

        self.archive = self.dist / f"verum-{TAG}-{gate.HOST}.tar.gz"
        self.package(fixtures.STDLIB)
        cli = root / "verum"
        with gate.assets.packaged_binary(self.archive) as binary:
            shutil.copyfile(binary, cli)
        self.source = self.reports / "sources.json"
        self.proof = self.reports / "proofs.json"
        with patch.object(sources, "check", return_value={"status": "passed", "exit_code": 0}):
            write(self.source, sources.scan(cli, self.core, 5))
        argv = ["proof_gate.py", "--strict", "--bin", str(cli), "--output", str(self.proof)]
        with patch.object(sys, "argv", argv), patch.object(gate.proofs, "run_one", self.export), \
                contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(gate.proofs.main(), 0)
        cli.unlink()  # the verifier path from the build is unavailable during publication

    def package(self, payload):
        fixtures.ReleaseAssets.write_package(
            self.archive, "ubuntu", fixtures.executable("ubuntu", "x86_64"), payload)
        package = gate.assets.verified_package(self.archive, "ELF", "x86_64")
        write(self.dist / "downloads.json", {
            "schema": 1, "tag": TAG, "channel": "stable",
            "downloads": [dict(package, triple=gate.HOST, experimental=False)],
        })

    @staticmethod
    def export(_binary, rel, _timeout, path):
        states = {"id": "proved"} if rel.endswith("helper.vr") else {
            "theorem law": "tactic_checked", "body": "proved"}
        tactics = len(states) - 1
        write(path, dict(total_functions=len(states), proved=1, tactic_checked=tactics,
                         failed=0, no_obligations=0, timeout=0, skipped=0, assumed=0,
                         admitted=0, results=[dict(function=k, status=v) for k, v in states.items()]))
        return gate.proofs.Report("clean", proved=1, tactics=tactics)

    def reject(self):
        with self.assertRaises((ValueError, OSError)):
            gate.check(TAG, self.dist, self.reports)

    def altered(self, path, change):
        original = path.read_bytes()
        data = json.loads(original)
        change(data)
        write(path, data)
        try:
            self.reject()
        finally:
            path.write_bytes(original)

    def test_accept_real_report_shapes_without_executing_payload(self):
        with patch("subprocess.Popen", side_effect=AssertionError("must not run child processes")):
            self.assertEqual(gate.check(TAG, self.dist, self.reports), (3, 2))

    def test_prerelease_skips_only_the_stable_requirement(self):
        missing = self.reports / "absent"
        self.assertIsNone(gate.check("v1.2.3-rc.1", missing, missing))
        with self.assertRaises(ValueError):
            gate.check("v1.2.3-00", missing, missing)
        with self.assertRaises(OSError):
            gate.check(TAG, self.dist, missing)

    def test_require_exact_regular_report_pair_and_unique_keys(self):
        extra = self.reports / "other.json"
        extra.touch()
        self.reject()
        extra.unlink()
        for path in (self.source, self.proof):
            backup = path.rename(self.core.parent / path.name)
            self.reject()
            path.symlink_to(backup)
            self.reject()
            path.unlink()
            path.write_text('{"complete":true,' + backup.read_text()[1:])
            self.reject()
            backup.replace(path)

    def test_reject_missing_duplicate_and_stale_rows(self):
        for path in (self.source, self.proof):
            for change in (
                lambda d: d.update(complete=False),
                lambda d: d.update(schema=True),
                lambda d: d.update(verum_sha256="0" * 64),
                lambda d: d["results"].pop(0),
                lambda d: d["results"].__setitem__(0, d["results"][1]),
                lambda d: d["results"][0].update(sha256="f" * 64),
                lambda d: d["results"][0].update(path="../other.vr"),
            ):
                with self.subTest(report=path.name, line=change.__code__.co_firstlineno):
                    self.altered(path, change)

    def test_complete_source_scan_can_still_fail(self):
        for change in (
            lambda d: d.update(statuses={"passed": 2, "diagnostic": 1}),
            lambda d: d.update(errors=["unreadable"]),
            lambda d: d.update(diagnostic_counts={"E100": 1}),
            lambda d: d["results"][0].update(status="diagnostic"),
            lambda d: d["results"][0].update(exit_code=False),
            lambda d: d["results"][0].update(exit_code=101),
        ):
            self.altered(self.source, change)

    def test_require_positive_named_strict_evidence_and_original_floors(self):
        for change in (
            lambda d: d.update(schema=1),
            lambda d: d["results"][0].pop("accepted"),
            lambda d: d["results"][0].update(accepted=False),
            lambda d: d["results"][0].update(accepted=1),
            lambda d: d.update(strict=False),
            lambda d: d.update(accepted=1),
            lambda d: d.update(accepted=False),
            lambda d: d.update(manifest_sha256="a" * 64),
            lambda d: d.update(core_sha256="b" * 64),
            lambda d: d["failure_breakdown"].update(failed=1),
            lambda d: d["results"][0].update(status="unverifiable"),
            lambda d: d["results"][0].update(problems=["missing"]),
            lambda d: d["results"][0].update(source_goals=[]),
            lambda d: d["results"][0].update(goals={"unrelated": "proved"}),
            lambda d: d["results"][0].update(goals={"id": "no_obligations"}),
            lambda d: d["results"][0].update(goals={"id": "assumed"}),
            lambda d: d["results"][0].update(proved=True),
            lambda d: d["results"][0].update(proved=2),
            lambda d: d["results"][1].update(proved=0, goals={"theorem law": "tactic_checked"}),
        ):
            with self.subTest(line=change.__code__.co_firstlineno):
                self.altered(self.proof, change)
        for field in ("skipped", "failed", "timeout", "assumed", "admitted"):
            self.altered(self.proof, lambda d: d["results"][0].update({field: 1}))

    def test_modified_checkout_or_manifest_invalidates_evidence(self):
        for path in (self.core / "plain.vr", self.core / "helper.vr", self.manifest):
            original = path.read_bytes()
            path.write_bytes(original + b"\n")
            self.reject()
            path.write_bytes(original)

    def test_replaced_qualified_archive_or_index_cannot_reuse_old_reports(self):
        self.altered(self.dist / "downloads.json", lambda d: d.update(downloads=[]))
        self.altered(self.dist / "downloads.json", lambda d: d.update(channel="prerelease"))
        self.package(b"new embedded stdlib")
        self.reject()


if __name__ == "__main__":
    unittest.main()
