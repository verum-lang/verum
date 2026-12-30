"""Synthetic offline controls. Never launch Git, Rust, readelf or either worker."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[1] / "gst")]
import prepare_linux_pair as prepare
from test_gst_linux_pair import READELF, fake_header


class Preparation(unittest.TestCase):
    def setUp(self):
        self.directory = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        self.root = self.directory / "checkout"
        self.root.mkdir()
        self.output = self.directory / "out"
        self.head, self.dirty = prepare.REVISION, ""
        self.builds = []
        self.fail_build = None
        self.tool_host = prepare.pair.TARGET
        self.enterContext(patch.object(prepare, "run", side_effect=self.command))
        self.enterContext(patch.object(prepare.pair, "host_version", return_value="2.39"))
        self.inspector = self.enterContext(patch.object(prepare.pair, "run_inspector", return_value=READELF))
        self.enterContext(patch.object(prepare.pair.gate, "invoke", side_effect=AssertionError("worker launched")))
        self.enterContext(patch.object(subprocess, "run", side_effect=AssertionError("process launched")))
        for filename, attr in (("Cargo.lock", "LOCK_SHA256"), ("rust-toolchain.toml", "TOOLCHAIN_SHA256")):
            data = filename.encode()
            (self.root / filename).write_bytes(data)
            self.enterContext(patch.object(prepare, attr, prepare.sha(data)))
        self.write_source_fixture()

    def write_source_fixture(self):
        native = self.root / "crates/verum_proof"
        native.mkdir(parents=True)
        (native / "Cargo.toml").write_text('[package]\nversion="0.1.0"')
        parts = [b"verum-native/1", b"0.1.0"]
        for name in prepare.NATIVE_INPUTS:
            path = native / "src" / name
            path.parent.mkdir(parents=True, exist_ok=True)
            data = b'pub const PROFILE: &str = "verum-native/1";' if name == "admission.rs" else name.encode()
            path.write_bytes(data)
            parts.append(data)
        self.enterContext(patch.object(prepare, "CHECKER_INPUT_SHA256", prepare.framed_sha256(parts)))
        files = {"grammar/verum.ebnf": b"grammar", "crates/verum_source_proof/build.rs": b"build",
                 "crates/verum_source_proof/src/scoped.rs": b'pub const PROFILE: &str = "verum-source-pi-id/1";',
                 "crates/verum_source_proof/src/finite.rs": b'pub const PROFILE: &str = "verum-source-finite/1";'}
        for name in ("source_proof", "lexer", "fast_parser", "common", "ast", "diagnostics"):
            files[f"crates/verum_{name}/Cargo.toml"] = name.encode()
        for name, data in files.items():
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        digest = prepare.framed_sha256(part for name in sorted(files) for part in (name.encode(), files[name]))
        self.enterContext(patch.object(prepare, "GST_ELABORATOR", digest))

    def command(self, root, env, *cmd):
        self.assertEqual(root, self.root)
        if cmd[0] == "git":
            if cmd[-1] == "--show-toplevel":
                return str(root)
            if cmd[-1] == "HEAD":
                return self.head
            if "status" in cmd and "--ignored=matching" in cmd:
                return self.dirty
        self.assertEqual(cmd[:3], ("rustup", "run", "nightly-2026-08-20"))
        if cmd[-1] == "-Vv":
            short = {"rustc": "f7d782a3b", "cargo": "514c56dd7"}[cmd[3]]
            return f"host: {self.tool_host}\ncommit-hash: {short}{'0' * 31}"
        self.assertEqual(cmd[3:5], ("cargo", "build"))
        self.builds.append((cmd, env.copy()))
        if cmd[-1] == self.fail_build:
            raise subprocess.CalledProcessError(101, cmd)
        out = Path(env["CARGO_TARGET_DIR"]) / "release" / cmd[-1]
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_bytes(fake_header() + cmd[-1].encode())
        out.chmod(0o700)

    def rejects_before_build(self, reason):
        with self.assertRaisesRegex(ValueError, reason):
            prepare.prepare(self.root, self.output)
        self.assertFalse(self.builds)
        self.assertFalse(self.output.exists())
        self.inspector.assert_not_called()

    def test_unsupported_host_cannot_start_even_the_git_checks(self):
        with patch.object(prepare.pair, "host_version", side_effect=ValueError("Ubuntu required")):
            self.rejects_before_build("Ubuntu required")
            prepare.run.assert_not_called()

    def test_wrong_revision_or_dirty_tree_never_starts_cargo(self):
        self.head = "0" * 40
        self.rejects_before_build("commit")
        self.head = prepare.REVISION
        for self.dirty in ("M changed", "?? extra", "!! ignored"):
            self.rejects_before_build("dirty")

    def test_lock_and_toolchain_drift_abort_early(self):
        for name, label in (("Cargo.lock", "Cargo.lock"), ("rust-toolchain.toml", "toolchain")):
            path = self.root / name
            path.write_bytes(b"changed")
            self.rejects_before_build(label)
            path.write_bytes(name.encode())
        self.tool_host = "aarch64-apple-darwin"
        self.rejects_before_build("unexpected rustc")

    def test_every_protocol_is_reviewed_before_build(self):
        for name in ("verum_source_proof/src/scoped.rs", "verum_source_proof/src/finite.rs",
                     "verum_proof/src/admission.rs"):
            path = self.root / "crates" / name
            original = path.read_bytes()
            path.write_text('pub const PROFILE: &str = "unknown";')
            self.rejects_before_build("profile mismatch")
            path.write_bytes(original)

    def test_matching_protocol_names_do_not_authorize_different_sources(self):
        for name, error in (("crates/verum_proof/src/proof_checker.rs", "checker inputs"),
                            ("grammar/verum.ebnf", "source elaborator")):
            path = self.root / name
            original = path.read_bytes()
            path.write_bytes(original + b"\n")
            self.rejects_before_build(error)
            path.write_bytes(original)

    def test_failure_of_either_build_leaves_no_candidate(self):
        for self.fail_build, attempts in (("verum-proof", 1), ("verum-source-replay", 2)):
            self.builds.clear()
            with self.assertRaises(subprocess.CalledProcessError):
                prepare.prepare(self.root, self.output)
            self.assertEqual(len(self.builds), attempts)
            self.assertEqual(list(self.directory.iterdir()), [self.root])
            self.inspector.assert_not_called()

    def test_source_change_after_first_build_prevents_second(self):
        with patch.object(prepare, "check_checkout", side_effect=[None, ValueError("dirty source")]):
            with self.assertRaisesRegex(ValueError, "dirty source"):
                prepare.prepare(self.root, self.output)
        self.assertEqual(len(self.builds), 1)
        self.assertFalse(self.output.exists())

    def test_unconfirmed_abi_prevents_delivery(self):
        self.inspector.side_effect = [READELF, prepare.pair.InspectionError("unavailable")]
        with self.assertRaises(prepare.pair.InspectionError):
            prepare.prepare(self.root, self.output)
        self.assertFalse(self.output.exists())

    def test_existing_or_nested_output_is_refused(self):
        for output in (self.root / "new", self.directory):
            with self.assertRaisesRegex(ValueError, "new directory outside"):
                prepare.prepare(self.root, output)
        self.assertFalse(self.builds)

    def test_only_two_frozen_builds_and_no_self_approval(self):
        with patch.dict(os.environ, CARGO_TARGET_DIR="/shared", RUSTFLAGS="inherited"):
            receipt = prepare.prepare(self.root, self.output)
        self.assertEqual([cmd[5:] for cmd, _ in self.builds], [
            ("--frozen", "--release", "-j", "1", "-p", "verum_proof", "--features", "process",
             "--bin", "verum-proof"),
            ("--frozen", "--release", "-j", "1", "-p", "verum_source_proof",
             "--bin", "verum-source-replay"),
        ])
        for _, env in self.builds:
            self.assertTrue(Path(env["CARGO_TARGET_DIR"]).is_relative_to(self.directory))
            self.assertEqual(env["CARGO_NET_OFFLINE"], "true")
            self.assertNotIn("RUSTFLAGS", env)
        self.assertEqual(json.loads((self.output / "preparation.json").read_bytes()), receipt)
        self.assertEqual(receipt["qualification"], "pending")
        self.assertIs(receipt["workers_executed"], False)
        manifest = (self.output / "gst-verum-toolchain.json").read_bytes()
        self.assertEqual(prepare.sha(manifest), receipt["manifest_sha256"])
        self.assertEqual(json.loads(manifest), receipt["pin"])
        self.assertEqual(set(receipt["pin"]), {"schema", "profile", "checker", "source_sha256", "native_sha256"})
        self.assertEqual({p.name for p in (self.output / "bin").iterdir()}, {"verum-source-replay", "verum-proof"})
        self.assertEqual(self.inspector.call_count, 2)


if __name__ == "__main__":
    unittest.main()
