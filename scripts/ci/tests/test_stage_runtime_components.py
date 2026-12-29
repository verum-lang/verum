"""Staging is a byte-preserving operation and never executes input files."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import stage_runtime_components as package


class RuntimeComponents(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.output = self.root / "fresh runtime"
        self.files = {}
        for name in ("verum", "aot", "studio", "verify_worker", "vbca", "metadata"):
            source = self.root / ("input " + name)
            source.write_bytes(b"\xcf\xfa\xed\xfe\0" + name.encode() + b"\xff\n")
            self.files[name] = source

    def stage(self):
        return package.stage(self.output, **self.files)

    def test_component_combinations_survive_relocation(self):
        for suffix in ("", ".exe"):
            sources = self.files.copy()
            for name in ("verum", "aot", "studio", "verify_worker"):
                sources[name] = self.files[name].with_suffix(suffix)
                if suffix:
                    shutil.copyfile(self.files[name], sources[name])
            for mask in range(8):
                chosen = sources.copy()
                expected = {"verum" + suffix: "verum", "stdlib/runtime.vbca": "vbca",
                            "stdlib/runtime.core_metadata": "metadata"}
                for bit, (key, bin_name) in enumerate((("aot", "verum-aot"), ("studio", "verum-studio"), ("verify_worker", "verum-verify"))):
                    if mask & (1 << bit):
                        expected[f"{bin_name}{suffix}"] = key
                    else:
                        del chosen[key]
                staged = package.stage(self.output, **chosen)
                moved = self.root / f"offline {mask}{suffix}"
                self.output.rename(moved)
                checked = package.verify(moved, staged["manifest_sha256"])
                self.assertEqual(checked, staged)
                self.assertEqual(set(checked["files"]), set(expected))
                for rel, key in expected.items():
                    path = moved / rel
                    content = sources[key].read_bytes()
                    self.assertEqual(path.read_bytes(), content)
                    self.assertFalse(path.samefile(sources[key]))
                    self.assertEqual(checked["files"][rel], {
                        "bytes": len(content), "sha256": hashlib.sha256(content).hexdigest()})
                    if os.name != "nt" and not suffix and key in {"verum", "aot", "studio", "verify_worker"}:
                        self.assertEqual(path.stat().st_mode & 0o777, 0o755)

    def test_existing_output_is_never_replaced_or_cleaned(self):
        self.output.mkdir()
        with self.assertRaises(FileExistsError):
            self.stage()
        self.assertEqual(list(self.output.iterdir()), [])
        sentinel = self.output / "user-owned"
        sentinel.write_bytes(b"keep")
        with self.assertRaises(FileExistsError):
            self.stage()
        self.assertEqual(sentinel.read_bytes(), b"keep")

    def test_incomplete_staging_is_removed(self):
        self.files["studio"].write_bytes(b"")
        with self.assertRaisesRegex(ValueError, "empty"):
            self.stage()
        self.assertFalse(self.output.exists())
        self.files["studio"].unlink()
        with self.assertRaises(FileNotFoundError):
            self.stage()
        self.assertFalse(self.output.exists())

    def test_suffix_mismatch(self):
        self.files["studio"] = self.files["studio"].rename(self.root / "studio.exe")
        with self.assertRaisesRegex(ValueError, "suffix"):
            self.stage()
        self.assertFalse(self.output.exists())

    def test_exact_inventory_and_manifest(self):
        original = self.stage()
        for extra in ("unexpected", "stdlib/extra", "verum.exe", "verum-aot.exe"):
            path = self.output / extra
            path.write_bytes(b"extra")
            with self.assertRaises(ValueError):
                package.verify(self.output)
            path.unlink()
        for member in [*original["files"], "manifest.json"]:
            path = self.output / member
            content = path.read_bytes()
            path.write_bytes(bytes([content[0] ^ 1]) + content[1:])
            with self.assertRaises(ValueError):
                package.verify(self.output)
            path.unlink()
            with self.assertRaises((OSError, ValueError)):
                package.verify(self.output)
            path.write_bytes(content)
            if member.startswith("verum"):
                path.chmod(0o755)
        self.assertEqual(package.verify(self.output), original)

    def test_pinned_manifest_rejects_consistent_substitution(self):
        original = self.stage()
        self.files["aot"].write_bytes(b"replacement")
        second = self.root / "second"
        replacement = package.stage(second, **self.files)
        self.assertNotEqual(replacement["manifest_sha256"], original["manifest_sha256"])
        with self.assertRaisesRegex(ValueError, "identity"):
            package.verify(second, original["manifest_sha256"])

    @unittest.skipIf(os.name == "nt", "requires permission to create symlinks")
    def test_redirects_and_hard_links(self):
        self.files["studio"].unlink()
        self.files["studio"].symlink_to(self.files["verum"])
        with self.assertRaises(ValueError):
            self.stage()
        self.files["studio"].unlink()
        os.link(self.files["verum"], self.files["studio"])
        self.stage()
        path = self.output / "verum-studio"
        self.assertFalse(path.samefile(self.output / "verum"))
        path.unlink()
        os.link(self.output / "verum", path)
        with self.assertRaisesRegex(ValueError, "linked"):
            package.verify(self.output)
        path.unlink()
        path.symlink_to(self.output / "verum")
        with self.assertRaises(ValueError):
            package.verify(self.output)
        moved = self.output.rename(self.root / "moved")
        self.output.symlink_to(moved, target_is_directory=True)
        with self.assertRaises(ValueError):
            package.verify(self.output)
        with self.assertRaises(FileExistsError):
            self.stage()
        self.assertTrue((moved / "verum").exists())

    @unittest.skipIf(os.name == "nt", "POSIX mode bits and FIFO")
    def test_special_file_and_lost_executable_bit(self):
        self.stage()
        (self.output / "verum").chmod(0o644)
        with self.assertRaisesRegex(ValueError, "execute"):
            package.verify(self.output)
        self.files["studio"].unlink()
        os.mkfifo(self.files["studio"])
        with self.assertRaises(ValueError):
            package.stage(self.root / "new", **self.files)

    def test_command_line_and_digest(self):
        cmd = [sys.executable, "-B", package.__file__]
        result = subprocess.run(
            [*cmd, "stage", "--output", self.output, "--verum", self.files["verum"],
             "--vbca", self.files["vbca"], "--metadata", self.files["metadata"]],
            check=True, capture_output=True,
        )
        report = json.loads(result.stdout)
        digest = hashlib.sha256((self.output / "manifest.json").read_bytes()).hexdigest()
        self.assertEqual(report["manifest_sha256"], digest)
        check = [*cmd, "verify", self.output, "--manifest-sha256"]
        self.assertEqual(json.loads(subprocess.check_output([*check, digest])), report)
        rejected = subprocess.run([*check, "0" * 64], capture_output=True)
        self.assertEqual(rejected.returncode, 1)
        self.assertIn(b"identity mismatch", rejected.stderr)


if __name__ == "__main__":
    unittest.main()
