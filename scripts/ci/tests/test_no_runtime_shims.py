"""Exercise the actual source inventory with an empty, private index."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[3]
CHECK = ROOT / "scripts/ci/check_no_runtime_shims.sh"


class NativeSourceBoundary(unittest.TestCase):
    def test_only_the_reviewed_llvm_binding_is_admitted(self):
        git_dir = subprocess.check_output(
            ["git", "rev-parse", "--absolute-git-dir"], cwd=ROOT, text=True
        ).strip()
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            env = dict(os.environ, GIT_DIR=git_dir, GIT_WORK_TREE=directory,
                       GIT_INDEX_FILE=str(root / "empty-index"))

            def check():
                return subprocess.run(
                    ["bash", str(CHECK)], cwd=root, env=env, text=True, capture_output=True
                )

            wrappers = root / "crates/llvm/verum_llvm_sys/wrappers"
            wrappers.mkdir(parents=True)
            (wrappers / "subtarget.cpp").touch()
            accepted = check()
            self.assertEqual(accepted.returncode, 0, accepted.stderr)

            rejected = [
                wrappers / "runtime.cpp",
                root / "crates/verum_vbc/subtarget.cpp",
                root / "core/math/implementation.bc",
                root / "crates/verum_codegen/runtime.o",
            ]
            for path in rejected:
                path.parent.mkdir(parents=True, exist_ok=True)
                path.touch()
            denied = check()
            self.assertEqual(denied.returncode, 1, denied.stderr)
            for path in rejected:
                self.assertIn(str(path.relative_to(root)), denied.stderr)


if __name__ == "__main__":
    unittest.main()
