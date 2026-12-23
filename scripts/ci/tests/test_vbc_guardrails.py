"""Coverage and cleanup contracts for the bounded verum_vbc CI gate."""

import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import run_vbc_guardrails as gate


class Guardrails(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.root = Path(scratch.name).resolve() / "vbc.private"
        self.root.mkdir()
        self.batch = [("lib", "verum_vbc"), ("test", "new_gated")]
        self.artifacts = []
        for kind, name in self.batch:
            path = self.root / (name + "-012345")
            path.touch(mode=0o755)
            self.artifacts.append({
                "reason": "compiler-artifact", "package_id": "vbc",
                "target": {"kind": [kind], "name": name}, "profile": {"test": True},
                "executable": str(path), "filenames": [str(path)],
            })

    def invoke(self, events, status=0):
        with patch.object(gate.subprocess, "Popen") as launch, patch.object(sys, "stdout"):
            process = launch.return_value.__enter__.return_value
            process.stdout = io.BytesIO(b"".join(json.dumps(e).encode() + b"\n" for e in events))
            process.wait.return_value = process.returncode = status
            gate.run_batch("vbc", self.batch, self.root)
            return launch.call_args.args[0]

    def test_each_target_runs_once_even_if_last_batch_is_short(self):
        targets = [dict(a["target"], test=True) for a in self.artifacts]
        targets.extend(dict(kind=["test"], name=f"auto_{i}", test=True)
                       for i in range(gate.BATCH_SIZE * 2 - 1))
        package = {"id": "vbc", "name": "verum_vbc", "targets": targets}
        env = {"RUNNER_TEMP": str(self.root.parent), "CARGO_TARGET_DIR": str(self.root)}
        with patch.dict(gate.os.environ, env), patch.object(sys, "stdout"), \
             patch.object(gate.subprocess, "check_output", return_value=json.dumps({"packages": [package]})), \
             patch.object(gate, "run_batch") as run:
            gate.main()
        batches = [call.args[1] for call in run.call_args_list]
        self.assertEqual([len(b) for b in batches], [gate.BATCH_SIZE, gate.BATCH_SIZE, 1])
        self.assertEqual([key for batch in batches for key in batch], gate.selection(package))

    def test_discovers_new_targets_and_preserves_features(self):
        targets = [dict(a["target"], test=True) for a in self.artifacts]
        targets[-1]["required-features"] = ["codegen"]
        targets.append(dict(kind=["bench"], name="unrelated", test=False))
        self.assertEqual(gate.selection({"targets": targets}), self.batch)
        other = self.root / "unrelated"
        other.touch(mode=0o755)
        event = dict(self.artifacts[-1], executable=str(other), filenames=[str(other)])
        args = self.invoke([dict(event, package_id="dependency"), *self.artifacts,
                            {"reason": "build-finished", "success": True}, event])
        self.assertIn("--locked", args)
        self.assertEqual(args[args.index("--features") + 1], "codegen,ffi")
        self.assertEqual(args[-3:], ["--lib", "--test", "new_gated"])
        self.assertEqual(list(self.root.iterdir()), [other])

    def test_errors_never_clean_a_partial_or_failed_batch(self):
        done = {"reason": "build-finished", "success": True}
        with self.assertRaisesRegex(SystemExit, "101"):
            self.invoke([*self.artifacts, done], status=101)
        with self.assertRaises(RuntimeError):
            self.invoke([self.artifacts[0], done])
        with self.assertRaises(RuntimeError):
            self.invoke(self.artifacts)
        self.assertEqual(len(list(self.root.iterdir())), 2)

    def test_outside_paths_and_symlinks_rejected_before_any_removal(self):
        outside = self.root.parent / "another-job"
        outside.touch(mode=0o755)
        link = self.root / "link"
        link.symlink_to(outside)
        for path in [outside, link]:
            event = dict(self.artifacts[-1], executable=str(path), filenames=[str(path)])
            with self.assertRaises(RuntimeError):
                self.invoke([self.artifacts[0], event, {"reason": "build-finished", "success": True}])
            self.assertTrue(Path(self.artifacts[0]["executable"]).exists())
            self.assertTrue(path.exists())


if __name__ == "__main__":
    unittest.main()
