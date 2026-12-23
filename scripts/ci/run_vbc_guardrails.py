"""Run the full verum_vbc --tests selection in bounded linker batches on CI."""

import json
import os
from pathlib import Path
import subprocess
import sys


BATCH_SIZE = 16


def selection(package):
    """Use Cargo discovery, including auto-discovered and feature-gated tests."""
    targets = []
    for target in package["targets"]:
        if not target["test"]:
            continue
        kind, = target["kind"]
        if kind not in ("lib", "bin", "test", "example", "bench"):
            raise ValueError(f"Unhandled test target: {target}")
        targets.append((kind, target["name"]))
    if ("lib", "verum_vbc") not in targets or not any(k == "test" for k, _ in targets):
        raise ValueError("Expected both library and integration tests for verum_vbc")
    if len(set(targets)) != len(targets):
        raise ValueError("Duplicate test target")
    return targets


def run_batch(package_id, batch, root):
    args = ["cargo", "test", "--locked", "-p", "verum_vbc", "--features", "codegen,ffi",
            "--message-format=json-render-diagnostics"]
    for kind, name in batch:
        args.append("--" + kind)
        if kind != "lib":
            args.append(name)

    artifacts = {}
    finished = False
    with subprocess.Popen(args, stdout=subprocess.PIPE) as cargo:
        for line in cargo.stdout:
            # After the build Cargo forwards arbitrary libtest output, including JSON.
            if finished:
                sys.stdout.buffer.write(line)
                continue
            event = json.loads(line)
            if event["reason"] == "build-finished":
                finished = event["success"]
            elif (event["reason"] == "compiler-artifact" and event["package_id"] == package_id
                  and event["profile"]["test"] and event["executable"]):
                target = event["target"]
                kind, = target["kind"]
                key = (kind, target["name"])
                if key in artifacts or event["executable"] not in event["filenames"]:
                    raise RuntimeError(f"Ambiguous test output for {key}")
                artifacts[key] = Path(event["executable"])
        if cargo.wait():
            raise SystemExit(cargo.returncode)

    if not finished or artifacts.keys() != set(batch):
        raise RuntimeError(f"Cargo test target mismatch: {set(batch) ^ artifacts.keys()}")
    # Validate the whole batch first. Preserve dependency libraries, build scripts,
    # and the outputs of failed batches. Never infer file names from a glob.
    for path in artifacts.values():
        if (root not in path.parents or path.resolve(strict=True) != path
                or not path.is_file() or not os.access(path, os.X_OK)):
            raise RuntimeError(f"Unexpected test executable: {path}")
    for path in artifacts.values():
        path.unlink()


def main():
    root = Path(os.environ["CARGO_TARGET_DIR"]).resolve(strict=True)
    if root.parent != Path(os.environ["RUNNER_TEMP"]).resolve() or not root.name.startswith("vbc."):
        raise ValueError("Expected a private vbc.* target directory under RUNNER_TEMP")
    metadata = json.loads(subprocess.check_output(
        ["cargo", "metadata", "--locked", "--no-deps", "--format-version", "1"]))
    package, = [p for p in metadata["packages"] if p["name"] == "verum_vbc"]
    targets = selection(package)
    for offset in range(0, len(targets), BATCH_SIZE):
        batch = targets[offset:offset + BATCH_SIZE]
        print(f"verum_vbc targets {offset + 1}–{offset + len(batch)} of {len(targets)}", flush=True)
        run_batch(package["id"], batch, root)


if __name__ == "__main__":
    main()
