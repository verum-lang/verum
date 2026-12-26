#!/usr/bin/env python3
"""Exercise a trusted modular installation after relocation on its host.

Never run binaries from an untrusted archive. The manifest detects changes to
the package but is only authoritative when its digest comes from the release.
"""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from check_packaged_script import check_script
from stage_runtime_components import DATA, verify


def run(binary, root, *args, path=None):
    env = dict(HOME=str(root), USERPROFILE=str(root), TMPDIR=str(root),
               TEMP=str(root), TMP=str(root), NO_COLOR="1", RAYON_NUM_THREADS="1",
               TOKIO_WORKER_THREADS="1", PATH=str(root if path is None else path))
    if os.name == "nt":
        env["SystemRoot"] = os.environ["SystemRoot"]
    return subprocess.run([binary, *args], cwd=root, env=env, timeout=180,
                          stdin=subprocess.DEVNULL, capture_output=True, text=True)


def require(result, success, *, output=None, diagnostic=None):
    if ((result.returncode == 0) != success or result.returncode < 0
            or (output is not None and result.stdout != output)
            or (diagnostic is not None and diagnostic not in result.stderr)
            or "panicked at" in result.stderr):
        raise RuntimeError(f"unexpected component result: {result}")


def check(installation, digest, scratch):
    manifest = verify(installation, digest)
    suffix = ".exe" if os.name == "nt" else ""
    relocated = scratch / "Relocated Verum"
    shutil.copytree(installation, relocated)
    verify(relocated, manifest["manifest_sha256"])
    binary = relocated / ("verum" + suffix)
    native = relocated / ("verum-aot" + suffix)
    studio = relocated / ("verum-studio" + suffix)
    # Run in an empty project with no tools on PATH. In particular a global
    # installation must not mask an omitted companion executable.
    root = scratch / "project"
    root.mkdir()
    check_script(binary, str(scratch))
    info = run(binary, root, "info", "--llvm")
    require(info, True)
    if "External component: verum-aot" not in info.stdout:
        raise RuntimeError("expected a runtime without an embedded LLVM backend")
    script = root / "entry with spaces.vr"
    script.write_text('fn main() { println("runtime"); }\n', encoding="utf-8")
    for _ in range(2):
        require(run(binary, root, "run", "--interp", script), True, output="runtime\n")

    # Keep the same HOME and source after filling the cache. An altered SDK
    # must never provide even one instruction or diagnostic from its payload.
    for relative in DATA:
        component = relocated / relative
        with component.open("r+b") as handle:
            offset = component.stat().st_size // 2
            handle.seek(offset)
            original = handle.read(1)
            handle.seek(offset)
            handle.write(bytes([original[0] ^ 1]))
        rejected = run(binary, root, "run", "--interp", script)
        require(rejected, False, output="", diagnostic=component.name)
        if rejected.returncode != 74:
            raise RuntimeError(f"expected a normal SDK admission error: {rejected}")
        shutil.copyfile(installation / relative, component)

    installed = native.is_file()
    if installed:
        # Verify that an incompatible request is refused before producing
        # user-visible output, even by an otherwise matching native worker.
        require(run(native, root, "--verum-aot-v1=" + "0" * 64,
                    "run", "--aot", script), False, output="", diagnostic="verum-aot")
        # Keep the platform toolchain available to the native linker.
        require(run(binary, root, "run", "--aot", script, path=os.environ.get("PATH")),
                True, output="runtime\n")
        native.rename(root / native.name)
    require(run(binary, root, "run", "--aot", script), False,
            output="", diagnostic="verum-aot")
    # Substituting the launcher for the worker must not start a process loop.
    shutil.copy2(binary, native)
    require(run(binary, root, "run", "--aot", script), False,
            output="", diagnostic="lacks native code generation")
    native.unlink()
    if installed:
        (root / native.name).rename(native)
    if studio.exists():
        # Supply a wrong SDK identity before any listener can be opened.
        version = run(binary, root, "--version")
        require(version, True)
        require(run(studio, root, "--from-verum-v1", version.stdout.split()[1], "bad", "0"),
                False, output="", diagnostic="different standard libraries")
    require(run(binary, root, "run", "--interp", script), True, output="runtime\n")
    verify(relocated, manifest["manifest_sha256"])
    verify(installation, manifest["manifest_sha256"])
    return dict(manifest_sha256=manifest["manifest_sha256"], native_execution=installed,
                studio_identity_rejection=studio.is_file(), corrupt_files_rejected=len(DATA))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("installation", type=Path)
    parser.add_argument("--manifest-sha256", required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="verum-qualification-") as temp:
        print(json.dumps(check(args.installation.absolute(), args.manifest_sha256, Path(temp))))
