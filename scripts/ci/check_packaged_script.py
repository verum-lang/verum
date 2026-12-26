#!/usr/bin/env python3
"""Execute a trusted release asset on its build host before upload."""

import argparse
import hashlib
import json
import mmap
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import tempfile
import zipfile

from archive_inspection import inspect_archive
from check_archive_panic_stubs import stubs
from check_archive_runtime_gaps import MARKER as RUNTIME_MARKER, MESSAGE as RUNTIME_MESSAGE
from check_archive_size import check_size
from check_host_tls_dependencies import InspectionError, digest, packaged_binary
from check_release_assets import release_channel
from summarize_stdlib_build import summarize

# gcd runs a library body. A built-in print alone cannot exercise the bake.
SCRIPT = """#!/usr/bin/env verum
mount core.math.integers.{gcd};
mount core.shell.script.{args};
let words = args();
let n = gcd(54, 24);
println(f"{words[0]} {n}");
"""


def check_script(binary: Path, scratch: str, *, version: str | None = None):
    root = Path(scratch).resolve()
    cwd, home = root / "empty", root / "home"
    cwd.mkdir()
    home.mkdir()
    script = root / "user script.vr"
    # No SDK overrides, loader paths, checkout tools or inherited script cache.
    env = {key: str(home) for key in ("HOME", "USERPROFILE", "LOCALAPPDATA", "APPDATA")}
    env.update(PATH=str(binary.parent), TEMP=str(root), TMP=str(root), TMPDIR=str(root),
               NO_COLOR="1", RAYON_NUM_THREADS="1", TOKIO_WORKER_THREADS="1")
    if os.name == "nt":
        env["SystemRoot"] = os.environ["SystemRoot"]

    def invoke(*args):
        return subprocess.run(
            [binary, *args], env=env, cwd=cwd, stdin=subprocess.DEVNULL,
            capture_output=True, encoding="utf-8", timeout=120,
        )

    if version is not None:
        actual = invoke("--version")
        if actual.returncode or actual.stderr or actual.stdout != f"verum {version}\n":
            raise RuntimeError(f"packaged CLI does not match version {version}: {actual}")

    def run(source):
        script.write_bytes(source.encode("utf-8"))
        return invoke(script, "hello, script")

    good = run(SCRIPT)
    if good.returncode != 0 or good.stdout != "hello, script 6\n" or good.stderr:
        raise RuntimeError(f"packaged script failed: {good}")

    # Edit the same file. Replaying the previous bytecode must also fail.
    bad = run(SCRIPT.replace("{n}", "{typo}"))
    errors = re.findall(r"^error(?:<([^>]+)>)?: (.*)$", bad.stderr, re.MULTILINE)
    sites = re.findall(r"^[ \t]*--> (.+):(\d+):(\d+)$", bad.stderr, re.MULTILINE)
    # CliError::CompilationFailed exits with 101. Panic exits can share
    # that number, so require the diagnostic to finish normally as well.
    if (bad.returncode != 101 or bad.stdout
            or not bad.stderr.rstrip().endswith("error: compilation failed with 1 error")
            or re.search(r"^thread .* panicked at", bad.stderr, re.MULTILINE)
            or errors != [("E100", "unbound variable: typo"), ("", "compilation failed with 1 error")]
            or len(sites) != 1 or sites[0][1:] != ("6", "23")
            or not Path(sites[0][0]).samefile(script)):
        raise RuntimeError(f"expected one E100 at {script}:6:23, got {bad}")


def check_bake(asset: Path, archive: Path, log: Path):
    # The producer's archive ID belongs to the compiler's receipt protocol.
    # It is distinct from the SHA-256 of the actual bytes published below.
    lines = archive.with_suffix(".vbca.receipt").read_text(encoding="utf-8").splitlines()
    targets = [line[7:] for line in lines if line.startswith("target=")]
    archives = [line[8:] for line in lines if line.startswith("archive=")]
    if (not lines or lines[0] != "verum-stdlib-bake-v2"
            or len(targets) != 1 or not targets[0] or len(archives) != 1
            or not asset.name.endswith(("-" + targets[0] + ".tar.gz", "-" + targets[0] + ".zip"))):
        raise ValueError("invalid bake receipt or wrong target for package")
    with log.open(encoding="utf-8", errors="replace") as stream:
        status, message = summarize(stream, expected_archive=archives[0])
    if status:
        raise ValueError(message)
    stem = asset.name.removesuffix(".zip").removesuffix(".tar.gz")
    if not stem.startswith("verum-"):
        raise ValueError("invalid package name")
    tag = stem[len("verum-"):].removesuffix("-" + targets[0])
    if tag != "dev":
        release_channel(tag)
    return archives[0], None if tag == "dev" else tag[1:]


def check_embedding(binary: Path, archive: Path, root: Path, archive_id: str):
    if check_size(archive.stat().st_size):
        raise ValueError("stdlib archive outside the release size limits")
    payload = archive.read_bytes()
    with binary.open("rb") as stream, mmap.mmap(stream.fileno(), 0, access=mmap.ACCESS_READ) as image:
        offset = image.find(payload)
    if offset < 0:
        raise ValueError("packaged executable does not embed this stdlib archive")

    # Decode the exact bytes we located. The script check already ran without
    # a sibling archive. The decoder comes from the package, never from PATH.
    snapshot = root / "runtime.vbca"
    snapshot.write_bytes(payload)
    _, rows = inspect_archive(snapshot, str(binary), expected_archive=archive_id)
    if failures := stubs(rows):
        raise ValueError(f"panic stubs in shipped archive: {sorted(failures)}")
    _, rows = inspect_archive(snapshot, str(binary), marker=RUNTIME_MARKER, expected_archive=archive_id)
    for owner, _, text in rows:
        if RUNTIME_MESSAGE.fullmatch(text):
            raise ValueError(f"unavailable runtime operation in {owner}: {text}")
    return {
        "archive_sha256": hashlib.sha256(payload).hexdigest(),
        "archive_bytes": len(payload), "archive_offset": offset,
        "panic_stubs": 0, "runtime_gaps": 0,
    }


def check(asset: Path, archive: Path, log: Path):
    archive_id, version = check_bake(asset, archive, log)
    with packaged_binary(asset, runnable=True) as binary, tempfile.TemporaryDirectory() as scratch:
        check_script(binary, scratch, version=version)
        embedding = check_embedding(binary, archive, Path(scratch), archive_id)
        return {
            "schema": 1, "asset": asset.name, "asset_sha256": digest(asset),
            "binary_sha256": digest(binary), **embedding,
            "unavailable_operations": 0, "affected_modules": 0,
            "script": "pass", "diagnostic": "E100",
        }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("asset", type=Path)
    parser.add_argument("--archive", required=True, type=Path)
    parser.add_argument("--build-log", required=True, type=Path)
    args = parser.parse_args()
    try:
        report = check(args.asset, args.archive, args.build_log)
        with args.asset.with_name(args.asset.name + ".stdlib.json").open("x", encoding="utf-8") as stream:
            json.dump(report, stream, indent=2)
            stream.write("\n")
    except (InspectionError, OSError, RuntimeError, subprocess.SubprocessError,
            tarfile.TarError, ValueError, zipfile.BadZipFile) as error:
        sys.exit(f"{args.asset}: {error}")
    print(f"{args.asset}: embedded stdlib, packaged script output and E100 at 6:23 verified")


if __name__ == "__main__":
    main()
