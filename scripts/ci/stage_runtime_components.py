#!/usr/bin/env python3
"""Stage or verify a relocatable Verum host, optional workers and runtime data.

Keep the reported manifest digest outside the package to authenticate later
copies. Binary signing, host ABI checks and worker handshakes are separate gates.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import stat
import sys


MANIFEST = "manifest.json"
DATA = ("stdlib/runtime.vbca", "stdlib/runtime.core_metadata")
WORKERS = ("verum-aot", "verum-studio", "verum-verify")


def _plain(path: Path, *, directory=False, installed=False) -> os.stat_result:
    info = path.lstat()
    reparse = getattr(info, "st_file_attributes", 0) & stat.FILE_ATTRIBUTE_REPARSE_POINT
    expected = stat.S_ISDIR if directory else stat.S_ISREG
    if reparse or not expected(info.st_mode):
        raise ValueError(f"expected plain {'directory' if directory else 'file'}: {path}")
    # Cargo outputs may be hard-linked. Staging must break those links.
    if installed and info.st_nlink != 1:
        raise ValueError(f"linked package member: {path}")
    return info


def _transfer(path: Path, *, dest: Path | None = None, executable=False) -> dict:
    before = _plain(path, installed=dest is None)
    if not before.st_size:
        raise ValueError(f"empty component: {path}")
    if dest is None and os.name != "nt":
        if before.st_mode & (stat.S_ISUID | stat.S_ISGID):
            raise ValueError(f"privileged package member: {path}")
        should_run = executable and path.suffix != ".exe"
        if should_run and not before.st_mode & stat.S_IXUSR:
            raise ValueError(f"missing execute permission: {path}")
    digest = hashlib.sha256()
    size = 0
    flags = os.O_RDONLY | getattr(os, "O_BINARY", 0)
    flags |= getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
    with os.fdopen(os.open(path, flags), "rb") as source:
        opened = os.fstat(source.fileno())
        if not os.path.samestat(before, opened) or not stat.S_ISREG(opened.st_mode):
            raise ValueError(f"component replaced: {path}")
        sink = dest.open("xb") if dest is not None else None
        try:
            for chunk in iter(lambda: source.read(1024 * 1024), b""):
                size += len(chunk)
                if size > before.st_size:
                    raise ValueError(f"component grew: {path}")
                digest.update(chunk)
                if sink is not None:
                    sink.write(chunk)
        finally:
            if sink is not None:
                sink.close()
        after = _plain(path, installed=dest is None)
        if (not os.path.samestat(before, after) or size != before.st_size
                or size != after.st_size or before.st_mtime_ns != after.st_mtime_ns):
            raise ValueError(f"component changed: {path}")
    if dest is not None:
        # Preserve signed Mach-O bytes. Never strip, re-sign or rewrite a worker.
        dest.chmod(0o755 if executable else 0o644)
    return {"bytes": size, "sha256": digest.hexdigest()}


def _manifest(files: dict) -> bytes:
    data = {"schema": "verum-runtime-components/1", "files": files}
    return (json.dumps(data, sort_keys=True, separators=(",", ":")) + "\n").encode()


def verify(root: Path, manifest_sha256: str | None = None) -> dict:
    _plain(root, directory=True)
    names = {entry.name for entry in root.iterdir()}
    suffix = ".exe" if "verum.exe" in names else ""
    executables = {"verum" + suffix}
    executables.update(worker + suffix for worker in WORKERS if worker + suffix in names)
    if names != executables | {"stdlib", MANIFEST}:
        raise ValueError(f"unexpected or missing runtime members in {root}")
    _plain(root / "stdlib", directory=True)
    if {entry.name for entry in (root / "stdlib").iterdir()} != {Path(n).name for n in DATA}:
        raise ValueError(f"unexpected or missing stdlib members in {root}")
    # Never interpret paths supplied by a mutable manifest. Reconstruct the
    # canonical inventory from the fixed layout and compare its exact bytes.
    actual = _transfer(root / MANIFEST)
    if manifest_sha256 is not None and actual["sha256"] != manifest_sha256:
        raise ValueError(f"manifest identity mismatch in {root}")
    files = {name: _transfer(root / name, executable=name in executables)
             for name in sorted(executables.union(DATA))}
    if hashlib.sha256(_manifest(files)).hexdigest() != actual["sha256"]:
        raise ValueError(f"manifest does not match the files in {root}")
    return {"manifest_sha256": actual["sha256"], "files": files}


def stage(output: Path, verum: Path, vbca: Path, metadata: Path,
          aot: Path | None = None, studio: Path | None = None,
          verify_worker: Path | None = None) -> dict:
    _plain(output.parent, directory=True)
    suffix = ".exe" if verum.suffix.lower() == ".exe" else ""
    inputs = {"verum" + suffix: verum, DATA[0]: vbca, DATA[1]: metadata}
    for name, worker in zip(WORKERS, (aot, studio, verify_worker)):
        if worker is not None:
            if (worker.suffix.lower() == ".exe") != bool(suffix):
                raise ValueError(f"mixed executable suffixes: {verum}, {worker}")
            inputs[name + suffix] = worker
    for source in inputs.values():
        _plain(source.parent, directory=True)
        _plain(source)
    # mkdir reserves this exact destination exclusively, even for an empty
    # pre-existing directory. No existing package is ever updated in place.
    output.mkdir(mode=0o700)
    try:
        (output / "stdlib").mkdir()
        files = {name: _transfer(source, dest=output / name, executable=name not in DATA)
                 for name, source in inputs.items()}
        manifest = _manifest(files)
        with (output / MANIFEST).open("xb") as stream:
            stream.write(manifest)
        checked = verify(output, hashlib.sha256(manifest).hexdigest())
        output.chmod(0o755)
        return checked
    except BaseException:
        shutil.rmtree(output)
        raise


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    commands = parser.add_subparsers(dest="command", required=True)
    create = commands.add_parser("stage", allow_abbrev=False)
    for name in ("output", "verum", "vbca", "metadata", "aot", "studio", "verify"):
        create.add_argument("--" + name, type=Path, required=name not in {"aot", "studio", "verify"})
    check = commands.add_parser("verify", allow_abbrev=False)
    check.add_argument("directory", type=Path)
    check.add_argument("--manifest-sha256")
    args = parser.parse_args()
    try:
        if args.command == "stage":
            result = stage(args.output, args.verum, args.vbca, args.metadata,
                           args.aot, args.studio, args.verify)
        else:
            result = verify(args.directory, args.manifest_sha256)
    except (OSError, ValueError) as error:
        print(f"runtime package: {error}", file=sys.stderr)
        return 1
    print(json.dumps(result, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
