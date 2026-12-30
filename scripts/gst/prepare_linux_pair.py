#!/usr/bin/env python3
"""Build a candidate GST direct pair on an isolated, offline Ubuntu 24.04 runner.

Use a clean checkout of the reviewed revision and a prefilled Cargo cache.
The runner supplies the network boundary. This script never runs either
worker. Pass the manifest through independent review before check_linux_pair.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib

import check_linux_pair as pair
from check_replay import FINITE, GST_ELABORATOR, NATIVE, PI, require, same, sha
from linux_pair_policy import (CHECKER, CHECKER_INPUT_SHA256, LINUX, LOCK_SHA256, REVISION,
                               TOOLCHAIN, TOOLCHAIN_SHA256, TOOL_COMMITS, build_commands, check_versions)


NATIVE_INPUTS = ("admission.rs", "binders.rs", "limits.rs", "process.rs", "main.rs",
                 "derivation.rs", "proof_checker.rs", "proof_checker/head.rs",
                 "proof_checker/universe_offset.rs", "proof_checker_nbe.rs")
MANIFEST = "gst-verum-toolchain.json"


def run(root, env, *command):
    return subprocess.run(command, cwd=root, env=env, check=True, stdout=subprocess.PIPE,
                          text=True, encoding="utf-8").stdout.strip()


def check_checkout(root, env):
    def git(*args):
        return run(root, env, "git", "--no-optional-locks", "--no-replace-objects",
                   "-c", "core.fsmonitor=false", *args)

    same(git("rev-parse", "--show-toplevel"), str(root), "checkout root")
    same(git("rev-parse", "--verify", "HEAD"), REVISION, "reviewed Verum commit")
    require(not git("status", "--porcelain=v1", "--ignored=matching", "--untracked-files=normal",
                    "--ignore-submodules=none"), "dirty source, including ignored or untracked files")
    same(sha((root / "Cargo.lock").read_bytes()), LOCK_SHA256, "Cargo.lock")
    same(sha((root / "rust-toolchain.toml").read_bytes()), TOOLCHAIN_SHA256, "toolchain file")


def framed_sha256(parts):
    digest = hashlib.sha256()
    for part in parts:
        digest.update(len(part).to_bytes(8, "little"))
        digest.update(part)
    return digest.hexdigest()


def check_profiles(root):
    # Mirror only this revision's build.rs and admission::checker_identity.
    # Neither the worker nor a file from the delivery selects the identities.
    source = root / "crates/verum_source_proof"
    native = root / "crates/verum_proof"
    for path, expected in ((source / "src/scoped.rs", PI), (source / "src/finite.rs", FINITE),
                           (native / "src/admission.rs", NATIVE)):
        text = path.read_text(encoding="utf-8")
        same(re.findall(r'^pub const PROFILE: &str = "([^"]+)";$', text, re.M),
             [expected], f"{path.name} profile")

    version = tomllib.loads((native / "Cargo.toml").read_text(encoding="utf-8"))["package"]["version"]
    inputs = [NATIVE.encode(), version.encode()]
    inputs.extend((native / "src" / name).read_bytes() for name in NATIVE_INPUTS)
    same(framed_sha256(inputs), CHECKER_INPUT_SHA256, "native checker inputs")

    files = [root / "grammar/verum.ebnf", source / "build.rs"]
    for name in ("source_proof", "fast_parser", "ast", "lexer", "common", "diagnostics"):
        package = root / "crates" / f"verum_{name}"
        files.append(package / "Cargo.toml")
        files.extend((package / "src").rglob("*.rs"))
    digest = framed_sha256(part for path in sorted(files)
                           for part in (path.relative_to(root).as_posix().encode(), path.read_bytes()))
    same(digest, GST_ELABORATOR, "source elaborator")


def tool_versions(root, env):
    versions = {tool: run(root, env, "rustup", "run", TOOLCHAIN, tool, "-Vv") for tool in TOOL_COMMITS}
    check_versions(versions, cross=False)
    return versions


def prepare(checkout, output):
    host = pair.host_version()
    root = checkout.resolve(strict=True)
    output = output.parent.resolve(strict=True) / output.name
    require(not output.is_relative_to(root) and not os.path.lexists(output),
            "output must be a new directory outside the checkout")
    env = {key: os.environ[key] for key in ("HOME", "PATH", "RUSTUP_HOME", "CARGO_HOME")
           if key in os.environ}
    env.update(LC_ALL="C", CARGO_NET_OFFLINE="true", RUSTUP_AUTO_INSTALL="0",
               GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull)
    check_checkout(root, env)
    check_profiles(root)
    versions = tool_versions(root, env)
    with tempfile.TemporaryDirectory(dir=output.parent, prefix=".verum-pair-") as tmp:
        target = Path(tmp) / "target"
        env.update(CARGO_TARGET_DIR=str(target), TMPDIR=tmp)
        commands = build_commands()
        for command in commands:
            run(root, env, *command)
            check_checkout(root, env)
        check_profiles(root)

        package = Path(tmp) / "candidate"
        binaries = package / "bin"
        binaries.mkdir(parents=True)
        digests = {}
        for name in (pair.SOURCE, pair.NATIVE):
            path = target / "release" / name
            require(path.is_file() and not path.is_symlink()
                    and 0 < path.stat().st_size <= pair.MAX_WORKER_BYTES, f"invalid build output: {name}")
            shutil.copy(path, binaries / name)
            with (binaries / name).open("rb") as stream:
                digests[name] = hashlib.file_digest(stream, "sha256").hexdigest()
        pin = dict(schema="gst-verum-toolchain/1", profile=NATIVE, checker=CHECKER,
                   source_sha256=digests[pair.SOURCE], native_sha256=digests[pair.NATIVE])
        pair.check_inputs(binaries, pin, GST_ELABORATOR)
        abi = {name: pair.inspect(binaries / name, host) for name in digests}
        data = (json.dumps(pin, indent=2, sort_keys=True) + "\n").encode()
        (package / MANIFEST).write_bytes(data)
        receipt = dict(schema=LINUX, qualification="pending",
                       workers_executed=False, revision=REVISION, cargo_lock_sha256=LOCK_SHA256,
                       toolchain=TOOLCHAIN, toolchain_sha256=TOOLCHAIN_SHA256, versions=versions,
                       target=pair.TARGET, host_glibc=host, commands=commands, abi=abi,
                       source_profiles=[PI, FINITE], elaborator=GST_ELABORATOR,
                       checker_input_sha256=CHECKER_INPUT_SHA256, manifest_sha256=sha(data), pin=pin)
        (package / "preparation.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n",
                                                   encoding="utf-8")
        require(not os.path.lexists(output), "output appeared during preparation")
        package.rename(output)
    return receipt


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path, help="isolated checkout of " + REVISION)
    parser.add_argument("--output", required=True, type=Path, help="new directory with a writable parent")
    args = parser.parse_args()
    try:
        print(json.dumps(prepare(args.checkout, args.output)))
    except (OSError, ValueError, KeyError, subprocess.SubprocessError, pair.InspectionError) as error:
        sys.exit(f"Linux proof pair preparation failed: {error}")
