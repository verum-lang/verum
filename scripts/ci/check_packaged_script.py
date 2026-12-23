#!/usr/bin/env python3
"""Execute a trusted release asset on its build host before upload."""

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import tempfile
import zipfile

from check_host_tls_dependencies import InspectionError, packaged_binary

# gcd runs a library body. A built-in print alone cannot exercise the bake.
SCRIPT = """#!/usr/bin/env verum
mount core.math.integers.{gcd};
mount core.shell.script.{args};
let words = args();
let n = gcd(54, 24);
println(f"{words[0]} {n}");
"""


def check(asset: Path):
    with packaged_binary(asset, runnable=True) as binary, tempfile.TemporaryDirectory() as scratch:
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

        def run(source):
            script.write_bytes(source.encode("utf-8"))
            return subprocess.run(
                [binary, script, "hello, script"], env=env, cwd=cwd, stdin=subprocess.DEVNULL,
                capture_output=True, encoding="utf-8", timeout=120,
            )

        good = run(SCRIPT)
        if good.returncode != 0 or good.stdout != "hello, script 6\n" or good.stderr:
            raise RuntimeError(f"packaged script failed: {good}")

        # Edit the same file. Replaying the previous bytecode must also fail.
        bad = run(SCRIPT.replace("{n}", "{typo}"))
        errors = re.findall(r"^error(?:<([^>]+)>)?: (.*)$", bad.stderr, re.MULTILINE)
        sites = re.findall(r"^[ \t]*--> (.+):(\d+):(\d+)$", bad.stderr, re.MULTILINE)
        if (bad.returncode != 1 or bad.stdout
                or errors != [("E100", "unbound variable: typo"), ("", "compilation failed with 1 error")]
                or len(sites) != 1 or sites[0][1:] != ("6", "23")
                or not Path(sites[0][0]).samefile(script)):
            raise RuntimeError(f"expected one E100 at {script}:6:23, got {bad}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("asset", type=Path)
    args = parser.parse_args()
    try:
        check(args.asset)
    except (InspectionError, OSError, RuntimeError, subprocess.SubprocessError,
            tarfile.TarError, UnicodeError, zipfile.BadZipFile) as error:
        sys.exit(f"{args.asset}: {error}")
    print(f"{args.asset}: packaged script output and E100 at 6:23 verified")


if __name__ == "__main__":
    main()
