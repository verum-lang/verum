#!/usr/bin/env python3
"""Run the Darwin kqueue regression with a readable pipe on standard input."""

import argparse
from pathlib import Path
import subprocess
import sys
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("verum", type=Path)
    parser.add_argument("--tier", choices=["interpret", "aot"], default="interpret")
    args = parser.parse_args()
    if sys.platform != "darwin":
        parser.error("this fixture requires the Darwin kqueue ABI")
    fixture = Path(__file__).with_name("fixtures") / "kqueue_readiness.vr"
    with tempfile.TemporaryDirectory() as workdir:
        subprocess.run(
            [args.verum.resolve(), "run", fixture.resolve(), "--tier", args.tier],
            input=b"kqueue readiness fixture\n",
            cwd=workdir,
            check=True,
            timeout=240,
        )


if __name__ == "__main__":
    main()
