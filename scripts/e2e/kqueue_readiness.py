#!/usr/bin/env python3
"""Exercise Darwin kqueue readiness and completion submission."""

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
    fixtures = Path(__file__).with_name("fixtures")
    with tempfile.TemporaryDirectory() as workdir:
        for name, stdin in (("kqueue_readiness.vr", b"kqueue readiness fixture\n"),
                            ("kqueue_completion.vr", b"")):
            subprocess.run(
                [args.verum.resolve(), "run", (fixtures / name).resolve(), "--tier", args.tier],
                input=stdin,
                cwd=workdir,
                check=True,
                timeout=240,
            )


if __name__ == "__main__":
    main()
