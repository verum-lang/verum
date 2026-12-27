"""Check prepared input integrity, output comparisons and optional host runs."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


CASES = ("routes/small", "routes/large", "outline/small", "outline/large")


def verify(status, actual, expected):
    if status:
        raise ValueError(f"process exited with {status}")
    if actual != expected:
        raise ValueError(f"expected {len(expected)} bytes, got SHA-256 {hashlib.sha256(actual).hexdigest()}")


def negative_controls(task, expected):
    lines = expected.splitlines(keepends=True)
    if task == "routes":
        replacement = lines[0].split(b"\t")[0] + b"\t0\n" + b"".join(lines[1:])
    else:
        i = next(i for i, line in enumerate(lines) if not line.startswith(b"@@ DOC "))
        altered = b"0\t" + lines[i].split(b"\t", 1)[1]
        replacement = b"".join(lines[:i] + [altered] + lines[i + 1:])
    mutations = [
        (1, expected),
        (0, expected[len(lines[0]):]),
        (0, replacement),
        (0, lines[1] + lines[0] + b"".join(lines[2:])),
        (0, expected + lines[-1]),
    ]
    verify(0, expected, expected)
    for code, invalid in mutations:
        try:
            verify(code, invalid, expected)
        except ValueError:
            continue
        raise AssertionError("invalid result accepted")


def read_case(output, key):
    """Read each file once and return precisely the bytes checked against the manifest."""
    cases = json.loads((output / "inputs.json").read_text(encoding="utf-8"))["cases"]
    if set(cases) != set(CASES):
        raise ValueError("expected both sizes of both workloads")
    meta = cases[key]
    files = {}
    for name in ("input.txt", "expected.txt"):
        raw = (output / key / name).read_bytes()
        if meta[name] != {"sha256": hashlib.sha256(raw).hexdigest(), "bytes": len(raw)}:
            raise ValueError(f"{key}/{name} differs from inputs.json")
        files[name] = raw
    return files["expected.txt"], files["input.txt"]


def check(output, commands, saved):
    for key in CASES:
        task = key.split("/")[0]
        folder = output / key
        expected, data = read_case(output, key)
        negative_controls(task, expected)
        print(f"{key} verified fixture and rejected five negative controls")
        for lang in saved:
            verify(0, (folder / f"{lang}.out").read_bytes(), expected)
            print(f"{key} verified saved {lang} output")
        for lang, prefix, suffix in commands:
            source = Path(__file__).resolve().parent / f"{task}.{suffix}"
            # Isolate each run from other languages' caches and expected output.
            with tempfile.TemporaryDirectory(dir=output) as temp:
                work = Path(temp)
                script = work / source.name
                shutil.copyfile(source, script)
                (work / "input.txt").write_bytes(data)
                env = dict(PATH=os.environ["PATH"], HOME=temp, TMPDIR=temp, RAYON_NUM_THREADS="1",
                           TOKIO_WORKER_THREADS="1", NO_COLOR="1")
                proc = subprocess.run([*prefix, script], cwd=work, env=env, timeout=60,
                                      stdin=subprocess.DEVNULL, stdout=subprocess.PIPE)
                verify(proc.returncode, proc.stdout, expected)
            print(f"{key} verified {lang} result, {len(expected)} bytes")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True, help="directory created by prepare.py")
    parser.add_argument("--verum", type=Path, help="also exercise this Verum CLI")
    parser.add_argument("--node", action="store_true", help="also exercise Node.js on PATH")
    parser.add_argument("--python", action="store_true", help="also exercise the current Python")
    parser.add_argument("--saved", nargs="+", choices=("verum", "node", "python"), default=[],
                        help="compare captured <language>.out bytes in each case directory")
    args = parser.parse_args()
    commands = []
    if args.verum:
        commands.append(("verum", [args.verum.resolve(), "run", "--interp", "--timings"], "vr"))
    if args.node:
        commands.append(("node", ["node"], "mjs"))
    if args.python:
        commands.append(("python", [sys.executable, "-I", "-B"], "py"))
    check(args.output.resolve(), commands, args.saved)
