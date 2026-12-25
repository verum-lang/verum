#!/usr/bin/env python3
"""Measure the installed interpreter using separate processes and private cache roots.

A cold sample has an empty script cache. Filesystem page caches are not flushed.
Use the same machine, storage volume and flags for compared artifacts. For an
interleaved comparison pass --verum more than once. Capture stdout as JSON.
"""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import re
import statistics
import subprocess
import tempfile
import time

HELLO = "fn main() { print(\"hello\"); }\n"
LOOP = """mount core.time.{Time};

fn step(value: Int, i: Int) -> Int {
    (value * 33 + i) % 1000003
}

fn main() {
    let mut i = 0;
    let mut value = 7;
    let start = Time.monotonic();
    while i < 200000 {
        value = step(value, i);
        i += 1;
    }
    let elapsed = Time.monotonic() - start;
    print(f"{value} {elapsed}");
}
"""
ITERATIONS = 200_000


def expected_value():
    value = 7
    for i in range(ITERATIONS):
        value = (value * 33 + i) % 1_000_003
    return value


def distribution(samples):
    return {
        "median": statistics.median(samples),
        "p95": sorted(samples)[math.ceil(0.95 * len(samples)) - 1],
        "samples": samples,
    }


def measure(exe, root, name, cached, checksum, timeout):
    env = {key: value for key, value in os.environ.items()
           if not key.startswith(("VERUM_", "XDG_", "DYLD_"))}
    env.update(HOME=str(root), USERPROFILE=str(root), NO_COLOR="1", TMPDIR=str(root),
               TMP=str(root), TEMP=str(root))
    cmd = [str(exe), "run", "--interp", name + ".vr"]
    start = time.perf_counter_ns()
    p = subprocess.run(cmd, cwd=root, env=env, stdin=subprocess.DEVNULL,
                       capture_output=True, timeout=timeout)
    wall = time.perf_counter_ns() - start
    route = b"(cached VBC)" if cached else b"(interpreter)"
    markers = [line.strip() for line in p.stderr.splitlines() if line.strip().startswith(b"Running ")]
    if p.returncode or markers != [b"Running " + name.encode() + b".vr " + route]:
        raise RuntimeError(f"{cmd} expected {route!r}, exit={p.returncode}: {p.stderr[:1500]!r}")
    if name == "hello":
        if p.stdout != b"hello\n":
            raise RuntimeError(f"incorrect startup result {p.stdout[:200]!r}")
        return wall / 1e6
    result = re.fullmatch(rb"(\d+) (\d+)\n", p.stdout)
    if not result or int(result[1]) != checksum or int(result[2]) <= 0:
        raise RuntimeError(f"incorrect VM result or duration {p.stdout[:200]!r}")
    return int(result[2]) / ITERATIONS


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def run(args):
    paths = [path.resolve(strict=True) for path in args.verum]
    baseline = {p: digest(p) for p in paths}
    if len(baseline) != len(paths):
        raise ValueError("provide distinct executable paths")
    results = {p: {"executable": str(p), "bytes": p.stat().st_size, "sha256": baseline[p],
                   "startup_cold_ms": [], "startup_warm_ms": [], "vm_ns_per_step": []}
               for p in paths}
    checksum = expected_value()
    with tempfile.TemporaryDirectory(dir=args.work_dir, prefix="verum-benchmark-") as tmp:
        roots = {}
        for i in range(args.cold):
            for p in paths if i % 2 == 0 else reversed(paths):
                wd = Path(tempfile.mkdtemp(dir=tmp))
                roots[p] = wd
                (wd / "hello.vr").write_bytes(HELLO.encode())
                results[p]["startup_cold_ms"].append(
                    measure(p, wd, "hello", False, checksum, args.timeout))
        for p in paths:
            wd = roots[p]
            (wd / "loop.vr").write_bytes(LOOP.encode())
            measure(p, wd, "loop", False, checksum, args.timeout)
            for name in ("hello", "loop"):
                measure(p, wd, name, True, checksum, args.timeout)
        for i in range(max(args.warm, args.loops)):
            for p in paths if i % 2 == 0 else reversed(paths):
                if i < args.warm:
                    results[p]["startup_warm_ms"].append(
                        measure(p, roots[p], "hello", True, checksum, args.timeout))
                if i < args.loops:
                    results[p]["vm_ns_per_step"].append(
                        measure(p, roots[p], "loop", True, checksum, args.timeout))
        for p in paths:
            if digest(p) != baseline[p]:
                raise RuntimeError(f"executable changed while benchmarking {p}")
            for key in ("startup_cold_ms", "startup_warm_ms", "vm_ns_per_step"):
                results[p][key] = distribution(results[p][key])
    return {"schema": "verum.script-benchmark/1", "host": platform.platform(),
            "steps": ITERATIONS, "checksum": checksum, "source": {"hello": HELLO, "loop": LOOP},
            "artifacts": list(results.values())}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verum", type=Path, action="append", required=True)
    parser.add_argument("--work-dir", type=Path, required=True)
    parser.add_argument("--warm", type=int, default=100)
    parser.add_argument("--cold", type=int, default=3)
    parser.add_argument("--loops", type=int, default=15)
    parser.add_argument("--timeout", type=int, default=180)
    options = parser.parse_args()
    if min(options.cold, options.warm, options.loops, options.timeout) < 1:
        parser.error("sample counts and timeout must be positive")
    print(json.dumps(run(options), indent=2))
