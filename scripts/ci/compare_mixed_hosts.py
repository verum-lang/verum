#!/usr/bin/env python3
"""Interleave independent processes, preserving individual observations and failures.

Run mixed_workloads/prepare.py first for the file workloads. Only use trusted
sources. Neither a private home nor Deno permissions are a sandbox for this suite.
"""
import argparse
import concurrent.futures
from functools import partial
import hashlib
import json
import math
from pathlib import Path
import platform
import re
import tempfile

import compare_project_hosts as projects
import compare_script_hosts as hosts
import measure_interpreter_workloads as bench
from mixed_workloads.check import read_case


SOURCE = Path(__file__).resolve().with_name("mixed_workloads")
CASES = ("routes-small", "outline-small", "routes-large", "outline-large",
         "hello", "oscillator", "divisors", "calibration")
ENGINES = ("verum", "python", "node", "node_jitless", "bun", "deno")
DECIMAL = re.compile(rb"[+-]?(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[Ee][+-]?[0-9]+)?(?:\r?\n)?")


def checksum(case):
    if case == "divisors":
        return (str(sum(math.gcd(i, 65535) for i in range(1, 50001))) + "\n").encode()
    # Explicit Euler-Cromer order. Require the exact binary64 result after
    # parsing so differences in host decimal formatting are immaterial.
    x, v, total = 1.0, 0.0, 0.0
    for _ in range(100000):
        v -= x * 0.003
        x += v * 0.003
        total += x * x
    # Independent check of the entire trajectory. In exact arithmetic the
    # recurrence gives x[k] = cos((k+1/2)*theta) / cos(theta/2).
    theta = 2 * math.asin(0.003 / 2)
    n = 100000
    expected = (n + math.sin(n * theta) * math.cos((n + 2) * theta) / math.sin(theta))
    expected /= 2 * math.cos(theta / 2) ** 2
    if not math.isclose(total, expected, rel_tol=1e-12):
        raise ArithmeticError("oscillator reference disagrees with the closed form")
    return f"{total}\n".encode()


def materials(case, inputs):
    name, _, size = case.partition("-")
    if case == "calibration":
        spec = (96, 24, 16384)
        files, expected = bench.calibration(*spec, True)
        return dict(verum=files, **{
            lang: projects.sources(lang, *spec, 96, False)
            for lang in ("python", "js")}), expected, None
    if case == "hello":
        return {lang: {f"main.{suffix}": hosts.SOURCES[suffix]["hello"]}
                for lang, suffix in (("verum", "vr"), ("python", "py"), ("js", "js"))}, b"hello\n", None
    files = {lang: {f"main.{ext}": (SOURCE / f"{name}.{ext}").read_text(encoding="utf-8")}
             for lang, ext in (("verum", "vr"), ("python", "py"), ("js", "mjs"))}
    if size:
        expected, data = read_case(inputs, f"{name}/{size}")
        return files, expected, data
    return files, checksum(case), None


def command(host, exe, project, reads_file, entry):
    if host == "verum":
        return [exe, "run", "--interp", "--timings", "." if project else entry]
    if host == "python":
        # Keep local Python imports and its normal bytecode cache in this tree.
        return [exe, "-E", "-s", entry]
    if host == "deno":
        flags = ["--allow-read=input.txt"] if reads_file else []
        return [exe, *hosts.RUN_FLAGS["deno"], *flags, entry]
    return [exe, *(["--jitless"] if host == "node_jitless" else []), entry]


def validate(case, host, phase, row, out, err, expected):
    if phase not in ("clean", "repeat"):
        raise ValueError(f"invalid mixed workload phase {phase!r}")
    actual = out
    if case == "oscillator":
        # Preserve raw evidence alongside the canonical binary64 comparison.
        row["raw_stdout_sha256"] = hashlib.sha256(actual).hexdigest()
        if DECIMAL.fullmatch(actual) and float(actual) == float(expected):
            out = expected
    if host == "verum":
        bench.confirm(row, out, err, expected, case == "calibration", phase, project_cache=True)
    else:
        row.update(ok=row["rc"] == 0 and out == expected,
                   stdout_sha256=hashlib.sha256(out).hexdigest())
        if not row["ok"]:
            row["stderr"] = err[:1000].decode(errors="replace")
    if not row["ok"]:
        row["stdout"] = actual[:300].decode(errors="replace")


def measure(args, case, binaries, dest):
    files, expected, data = materials(case, args.inputs)
    tasks = {}
    for host, exe in binaries.items():
        lang = host if host in ("verum", "python") else "js"
        app, home = dest / host / "app", dest / host / "home"
        app.mkdir(parents=True)
        home.mkdir()
        inputs = projects.stage(app, {}, files[lang])
        if data is not None:
            (app / "input.txt").write_bytes(data)
            inputs["input.txt"] = hashlib.sha256(data).hexdigest()
        entry = next((s for s in files[lang] if s.startswith("main.")), None)
        cmd = command(host, exe, case == "calibration", data is not None, entry)
        tasks[host] = app, home, cmd
        yield dict(kind="inputs", case=case, host=host, command=list(map(str, cmd)),
                   sources=inputs, expected_sha256=hashlib.sha256(expected).hexdigest())
    interrupted = {}
    for index in range(args.repeats + 1):
        order = list(tasks)
        pos = index % len(order)
        phase = "repeat" if index else "clean"
        for host in order[pos:] + order[:pos]:
            app, home, cmd = tasks[host]
            if host in interrupted:
                # A failed first run or a killed process leaves uncertain cache
                # state. Preserve its slots without pretending to have timed them.
                row = dict(ok=False, rc=None, skipped_after_failure=interrupted[host])
            else:
                try:
                    row, out, err = bench.observe(cmd, app, home, args.timeout,
                                                  environment=partial(projects.environment, host=host))
                except concurrent.futures.TimeoutError:
                    row = dict(ok=False, rc=None, timeout_s=args.timeout)
                    interrupted[host] = index
                else:
                    validate(case, host, phase, row, out, err, expected)
                    if not index and not row["ok"]:
                        interrupted[host] = index
            yield dict(kind="sample", case=case, host=host, phase=phase, index=index, **row)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for host in ENGINES:
        if host != "node_jitless":
            parser.add_argument("--" + host, required=True, type=Path)
    parser.add_argument("--inputs", required=True, type=Path)
    parser.add_argument("--work-dir", type=Path)
    parser.add_argument("--cases", nargs="+", choices=CASES, default=CASES)
    parser.add_argument("--repeats", type=int, default=5)
    parser.add_argument("--timeout", type=int, default=180)
    args = parser.parse_args()
    if min(args.timeout, args.repeats) < 1 or len(set(args.cases)) != len(args.cases):
        parser.error("positive timeout and repeats and distinct cases required")
    with tempfile.TemporaryDirectory(dir=args.work_dir) as folder:
        root = Path(folder).resolve()
        binaries = {}
        for host in ENGINES:
            engine = "node" if host == "node_jitless" else host
            exe = getattr(args, engine).resolve(strict=True)
            binaries[host] = exe
            version = hosts.version(engine, exe, root, args.timeout)
            print(json.dumps(dict(kind="runtime", host=host, version=version,
                                  os=platform.platform(), sha256=bench.digest(exe))), flush=True)
        failed = False
        for case in args.cases:
            for row in measure(args, case, binaries, root / case):
                print(json.dumps(row), flush=True)
                failed |= not row.get("ok", True)
        raise SystemExit(int(failed))


if __name__ == "__main__":
    main()
