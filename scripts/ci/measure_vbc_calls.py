#!/usr/bin/env python3
"""Compare the calibration script with its leaf calls and then all readings inlined.

Each size and variant starts with an empty Verum home. New processes reuse it
for complete blocks of six warm rounds. No OS page caches are flushed.
The slopes include changes in code size, register pressure and branch layout.
They do not isolate a VM instruction or predict a specific optimization.
"""
import argparse
from concurrent.futures import TimeoutError as ChildTimeout
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import platform
from statistics import median
import sys
import tempfile

from measure_interpreter_workloads import calibration, confirm, curves, observe
from measure_script_runtime import digest


VARIANTS = ("call", "leaf_inline", "all_inline")
ORDERS = ((0, 1, 2), (2, 1, 0), (1, 2, 0), (0, 2, 1), (2, 0, 1), (1, 0, 2))


def oracle(channels, stages, samples):
    """Accumulate one stamp at a time independently of curves() and calibration()."""
    total = 0
    for stamp in range(samples):
        for i in range(channels):
            x = (stamp * (13 + i + i) + (29 + 47 * i) % 1024) % 1024
            for j in range(stages):
                if x > 256 + (23 * i + 59 * j) % 512:
                    x -= 1 + (7 * i + 3 * j) % 13
                else:
                    x += 1 + (i + 5 * j) % 7
            total = (total + x) % 1000003
    return f"{total}\n".encode()


def sources(channels, stages, samples):
    files, expected = calibration(channels, stages, samples, False)
    if expected != oracle(channels, stages, samples):
        raise ValueError("calibration disagrees with the independent recurrence")
    reference = files["main.vr"]
    _, separator, entry = reference.partition("fn main() {")
    if not separator:
        raise ValueError("missing calibration entry point")
    inline = entry
    readings = []
    for i, (_, read, gain, offset, steps) in enumerate(curves(channels, stages, channels, False)):
        def chain(prefix, argument, indent):
            lines = [f"{indent}let {prefix}0 = ({argument} * {gain} + {offset}) % 1024;"]
            for j, (_, pivot, delta, bias) in enumerate(steps):
                x = f"{prefix}{j}"
                lines.append(f"{indent}let {prefix}{j+1} = if {x} > {pivot} "
                             f"{{ {x} - {delta} }} else {{ {x} + {bias} }};")
            return "\n".join(lines)

        readings.append(f"public fn {read}(sample: Int) -> Int {{\n"
                        + chain("x", "sample", "    ") + f"\n    x{stages}\n}}")
        row = f"        total = (total + {read}(stamp)) % 1000003;"
        if inline.count(row) != 1:
            raise ValueError(f"expected one call to {read}")
        local = chain(f"v{i}_", "stamp", "        ")
        inline = inline.replace(row, local + "\n" + row.replace(f"{read}(stamp)", f"v{i}_{stages}"))
    return dict(call=reference, leaf_inline="\n\n".join(readings) + "\n\n" + separator + entry,
                all_inline=separator + inline), expected


def schedule(small, large, blocks):
    """Mirror each permutation across sizes and alternate which size runs first."""
    for r in range(1 + blocks * len(ORDERS)):
        order = ORDERS[(r - 1) % len(ORDERS)] if r else ORDERS[0]
        for n in ((small, large) if r % 2 else (large, small)):
            for index in (order if n == large else reversed(order)):
                yield r, n, VARIANTS[index]


def stats(values):
    return dict(median=median(values), minimum=min(values), maximum=max(values),
                positive=sum(x > 0 for x in values), samples=values)


def summarize(rows, args):
    """Pair sizes and variants inside each round before taking the median."""
    samples = {(s["round"], s["n"], s["variant"]): s for s in rows}
    rounds = range(1, args.blocks * len(ORDERS) + 1)
    sizes = (args.small, args.large)
    summary = {}
    for clock in ("cpu_ms", "process_ms", "route_ms"):
        if clock == "cpu_ms" and all(s[clock] is None for s in rows):
            summary[clock] = None  # wait4 unavailable
            continue
        if any(s[clock] is None for s in rows):
            raise ValueError(f"incomplete samples for {clock}")
        table = summary[clock] = {}
        slopes = {}
        for variant in VARIANTS:
            warm = {n: [samples[r, n, variant][clock] for r in rounds] for n in sizes}
            slope = slopes[variant] = [(hi - lo) * 1e6 / (args.large - args.small)
                                       for lo, hi in zip(warm[args.small], warm[args.large])]
            table[variant] = dict(
                cold_ms={str(n): samples[0, n, variant][clock] for n in sizes},
                warm_ms={str(n): stats(warm[n]) for n in sizes},
                slope_ns_per_stamp=stats(slope),
                slope_ns_per_stage=stats([x / (args.channels * args.stages) for x in slope]))
        call, leaf, full = VARIANTS
        for a, b, count in ((call, leaf, args.stages), (leaf, full, 1), (call, full, args.stages + 1)):
            delta = [x - y for x, y in zip(slopes[a], slopes[b])]
            table[f"{a}_minus_{b}"] = dict(
                slope_ns_per_stamp=stats(delta),
                slope_ns_per_stage=stats([x / (args.channels * args.stages) for x in delta]),
                slope_ns_per_removed_source_call=stats([x / (args.channels * count) for x in delta]))
    return summary


def measure(args, report, root):
    jobs = {}
    for n in (args.small, args.large):
        programs, expected = sources(args.channels, args.stages, n)
        for variant, text in programs.items():
            key = f"{variant}_{n}"
            cwd, home = root / key / "src", root / key / "home"
            cwd.mkdir(parents=True)
            home.mkdir()
            path = cwd / "main.vr"
            path.write_bytes(text.encode())
            sha = digest(path)
            report["sources"][key] = dict(sha256=sha, bytes=path.stat().st_size,
                                          lines=text.count("\n"), expected=expected.decode())
            jobs[n, variant] = cwd, home, expected, sha
    command = [str(args.verum), "run", "--interp", "--timings", "main.vr"]
    for r, n, variant in schedule(args.small, args.large, args.blocks):
        cwd, home, expected, sha = jobs[n, variant]
        phase = "repeat" if r else "clean"
        row = dict(variant=variant, n=n, round=r, phase=phase, ok=False,
                   start=datetime.now(timezone.utc).isoformat())
        report["rows"].append(row)
        try:
            sample, stdout, stderr = observe(command, cwd, home, args.timeout)
        except ChildTimeout as exc:
            raise ValueError(f"{variant} n={n} round={r} timed out after {args.timeout}s") from exc
        row.update(sample)
        confirm(row, stdout, stderr, expected, False, phase)
        if not row["ok"]:
            row["stdout"] = stdout[:256].decode(errors="replace")
            raise ValueError(f"{variant} n={n} round={r} failed exit, stdout or route check")
        if digest(cwd / "main.vr") != sha:
            row["ok"] = False
            raise ValueError("calibration source changed during measurement")
    if digest(args.verum) != report["sha256"]:
        raise ValueError("executable changed during measurement")
    report.update(ok=True, summary=summarize(report["rows"], args))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verum", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True, help="write a JSON report here")
    parser.add_argument("--work-dir", type=Path, help="parent of the temporary workspace")
    parser.add_argument("--channels", type=int, default=16)
    parser.add_argument("--stages", type=int, default=8)
    parser.add_argument("--small", type=int, default=8192)
    parser.add_argument("--large", type=int, default=32768)
    parser.add_argument("--blocks", type=int, default=1, help="blocks of six balanced warm rounds")
    parser.add_argument("--timeout", type=int, default=180, help="seconds per process")
    args = parser.parse_args(argv)
    if min(args.channels, args.stages, args.small, args.blocks, args.timeout) < 1 or args.large <= args.small:
        parser.error("all counts and timeout must be positive and --large must exceed --small")
    args.verum = args.verum.resolve()
    if not args.verum.is_file() or not os.access(args.verum, os.X_OK):
        parser.error("--verum must be an executable file")
    if args.output.exists() and args.output.samefile(args.verum):
        parser.error("--output cannot overwrite --verum")
    report = dict(schema="verum.vbc-calls/1", ok=False, host=platform.platform(),
                  executable=str(args.verum), sha256=digest(args.verum),
                  script_sha256=digest(Path(__file__)),
                  calibration_sha256=digest(Path(__file__).with_name("measure_interpreter_workloads.py")),
                  channels=args.channels, stages=args.stages, sizes=[args.small, args.large],
                  blocks=args.blocks, timeout_s=args.timeout, sources={}, rows=[],
                  note="Warm slopes use paired large minus small times per extra stamp. "
                       "Each stamp covers channels × stages. CPU is child user + system where available. "
                       "Inlining also changes register pressure, code size and control flow.")
    try:
        with tempfile.TemporaryDirectory(prefix="verum-calls-", dir=args.work_dir) as root:
            measure(args, report, Path(root).resolve())
    except (OSError, ValueError) as exc:
        report.update(ok=False, error=str(exc))
        print(exc, file=sys.stderr)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2, allow_nan=False) + "\n", encoding="utf-8")
    return int(not report["ok"])


if __name__ == "__main__":
    sys.exit(main())
