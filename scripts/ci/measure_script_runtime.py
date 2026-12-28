#!/usr/bin/env python3
"""Measure the installed interpreter using separate processes and private cache roots.

A cold sample has an empty script cache. Filesystem page caches are not flushed.
Use the same machine, storage volume and flags for compared artifacts. For an
interleaved comparison pass --verum more than once. Capture stdout as JSON.
Use --import-samples for a separate instrumented cold-start distribution.
Use --trace-packaged-script for the release script's isolated cold/warm pair.
"""
import argparse
import concurrent.futures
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

try:
    import resource
except ImportError:  # Windows
    resource = None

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


def child_environment(root):
    env = {key: value for key, value in os.environ.items()
           if not key.startswith(("VERUM_", "XDG_", "DYLD_"))}
    env.update(HOME=str(root), USERPROFILE=str(root), NO_COLOR="1", TMPDIR=str(root),
               TMP=str(root), TEMP=str(root))
    return env


def validate_route(p, name, cached):
    route = b"(cached VBC)" if cached else b"(interpreter)"
    markers = [line.strip() for line in p.stderr.splitlines() if line.strip().startswith(b"Running ")]
    if p.returncode or markers != [b"Running " + name.encode() + b".vr " + route]:
        raise RuntimeError(f"{p.args} expected {route!r}, exit={p.returncode}: {p.stderr[:1500]!r}")


def measure(exe, root, name, cached, checksum, timeout, cpu_samples=None):
    env = child_environment(root)
    cmd = [str(exe), "run", "--interp", name + ".vr"]
    if cpu_samples is not None and resource:
        before = resource.getrusage(resource.RUSAGE_CHILDREN)
    start = time.perf_counter_ns()
    p = subprocess.run(cmd, cwd=root, env=env, stdin=subprocess.DEVNULL,
                       capture_output=True, timeout=timeout)
    wall = time.perf_counter_ns() - start
    validate_route(p, name, cached)
    ns_per_step = parse_output(p.stdout, name, checksum)
    if cpu_samples is not None and resource:
        after = resource.getrusage(resource.RUSAGE_CHILDREN)
        cpu_samples.append(((after.ru_utime - before.ru_utime)
                            + (after.ru_stime - before.ru_stime)) * 1000)
    return wall / 1e6 if ns_per_step is None else ns_per_step


def parse_output(stdout, name, checksum):
    """Require the complete expected result before accepting either clock."""
    if name == "hello":
        if stdout != b"hello\n":
            raise RuntimeError(f"incorrect startup result {stdout[:200]!r}")
        return None
    if name != "loop":
        raise ValueError(f"unknown workload {name!r}")
    result = re.fullmatch(rb"(\d+) (\d+)\n", stdout)
    if not result or int(result[1]) != checksum or int(result[2]) <= 0:
        raise RuntimeError(f"incorrect VM result or duration {stdout[:200]!r}")
    return int(result[2]) / ITERATIONS


def validate_packaged_trace(p, cached):
    # The shebang suppresses the human "Running" banner. --timings reports
    # the route actually taken, independently of the requested --interp tier.
    route = b"CachedVbc" if cached else b"Interpreter"
    markers = [line.strip() for line in p.stderr.splitlines() if b"Run route" in line]
    if (p.returncode or p.stdout != b"hello, script 6\n" or len(markers) != 1
            or not re.fullmatch(rb"Run route " + route + rb"(?: \([^)]+\) \d+(?:\.\d+)? ms)?", markers[0])):
        raise RuntimeError(f"{p.args} expected {route!r}, exit={p.returncode}, "
                           f"stdout={p.stdout[:200]!r}, routes={markers[:3]!r}: {p.stderr[:1500]!r}")


def startup_intervals(stderr, cached, *, project=False):
    """Parse one complete, Unit-returning invocation with an isolated cache.

    entry_call includes preparing the application arguments. The residual outside
    this trace includes OS startup, exit, pipe handling and parent scheduling.
    Reject other routes, nested executions, skipped lookups and early exits.
    """
    rows = [line for line in stderr.splitlines() if line.startswith(b"[startup]")]
    if not rows:
        return None
    order = ("main arguments_begin arguments_end runtime_begin runtime_ready "
             "worker_spawn worker_start").split()
    # ProjectCache does not emit the script lookup and publication boundaries.
    # Do not report those unobserved steps as taking zero time.
    if not project:
        order.extend(("lookup_begin", "lookup_end", "admission_end"))
    if cached:
        order.extend(("dispatch_begin", "dispatch_ready"))
    order.extend(("vm_begin", "constructors_begin", "entry_call", "entry_return"))
    if not project:
        order.extend(["cached_return"] if cached else ["compiled_return", "publication_begin", "publication_end"])
    order.extend(("worker_return", "main_return"))
    if len(rows) != len(order):
        raise RuntimeError(f"incomplete or ambiguous startup trace: {rows[:24]!r}")
    previous = 0
    intervals = {}
    for key, line in zip(order, rows):
        found = re.fullmatch(rb"\[startup\] ([a-z_]+) ([0-9]{1,20})", line)
        if not found or found[1] != key.encode() or int(found[2]) < previous:
            raise RuntimeError(f"invalid startup boundary, expected {key}: {line!r}")
        now = int(found[2])
        intervals[key] = now - previous
        previous = now
    return intervals


def archive_load_breakdown(stderr, *, cached):
    """Read the loader's own scope. Never add it to the enclosing startup clock.

    The recorder flushes thread-local events, including type-check events from
    before apply_lazy_with_types. Keep each series separate. In particular,
    decoding additional owners is a loop and cannot be reduced to its last lap.
    """
    lines = stderr.splitlines()
    prefix = b"[loadcost] apply_lazy_with_types"
    starts = [i for i, row in enumerate(lines) if row.startswith(prefix)]
    if not starts:
        return None
    if cached or len(starts) != 1:
        raise RuntimeError("unexpected or ambiguous standard library load")
    start, = starts
    header = re.fullmatch(
        re.escape(prefix) + rb"( \(empty wanted\))?: ([0-9]{1,12}\.[0-9]) ms total", lines[start])
    if not header:
        raise RuntimeError("invalid standard library load header")
    empty = bool(header[1])
    stages = {}
    for line in lines[start + 1:]:
        match = re.fullmatch(
            rb"\[loadcost\]   ([a-z0-9_]+|\(unaccounted\)) +([0-9]{1,12}\.[0-9]) ms", line)
        if not match:
            raise RuntimeError(f"broken standard library load trace: {line[:120]!r}")
        name = match[1].decode("ascii")
        if name == "(unaccounted)":
            break
        stages.setdefault(name, []).append(float(match[2]))
    else:
        raise RuntimeError("truncated standard library load trace")
    if empty and any(k in stages for k in ("decode_entries", "decode_extra_owners",
                                           "types_import", "merge_bodies")):
        raise RuntimeError("empty library request contains a body load")
    return {"empty_wanted": empty, "elapsed_ms": float(header[2]), "stages_ms": stages}


def startup_breakdown(stderr, *, project, cached, process_ns):
    """Partition one successful traced run after the caller has checked stdout and exit.

    The child has its own monotonic epoch. Use only differences on that clock.
    First stdout can occur anywhere in the entry call and is not a phase boundary.
    """
    if type(process_ns) is not int or process_ns <= 0:
        raise ValueError("expected a positive process lifetime in nanoseconds")
    route = ("Project" if project else "") + ("CachedVbc" if cached else "Interpreter")
    markers = [line.strip() for line in stderr.splitlines() if b"Run route" in line]
    if len(markers) != 1 or not re.fullmatch(
            rb"Run route " + route.encode() + rb" \([^)]+\) \d+(?:\.\d+)? ms", markers[0]):
        raise RuntimeError(f"expected exactly one timed {route} route")
    intervals = startup_intervals(stderr, cached, project=project)
    if not intervals:
        raise RuntimeError("missing VERUM_TRACE_PHASES=startup boundaries")
    elapsed = sum(intervals.values())
    if elapsed > process_ns:
        raise RuntimeError("child startup trace exceeds observed process lifetime")
    phases = {}
    pending = 0
    ends = {"vm_begin": "before_vm", "constructors_begin": "vm_setup",
            "entry_call": "constructors", "entry_return": "entry",
            "main_return": "after_entry"}
    for key, duration in intervals.items():
        pending += duration
        if key in ends:
            phases[ends[key]] = pending
            pending = 0
    phases["outside_trace"] = process_ns - elapsed
    return {"route": route, "process_ns": process_ns, "phases_ns": phases,
            "archive_load": archive_load_breakdown(stderr, cached=cached),
            "intervals_ending_at_ns": intervals}


def trace_startup(exe, root, cached, timeout, *, packaged=False):
    """A separate instrumented process. Pipe times are observations by the parent."""
    env = child_environment(root)
    env.update(VERUM_TRACE_PHASES="startup", VERUM_TRACE_LOADCOST="1", VERUM_TRACE_CODEGEN_PATH="1",
               VERUM_TRACE_WANTED="", VERUM_TRACE_DECODE="1", VERUM_TRACE_ACCEPT="1")
    cmd = [str(exe), "run", "--interp", "--timings"]
    cmd.extend(["entry.vr", "--", "hello, script"] if packaged else ["hello.vr"])

    def read(stream):
        first = stream.read(1)
        seen = time.perf_counter_ns()
        return seen, first + stream.read()

    # POSIX Popen.wait(timeout=...) polls on older Python. Use a blocking waiter
    # so its backoff does not appear in the post-output interval.
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as readers:
        if resource:
            before = resource.getrusage(resource.RUSAGE_CHILDREN)
        start = time.perf_counter_ns()
        with subprocess.Popen(cmd, cwd=root, env=env, stdin=subprocess.DEVNULL,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE) as child:
            stdout = readers.submit(read, child.stdout)
            stderr = readers.submit(read, child.stderr)
            exited = readers.submit(child.wait)
            try:
                exited.result(timeout=timeout)
            except concurrent.futures.TimeoutError as error:
                child.kill()
                exited.result()
                raise subprocess.TimeoutExpired(cmd, timeout) from error
            except BaseException:
                child.kill()
                exited.result()
                raise
            end = time.perf_counter_ns()
            out_seen, out = stdout.result()
            err_seen, err = stderr.result()
    completed = subprocess.CompletedProcess(cmd, child.returncode, out, err)
    if packaged:
        validate_packaged_trace(completed, cached)
    else:
        validate_route(completed, "hello", cached)
        parse_output(out, "hello", None)
    cpu_ms = None
    if resource:
        after = resource.getrusage(resource.RUSAGE_CHILDREN)
        cpu_ms = ((after.ru_utime - before.ru_utime) + (after.ru_stime - before.ru_stime)) * 1000
    # Each traced pair has its own home and one workload. Inspect the payloads
    # outside the timed process, never walk the developer's configured cache.
    payloads = sorted(p.stat().st_size for p in (root / ".verum" / "script-cache").glob("*/cog.vbc"))
    breakdown = None
    if any(line.startswith(b"[startup]") for line in err.splitlines()):
        breakdown = startup_breakdown(err, project=False, cached=cached, process_ns=end - start)
    return {
        "cached": cached,
        "archive_load": breakdown["archive_load"] if breakdown else None,
        "intervals_ending_at_ns": breakdown["intervals_ending_at_ns"] if breakdown else None,
        "phases_ns": breakdown["phases_ns"] if breakdown else None,
        "outside_trace_ns": breakdown["phases_ns"]["outside_trace"] if breakdown else None,
        "first_stderr_ms": (err_seen - start) / 1e6,
        "first_stdout_ms": (out_seen - start) / 1e6,
        "process_ms": (end - start) / 1e6,
        "child_cpu_ms": cpu_ms,
        "cached_payload_bytes": payloads,
        "stderr": err.decode(errors="replace").splitlines(),
    }


def measure_imports(exe, root, timeout):
    """Measure only the entry module. Reject absent or ambiguous traces."""
    env = child_environment(root)
    env["VERUM_TRACE_LOADCOST"] = "1"
    cmd = [str(exe), "run", "--interp", "hello.vr"]
    p = subprocess.run(cmd, cwd=root, env=env, stdin=subprocess.DEVNULL,
                       capture_output=True, timeout=timeout)
    validate_route(p, "hello", False)
    parse_output(p.stdout, "hello", None)
    lines = [line for line in p.stderr.splitlines() if b"prep_imports" in line]
    if len(lines) == 1:
        match = re.fullmatch(
            rb"\[loadcost\]\s+prep_imports\s+(\d+\.\d+) ms \(inputs=\d+\)", lines[0])
        if match and math.isfinite(value := float(match[1])):
            return value
    raise RuntimeError(f"{exe}: expected exactly one cold prep_imports timing, got {lines[:3]!r}")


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
                   "startup_cold_ms": [], "startup_warm_ms": [], "vm_ns_per_step": [],
                   "startup_cold_cpu_ms": [], "startup_warm_cpu_ms": []}
               for p in paths}
    checksum = expected_value()
    source = {"hello": HELLO, "loop": LOOP}
    if getattr(args, "trace_packaged_script", False):
        from check_packaged_script import SCRIPT
        source["packaged_script"] = SCRIPT
    with tempfile.TemporaryDirectory(dir=args.work_dir, prefix="verum-benchmark-") as tmp:
        roots = {}
        for i in range(args.cold):
            for p in paths if i % 2 == 0 else reversed(paths):
                wd = Path(tempfile.mkdtemp(dir=tmp))
                roots[p] = wd
                (wd / "hello.vr").write_bytes(HELLO.encode())
                results[p]["startup_cold_ms"].append(
                    measure(p, wd, "hello", False, checksum, args.timeout,
                            results[p]["startup_cold_cpu_ms"]))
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
                        measure(p, roots[p], "hello", True, checksum, args.timeout,
                                results[p]["startup_warm_cpu_ms"]))
                if i < args.loops:
                    results[p]["vm_ns_per_step"].append(
                        measure(p, roots[p], "loop", True, checksum, args.timeout))
        # Enabled tracing changes the workload. Keep all its samples out of
        # the uninstrumented cold, cached and VM distributions above.
        if args.import_samples:
            imports = {p: [] for p in paths}
            for i in range(args.import_samples):
                for p in paths if i % 2 == 0 else reversed(paths):
                    wd = Path(tempfile.mkdtemp(dir=tmp))
                    (wd / "hello.vr").write_bytes(HELLO.encode())
                    imports[p].append(measure_imports(p, wd, args.timeout))
            for p in paths:
                results[p]["prep_imports_cold_ms"] = distribution(imports[p])
        def trace_pair(p, *, packaged=False):
            wd = Path(tempfile.mkdtemp(dir=tmp))
            filename = "entry.vr" if packaged else "hello.vr"
            text = source["packaged_script" if packaged else "hello"]
            (wd / filename).write_bytes(text.encode("utf-8"))
            return [trace_startup(p, wd, cached, args.timeout, packaged=packaged)
                    for cached in (False, True)]

        for p in paths:
            if args.trace_startup:
                results[p]["startup_trace"] = trace_pair(p)
            if "packaged_script" in source:
                results[p]["packaged_script_trace"] = trace_pair(p, packaged=True)
            if digest(p) != baseline[p]:
                raise RuntimeError(f"executable changed while benchmarking {p}")
            for key in ("startup_cold_ms", "startup_warm_ms", "vm_ns_per_step"):
                results[p][key] = distribution(results[p][key])
            for key in ("startup_cold_cpu_ms", "startup_warm_cpu_ms"):
                results[p][key] = distribution(results[p][key]) if resource else None
    return {"schema": "verum.script-benchmark/1", "host": platform.platform(),
            "steps": ITERATIONS, "checksum": checksum, "source": source,
            "artifacts": list(results.values())}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verum", type=Path, action="append", required=True)
    parser.add_argument("--work-dir", type=Path, required=True)
    parser.add_argument("--warm", type=int, default=100)
    parser.add_argument("--cold", type=int, default=3)
    parser.add_argument("--loops", type=int, default=15)
    parser.add_argument("--timeout", type=int, default=180)
    parser.add_argument("--import-samples", type=int, default=0,
                        help="additional cold processes tracing only load costs")
    parser.add_argument("--trace-startup", action="store_true",
                        help="After sampling, trace a fresh and cached hello in a new home")
    parser.add_argument("--trace-packaged-script", action="store_true",
                        help="Trace the release script with imports and argv in its own fresh home")
    options = parser.parse_args()
    if options.import_samples < 0:
        parser.error("import samples must be non-negative")
    if min(options.cold, options.warm, options.loops, options.timeout) < 1:
        parser.error("sample counts and timeout must be positive")
    print(json.dumps(run(options), indent=2))
