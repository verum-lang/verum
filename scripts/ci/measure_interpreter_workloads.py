#!/usr/bin/env python3
"""Measure trusted applications and equivalent single-file / project calibration workloads.

A new home means a cold Verum cache. The OS page cache is left alone.
Repeats use new processes. Only CachedVbc and ProjectCachedVbc count as hits.
For an existing project supply Verum.toml (or verum.toml), a self-contained src tree and exact stdout.
Do not run untrusted inputs here. Copying the source is not a security sandbox.
"""
import argparse
from collections import Counter
import concurrent.futures
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import re
import selectors
import shutil
import signal
import subprocess
import sys
import tempfile
import time

from measure_script_runtime import child_environment, digest

MANIFEST = """[cog]
name = "calibration"
version = "0.1.0"
[language]
profile = "application"
[dependencies]
stdlib = "0.1"
"""
ROUTE = re.compile(rb"Run route (\w+) \((project|script) preparation through VM execution\) "
                   rb"([0-9]+(?:\.[0-9]+)?) ms")


def curves(channels, stages, modules, edited):
    """Language-independent coefficients. The edit changes one leaf function."""
    if not 1 <= modules <= channels:
        raise ValueError("modules must be between 1 and the channel count")
    for channel in range(channels):
        steps = []
        for stage in range(stages):
            pivot = 256 + (channel * 23 + stage * 59) % 512
            delta = 1 + (7 * channel + 3 * stage) % 13
            bias = 1 + (channel + 5 * stage) % 7
            if edited and channel == channels - 1 and stage == stages - 1:
                bias += 1
                delta -= 1
            steps.append((f"trim_{channel}_{stage}", pivot, delta, bias))
        yield (channel * modules // channels, f"reading{channel}",
               13 + 2 * channel, (29 + 47 * channel) % 1024, steps)


def calibration(channels, stages, samples, project, edited=False, modules=None, *, inline_stages=False):
    """Each sensor has its own transfer curve. The edit changes one leaf function."""
    if modules is None:
        modules = channels
    files = {}
    partitions = {}
    imports, calls, body = [], [], []
    total = 0
    for owner, read, gain, offset, steps in curves(channels, stages, modules, edited):
        functions = []
        values = [(stamp * gain + offset) % 1024 for stamp in range(samples)]
        chain = [f"    let x0 = (sample * {gain} + {offset}) % 1024;"]
        for stage, (name, pivot, delta, bias) in enumerate(steps):
            functions.append(f"fn {name}(x: Int) -> Int {{\n"
                             f"    if x > {pivot} {{ x - {delta} }} else {{ x + {bias} }}\n}}")
            # Retain the same declarations in both variants. Only the read
            # function changes. A compiler may still prune the unused leaves.
            x = f"x{stage}"
            expr = (f"if {x} > {pivot} {{ {x} - {delta} }} else {{ {x} + {bias} }}"
                    if inline_stages else f"{name}({x})")
            chain.append(f"    let x{stage + 1} = {expr};")
            values = [v + (bias if v <= pivot else -delta) for v in values]
        total += sum(values)
        functions.append(f"public fn {read}(sample: Int) -> Int {{\n"
                         + "\n".join(chain) + f"\n    x{stages}\n}}")
        source = "\n\n".join(functions) + "\n"
        if project:
            partitions.setdefault(owner, []).append(source)
            imports.append(f"mount calibration.sensor{owner}.{{{read}}};")
        else:
            body.append(source)
        calls.append(f"        total = (total + {read}(stamp)) % 1000003;")
    if project:
        for owner, sources in partitions.items():
            files[f"src/sensor{owner}.vr"] = "".join(sources)
        files["verum.toml"] = MANIFEST
    files["src/main.vr" if project else "main.vr"] = "\n".join([
        *imports, *body, "fn main() {", "    let mut stamp = 0;", "    let mut total = 0;",
        f"    while stamp < {samples} {{", *calls, "        stamp += 1;", "    }",
        "    print(total);", "}", "",
    ])
    return files, f"{total % 1000003}\n".encode()


def read_pipes(child, start, remaining):
    """Bound both streams even if an inherited writer outlives the measured process."""
    stdout, stderr = bytearray(), bytearray()
    first = None
    with selectors.DefaultSelector() as pipes:
        pipes.register(child.stdout, selectors.EVENT_READ, stdout)
        pipes.register(child.stderr, selectors.EVENT_READ, stderr)
        while pipes.get_map():
            for key, _ in pipes.select(remaining()):
                chunk = os.read(key.fd, 65536)
                if not chunk:
                    pipes.unregister(key.fileobj)
                    continue
                if key.data is stdout and first is None:
                    first = (time.perf_counter_ns() - start) / 1e6
                key.data.extend(chunk)
    return first, bytes(stdout), bytes(stderr)


def observe(cmd, cwd, home, timeout, *, environment=child_environment, record_faults=False):
    """Wait for this PID only. A cumulative child high-water mark would hide smaller samples."""
    faults = {}

    def reap():
        if not hasattr(os, "wait4"):
            child.wait()
            return (time.perf_counter_ns() - start) / 1e6, None, None
        _, status, usage = os.wait4(child.pid, 0)
        elapsed = (time.perf_counter_ns() - start) / 1e6
        child.returncode = os.waitstatus_to_exitcode(status)
        if record_faults:
            faults.update(minor_faults=usage.ru_minflt, major_faults=usage.ru_majflt)
        rss = usage.ru_maxrss if sys.platform == "darwin" else usage.ru_maxrss * 1024
        return elapsed, (usage.ru_utime + usage.ru_stime) * 1000, rss

    def output(stream):
        first = stream.read(1)
        seen = (time.perf_counter_ns() - start) / 1e6 if first else None
        return seen, first + stream.read()

    def remaining():
        seconds = timeout - (time.perf_counter_ns() - start) / 1e9
        if seconds <= 0:
            raise concurrent.futures.TimeoutError
        return seconds

    posix = os.name == "posix"
    env = environment(home)
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
        start = time.perf_counter_ns()
        with subprocess.Popen(cmd, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                              start_new_session=posix,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE) as child:
            if not posix:
                out = pool.submit(output, child.stdout)
                err = pool.submit(child.stderr.read)
            waiter = pool.submit(reap)
            try:
                if posix:
                    first, stdout, stderr = read_pipes(child, start, remaining)
                elapsed, cpu, rss = waiter.result(timeout=remaining())
                if not posix:
                    first, stdout = out.result()
                    stderr = err.result()
            except BaseException:
                if posix:
                    # The leader can already have exited while its group
                    # still holds a pipe. Popen.kill() would also poll and
                    # race the sole wait4 owner for the leader's status.
                    try:
                        os.killpg(child.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                else:
                    child.kill()
                concurrent.futures.wait([waiter])
                raise
    return dict(rc=child.returncode, process_ms=elapsed, first_stdout_ms=first,
                cpu_ms=cpu, peak_rss_bytes=rss, **faults), stdout, stderr


def confirm(sample, stdout, stderr, expected, project, phase, project_cache=False):
    markers = [line.strip() for line in stderr.splitlines() if b"Run route" in line]
    marker = ROUTE.fullmatch(markers[0]) if len(markers) == 1 else None
    repeat = phase in ("repeat", "repeat-edit")
    if project:
        route = "ProjectCachedVbc" if project_cache and repeat else "ProjectInterpreter"
    else:
        route = "CachedVbc" if repeat else "Interpreter"
    duration = float(marker[3]) if marker else None
    if duration is not None and not math.isfinite(duration):
        duration = None
    match = (duration is not None and marker[1] == route.encode()
             and marker[2] == (b"project" if project else b"script"))
    sample.update(route=marker[1].decode() if marker else None,
                  route_ms=duration,
                  stdout_sha256=hashlib.sha256(stdout).hexdigest(),
                  ok=sample["rc"] == 0 and stdout == expected and match)
    if not sample["ok"]:
        sample.update(expected_route=route, expected_sha256=hashlib.sha256(expected).hexdigest(),
                      stderr=stderr[:4000].decode(errors="replace"))


def trace_environment(home):
    # Trace variables opt out of project cache admission. Never feed these
    # processes into startup statistics or treat them as normal cache misses.
    return dict(child_environment(home), VERUM_TRACE_PHASES="1", VERUM_TRACE_LOADCOST="1",
                VERUM_TRACE_REGIMPL="1", VERUM_TRACE_CODEGEN_PATH="1")


def sibling_prelude(stderr, expected):
    """Within one invocation only. A fork still checks the sibling's body."""
    events = [line for line in stderr.splitlines()
              if line.startswith(b"[run_interpreter] sibling prelude")]
    if not expected and not events:
        return None
    if len(events) != 1 or not expected:
        raise ValueError("missing or unexpected sibling prelude trace")
    match = re.fullmatch(rb"\[run_interpreter\] sibling prelude hits (\d+)/(\d+) "
                         rb"eligible=(true|false) captured=(true|false)", events[0])
    if not match:
        raise ValueError("malformed sibling prelude trace")
    hits, siblings = int(match[1]), int(match[2])
    eligible, captured = match[3] == b"true", match[4] == b"true"
    # The producer of the snapshot cannot also count as a consumer.
    if (siblings != expected or hits >= siblings or (hits and not captured)
            or (captured and not eligible) or (eligible and siblings < 2)):
        raise ValueError("inconsistent sibling prelude trace")
    return dict(siblings=siblings, eligible=eligible, captured=captured, hits=hits)


def stdlib_work(stderr):
    """Count work observed on generated inputs, which declare no implementations."""
    sites = Counter()
    closure = None
    graph = []
    pruning = []
    extra = []
    passes = []
    stages = (b"register_filtered", b"keep_set_fixpoint", b"decode_extra_owners")
    for line in stderr.splitlines():
        if line.startswith(b"[regimpl]"):
            match = re.fullmatch(rb"\[regimpl\] proto=.+ for=.+ from=(.+\.rs:\d+:\d+)", line)
            if not match:
                raise ValueError("malformed implementation registration")
            site = match[1].decode().replace("\\", "/").split("/crates/")[-1]
            sites[site.removeprefix("crates/")] += 1
        elif line.startswith(b"[stdlib-registry]"):
            match = re.fullmatch(rb"\[stdlib-registry\] scoped closure=(\d+) modules, "
                                 rb"built=(\d+) in [0-9]+(?:\.[0-9]+)?ms", line)
            if not match or closure is not None:
                raise ValueError("expected one scoped standard library registry")
            closure = dict(modules=int(match[1]), built=int(match[2]))
        elif line.startswith(b"[reachable]"):
            match = re.fullmatch(rb"\[reachable\] wanted=(\d+) reached_qualified=(\d+) "
                                 rb"reached_modules=(\d+)", line)
            if not match:
                raise ValueError("malformed graph traversal")
            graph.append(dict(seeds=int(match[1]), qualified=int(match[2]), modules=int(match[3])))
        elif line.startswith(b"[mount-prune]"):
            if match := re.fullmatch(rb"\[mount-prune\] pass-2 supplemental merged_fns=(\d+)", line):
                extra.append(int(match[1]))
                continue
            match = re.fullmatch(rb"\[mount-prune\] entries=(\d+) total_fns=(\d+) "
                                 rb"kept_fns=(\d+) disabled=false", line)
            if not match or int(match[3]) > int(match[2]):
                raise ValueError("missing or inconsistent archive pruning")
            pruning.append(dict(entries=int(match[1]), total=int(match[2]), kept=int(match[3])))
        elif line.startswith(b"[loadcost]"):
            fields = line.split()
            if len(fields) < 2 or fields[1] not in stages:
                continue
            if not re.fullmatch(rb"\[loadcost\]\s+\w+\s+\d+\.\d+ ms", line):
                raise ValueError("malformed primary closure pass")
            passes.append(fields[1])
    # Each generated calibration links once. The last pass has no further
    # owners to decode. A dropped event cannot count as a saved pass.
    if not (sites and closure and len(graph) == len(pruning) == 1 and passes
            and len(passes) % 3 == 2
            and all(stage == stages[i % 3] for i, stage in enumerate(passes))):
        raise ValueError("incomplete standard library trace")
    if extra and (len(extra) != 1 or not 0 < extra[0] <= pruning[0]["total"] - pruning[0]["kept"]):
        raise ValueError("inconsistent supplemental merge")
    return dict(registrations=sum(sites.values()), registration_sites=dict(sorted(sites.items())),
                registry=closure, reachability=graph, primary_pruning=pruning,
                primary_closure_passes=passes.count(b"keep_set_fixpoint"), supplemental_merges=extra)


def workload(exe, args, project):
    tracing = getattr(args, "trace_stdlib_work", False)
    with tempfile.TemporaryDirectory(prefix="verum-scale-", dir=args.work_dir) as name:
        root = Path(name).resolve()
        cwd, home = root / "input", root / "home"
        cwd.mkdir()
        home.mkdir()
        script = "main.vr"
        if args.input:
            if project:
                # Match Manifest::manifest_path while preserving spelling on
                # case-insensitive volumes where both probes can succeed.
                names = {path.name for path in args.input.iterdir()}
                manifest = "Verum.toml" if "Verum.toml" in names else "verum.toml"
                shutil.copyfile(args.input / manifest, cwd / manifest)
                shutil.copytree(args.input / "src", cwd / "src")
            else:
                script = args.input.name
                shutil.copyfile(args.input, cwd / script)
            expected = args.stdout.read_bytes()
        else:
            files, expected = calibration(args.channels, args.stages, args.samples, project,
                                          modules=getattr(args, "modules", None))
            for relative, source in files.items():
                path = cwd / relative
                path.parent.mkdir(exist_ok=True)
                path.write_bytes(source.encode())
        sources = sorted(p for p in cwd.rglob("*") if p.is_file())
        result = dict(kind="project" if project else "script", samples=[],
                      inputs={str(p.relative_to(cwd)): digest(p) for p in sources},
                      lines=sum(len(p.read_bytes().splitlines()) for p in sources if p.suffix == ".vr"))
        phases = ["clean", "edit"] if tracing else ["clean"] + ["repeat"] * args.repeats
        if not tracing and not args.input:
            phases.extend(["edit", "repeat-edit"])
        for phase in phases:
            if phase == "edit":
                edited, expected = calibration(args.channels, args.stages, args.samples, project, True,
                                               modules=getattr(args, "modules", None))
                changed, = [k for k in files if files[k] != edited[k]]
                (cwd / changed).write_bytes(edited[changed].encode())
                result["edit"] = {changed: digest(cwd / changed)}
            cmd = [str(exe), "run", "--interp", "--timings", "." if project else script]
            try:
                if tracing:
                    # No previous image in either case, even for script runs.
                    phase_home = root / phase
                    phase_home.mkdir()
                    sample, stdout, stderr = observe(cmd, cwd, phase_home, args.timeout,
                                                     environment=trace_environment)
                else:
                    sample, stdout, stderr = observe(cmd, cwd, home, args.timeout)
            except concurrent.futures.TimeoutError:
                sample = dict(ok=False, timeout_s=args.timeout)
            else:
                confirm(sample, stdout, stderr, expected, project, phase, args.project_cache)
                if tracing:
                    sample = {k: v for k, v in sample.items() if not k.endswith(("_ms", "_bytes"))}
                    if sample["ok"]:
                        try:
                            work = stdlib_work(stderr)
                            count = sum(p.suffix == ".vr" for p in sources) - 1
                            work["sibling_prelude"] = sibling_prelude(stderr, count)
                            sample["stdlib_work"] = work
                        except ValueError as error:
                            sample.update(ok=False, trace_error=str(error))
            sample["phase"] = phase
            if not tracing:
                sample["cached_payload_bytes"] = sorted(
                    p.stat().st_size for p in (home / ".verum/script-cache").glob("*/cog.vbc"))
            result["samples"].append(sample)
            if not sample["ok"]:
                break
        return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--verum", required=True, type=Path)
    p.add_argument("--work-dir", required=True, type=Path)
    p.add_argument("--input", type=Path)
    p.add_argument("--stdout", type=Path)
    p.add_argument("--project-cache", action="store_true",
                   help="require ProjectCachedVbc on each unchanged project repeat")
    p.add_argument("--trace-stdlib-work", action="store_true",
                   help="count library work and sibling prelude reuse on generated clean and edited inputs in fresh homes "
                        "instead of timing runs or testing cache hits")
    p.add_argument("--channels", type=int, default=32)
    p.add_argument("--modules", type=int,
                   help="number of sibling modules, excluding main (default: one per channel)")
    p.add_argument("--stages", type=int, default=12)
    p.add_argument("--samples", type=int, default=1024)
    p.add_argument("--repeats", type=int, default=2)
    p.add_argument("--timeout", type=int, default=180)
    args = p.parse_args()
    if args.trace_stdlib_work and (args.project_cache or args.input):
        p.error("--trace-stdlib-work requires generated inputs and no --project-cache")
    if bool(args.input) != bool(args.stdout):
        p.error("existing workloads require --input and --stdout together")
    if min(args.channels, args.stages, args.samples, args.repeats, args.timeout) < 1:
        p.error("sizes, repeats and timeout must be positive")
    if args.modules is not None and (args.input or not 1 <= args.modules <= args.channels):
        p.error("--modules requires generated inputs and a value between 1 and --channels")
    exe = args.verum.resolve(strict=True)
    kinds = [args.input.is_dir()] if args.input else [False, True]
    schema = "verum.stdlib-work/1" if args.trace_stdlib_work else "verum.interpreter-workloads/1"
    report = dict(schema=schema, host=platform.platform(),
                  executable=str(exe), bytes=exe.stat().st_size, sha256=digest(exe),
                  input=str(args.input) if args.input else None,
                  require_project_cache=args.project_cache,
                  calibration=None if args.input else dict(channels=args.channels,
                      stages=args.stages, samples=args.samples, modules=args.modules or args.channels),
                  workloads=[workload(exe, args, kind) for kind in kinds])
    if digest(exe) != report["sha256"]:
        raise RuntimeError("executable changed during the measurement")
    print(json.dumps(report, indent=2))
    return int(any(not sample["ok"] for w in report["workloads"] for sample in w["samples"]))


if __name__ == "__main__":
    sys.exit(main())
