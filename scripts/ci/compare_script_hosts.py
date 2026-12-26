#!/usr/bin/env python3
"""Compare Verum, Python, Node, Bun and optionally Deno on one scratch volume.

Cold samples use new application homes. Repeats reuse the last cold home of
that host and workload. OS page caches stay warm. Loop timing includes function
calls and any JIT work in that process. Redirect stdout to retain the report.
"""
import argparse
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
import tempfile
import time

if __name__ == "__main__":
    sys.dont_write_bytecode = True
import measure_script_runtime as bench


PY_LOOP = f"""from time import perf_counter_ns

def step(value, i):
    return (value * 33 + i) % 1000003

def main():
    i, value = 0, 7
    start = perf_counter_ns()
    while i < {bench.ITERATIONS}:
        value = step(value, i)
        i += 1
    elapsed = perf_counter_ns() - start
    print(value, elapsed)

main()
"""
JS_LOOP = f"""function step(value, i) {{
    return (value * 33 + i) % 1000003;
}}

function main() {{
    let i = 0, value = 7;
    const start = process.hrtime.bigint();
    while (i < {bench.ITERATIONS}) {{
        value = step(value, i);
        i += 1;
    }}
    const elapsed = process.hrtime.bigint() - start;
    console.log(value + " " + elapsed.toString());
}}

main();
"""
SOURCES = {
    "vr": {"hello": bench.HELLO, "loop": bench.LOOP},
    "py": {"hello": 'print("hello")\n', "loop": PY_LOOP},
    "js": {"hello": 'console.log("hello");\n', "loop": JS_LOOP},
}
EXTENSIONS = {"verum": "vr", "python": "py", "node": "js", "bun": "js", "deno": "js"}
DENO_OFFLINE = ("--no-config", "--no-lock", "--no-remote", "--no-npm", "--cached-only", "--no-prompt")
RUN_FLAGS = {"verum": ("run", "--interp"), "deno": ("run", *DENO_OFFLINE, "--deny-net")}


def environment(root, host):
    env = {k: v for k, v in bench.child_environment(root).items()
           if not k.startswith(("NODE_", "BUN_", "DENO_", "PYTHON", "__PYVENV_", "VIRTUAL_ENV"))}
    env.update(PYTHONDONTWRITEBYTECODE="1", APPDATA=str(root), LOCALAPPDATA=str(root))
    if host == "deno":
        # Deno's system cache otherwise lives outside HOME on some hosts.
        env.update(DENO_DIR=str(root / ".deno"), DENO_NO_UPDATE_CHECK="1")
    return env


def version(host, exe, root, timeout):
    """Check the actual runtime and executable outside the timed samples."""
    if host == "python":
        probe = ["-c", "import json,sys; print(json.dumps(['python',sys.executable,sys.version]))"]
    elif host in ("node", "bun"):
        probe = ["-e", "console.log(JSON.stringify([typeof Bun === 'undefined' ? "
                 "process.release.name : 'bun', process.execPath, process.versions.bun || process.version]))"]
    elif host == "deno":
        probe = ["eval", *DENO_OFFLINE,
                 'console.log(JSON.stringify(["deno", Deno.execPath(), Deno.version.deno]))']
    else:
        probe = ["--version"]
    child = subprocess.run([str(exe), *probe], cwd=root, env=environment(root, host),
                           stdin=subprocess.DEVNULL, capture_output=True, check=True, timeout=timeout)
    if host == "verum":
        match = re.fullmatch(rb"verum (\S+)\r?\n", child.stdout)
        if not match:
            raise ValueError(f"unexpected Verum version from {exe}: {child.stdout[:200]!r}")
        return match[1].decode()
    actual, executable, reported = json.loads(child.stdout)
    if actual != host or not reported or not exe.samefile(executable):
        raise ValueError(f"expected a direct {host} executable {exe}, got {actual} at {executable}")
    return reported


def cpu_seconds():
    usage = bench.resource.getrusage(bench.resource.RUSAGE_CHILDREN)
    return usage.ru_utime + usage.ru_stime


def sample(command, host, root, name, cached, checksum, timeout):
    env = environment(root, host)
    if bench.resource:
        before = cpu_seconds()
    start = time.perf_counter_ns()
    child = subprocess.run(command, cwd=root, env=env, stdin=subprocess.DEVNULL,
                           capture_output=True, timeout=timeout)
    metrics = {"wall_ms": (time.perf_counter_ns() - start) / 1e6}
    if bench.resource:
        metrics["cpu_ms"] = (cpu_seconds() - before) * 1000
    if host == "verum":
        bench.validate_route(child, name, cached)
    elif child.returncode or child.stderr:
        raise RuntimeError(f"{command} exit={child.returncode}: {child.stderr[:1500]!r}")
    step = bench.parse_output(child.stdout, name, checksum)
    if name == "loop":
        metrics["ns_per_step"] = step
    return metrics


def run(args):
    if min(args.cold, args.warm, args.loops, args.timeout) < 1:
        raise ValueError("sample counts and timeout must be positive")
    work = args.work_dir.resolve(strict=True)
    paths = {host: getattr(args, host).resolve(strict=True) for host in EXTENSIONS
             if host != "deno" or getattr(args, host, None) is not None}
    if len({(p.stat().st_dev, p.stat().st_ino) for p in paths.values()}) != len(paths):
        raise ValueError("provide distinct executable paths")
    checksum = bench.expected_value()
    hosts, roots, order = {}, {}, []
    with tempfile.TemporaryDirectory(dir=work, prefix="script-hosts-") as tmp:
        for host, exe in paths.items():
            command = [str(exe), *RUN_FLAGS.get(host, ())]
            hosts[host] = {
                "executable": str(exe), "bytes": exe.stat().st_size, "device": exe.stat().st_dev,
                "sha256": bench.digest(exe), "extension": EXTENSIONS[host], "command": command,
                "version": version(host, exe, Path(tempfile.mkdtemp(dir=tmp)), args.timeout),
                "hello": {}, "loop": {},
            }
        sequence = list(paths)
        for phase, counts in (("cold", (args.cold, args.cold)), ("warm", (args.warm, args.loops))):
            for i in range(max(counts)):
                for offset, (name, count) in enumerate(zip(("hello", "loop"), counts)):
                    if i >= count:
                        continue
                    first = (i + offset + (phase == "warm")) % len(sequence)
                    row = sequence[first:] + sequence[:first]
                    order.append({"phase": phase, "workload": name, "hosts": row})
                    for host in row:
                        ext = EXTENSIONS[host]
                        filename = f"{name}.{ext}"
                        if phase == "cold":
                            roots[host, name] = Path(tempfile.mkdtemp(dir=tmp))
                            (roots[host, name] / filename).write_bytes(SOURCES[ext][name].encode())
                        command = [*hosts[host]["command"], filename]
                        values = sample(command, host, roots[host, name], name, phase == "warm",
                                        checksum, args.timeout)
                        bucket = hosts[host][name].setdefault(phase, {})
                        for metric, value in values.items():
                            bucket.setdefault(metric, []).append(value)
        for host, exe in paths.items():
            if bench.digest(exe) != hosts[host]["sha256"]:
                raise RuntimeError(f"executable changed while benchmarking {exe}")
            for name in ("hello", "loop"):
                for values in hosts[host][name].values():
                    for metric, samples in values.items():
                        values[metric] = bench.distribution(samples)
                    values.setdefault("cpu_ms", None)
    return {"schema": "verum.script-hosts/1", "host": platform.platform(),
            "work_dir": str(work), "device": work.stat().st_dev, "timeout_s": args.timeout,
            "steps": bench.ITERATIONS, "checksum": checksum, "source": SOURCES,
            "order": order, "hosts": hosts}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for engine in EXTENSIONS:
        parser.add_argument(f"--{engine}", type=Path, required=engine != "deno")
    parser.add_argument("--work-dir", type=Path, required=True)
    parser.add_argument("--cold", type=int, default=3)
    parser.add_argument("--warm", type=int, default=30)
    parser.add_argument("--loops", type=int, default=15)
    parser.add_argument("--timeout", type=int, default=180)
    print(json.dumps(run(parser.parse_args()), indent=2))
