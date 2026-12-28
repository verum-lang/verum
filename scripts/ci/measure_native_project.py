"""Measure the LLVM pipeline and code footprint of a clean Verum project build.

Use the exact sensor calibration sources shared with compare_project_hosts.
Each compiler gets an empty project, home and output directory. The measurement
separates object emission from an optional clean link and checked native runs.
Imports in a relocatable object are linker requirements at that stage.
"""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile
import time

import measure_interpreter_workloads as bench


def pipeline(stderr):
    passes = re.findall(rb"^\[verum-passes\] running: (\S+) \(", stderr, re.M)
    if not passes:
        raise ValueError("missing LLVM pass trace")
    return [value.decode("ascii") for value in passes]


def code_sections(headers, object_size):
    """LLVM classifies executable sections independently of their platform names."""
    sections = []
    for line in headers.splitlines():
        fields = line.split()
        if not fields or not fields[0].isdigit() or "TEXT" not in fields:
            continue
        index, name, size, _, kind = fields
        if kind != "TEXT" or not re.fullmatch(r"[0-9a-fA-F]+", size):
            raise ValueError(f"invalid section header {line}")
        sections.append(dict(index=int(index), name=name, size=int(size, 16)))
    total = sum(section["size"] for section in sections)
    if not 0 < total <= object_size or len({s["index"] for s in sections}) != len(sections):
        raise ValueError("absent, duplicate or inconsistent code sections")
    return sections


def build(exe, project, home, args, timeout, override):
    env = bench.child_environment(home)
    env.update(VERUM_TRACE_PASSES="1", VERUM_NO_OBJECT_CACHE="1", RAYON_NUM_THREADS="1")
    if override is not None:
        env["VERUM_PASSES_OVERRIDE"] = override
    start = time.monotonic_ns()
    proc = subprocess.run([exe, *args], cwd=project, env=env, capture_output=True, timeout=timeout)
    elapsed = time.monotonic_ns() - start
    if proc.returncode:
        raise RuntimeError(f"native build exited {proc.returncode}\n"
                           + (proc.stderr + proc.stdout).decode(errors="replace")[-3000:])
    actual = pipeline(proc.stderr)
    if override is not None and actual != [override]:
        raise ValueError(f"expected a single {override} pipeline, observed {actual}")
    return elapsed, actual


def fresh(root, files):
    home, project = root / "home", root / "app"
    if project.exists():
        raise ValueError("measurement requires a fresh project")
    home.mkdir()
    project.mkdir()
    for name, source in files.items():
        path = project / name
        path.parent.mkdir(exist_ok=True, parents=True)
        path.write_bytes(source.encode())
    return project, home


def measure(exe, root, files, tools, timeout, override=None):
    project, home = fresh(root, files)
    inputs = {name: bench.digest(project / name) for name in files}
    binary = bench.digest(exe)
    args = ["build", "--release", "--emit-obj", "--jobs", "1", "--timings"]
    elapsed, passes = build(exe, project, home, args, timeout, override)
    if binary != bench.digest(exe) or any(bench.digest(project / p) != h for p, h in inputs.items()):
        raise ValueError("compiler or input changed during measurement")
    output = project / "target" / "release"
    objects = [p for p in (output / "calibration.o", output / "calibration.obj") if p.is_file()]
    if len(objects) != 1 or objects[0].is_symlink() or not objects[0].resolve().is_relative_to(project.resolve()):
        raise ValueError("expected exactly one fresh object in the project release directory")
    obj = objects[0]

    def inspect(tool, *flags):
        return subprocess.check_output([tools / tool, *flags, obj], text=True, timeout=timeout)

    size = obj.stat().st_size
    sections = code_sections(inspect("llvm-objdump", "--section-headers"), size)
    undefined = inspect("llvm-nm", "--undefined-only", "--format=just-symbols").splitlines()
    return dict(compiler_sha256=binary, inputs=inputs, args=args, build_wall_ns=elapsed,
                pipelines=passes, override=override, object_bytes=size, object_sha256=bench.digest(obj),
                sections=sections, code_bytes=sum(s["size"] for s in sections),
                undefined=sorted(undefined))


def execute(exe, root, files, expected, row, timeout, repeats):
    project, home = fresh(root, files)
    args = ["build", "--release", "--jobs", "1", "--timings"]
    elapsed, passes = build(exe, project, home, args, timeout, row["override"])
    if passes != row["pipelines"]:
        raise ValueError("linking build used a different LLVM pipeline")
    output = project / "target/release"
    binaries = [path for path in (output / "calibration", output / "calibration.exe") if path.is_file()]
    if len(binaries) != 1 or binaries[0].is_symlink() or not binaries[0].resolve().is_relative_to(project.resolve()):
        raise ValueError("expected exactly one fresh native executable")
    program = binaries[0]
    digest = bench.digest(program)
    runs = []
    for _ in range(repeats):
        sample, stdout, stderr = bench.observe([program], project, home, timeout)
        if sample["rc"] or stdout != expected or stderr:
            raise ValueError(f"native output mismatch: {sample['rc']} {stdout[:200]!r} {stderr[:200]!r}")
        runs.append(sample)
    if (bench.digest(exe) != row["compiler_sha256"] or bench.digest(program) != digest
            or any(bench.digest(project / p) != h for p, h in row["inputs"].items())):
        raise ValueError("compiler, executable or input changed during measurement")
    return dict(args=args, build_wall_ns=elapsed, pipelines=passes, executable_sha256=digest,
                executable_bytes=program.stat().st_size, output=expected.decode(), samples=runs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--llvm-bin", type=Path, required=True)
    parser.add_argument("--work-dir", type=Path)
    parser.add_argument("--timeout", type=int, default=600)
    parser.add_argument("--inline-stages", action="store_true")
    parser.add_argument("--runs", type=int, default=0, help="also build a native executable and validate N runs")
    parser.add_argument("--passes", choices=["always-inline,globaldce", "globaldce,default<O1>",
                                            "globaldce,default<O2>", "globaldce,default<O3>"],
                        help="hold the compiler and target machine fixed while varying LLVM IR passes")
    parser.add_argument("compilers", nargs="+", type=Path)
    args = parser.parse_args()
    if args.runs < 0 or args.timeout <= 0:
        parser.error("invalid repeat count or timeout")
    files, expected = bench.calibration(96, 24, 16384, True, modules=96, inline_stages=args.inline_stages)
    tools = args.llvm_bin.resolve(strict=True)
    for exe in args.compilers:
        with tempfile.TemporaryDirectory(dir=args.work_dir) as directory:
            row = measure(exe.resolve(strict=True), Path(directory), files, tools, args.timeout, args.passes)
        if args.runs:
            with tempfile.TemporaryDirectory(dir=args.work_dir) as directory:
                row["native"] = execute(exe.resolve(strict=True), Path(directory), files, expected,
                                        row, args.timeout, args.runs)
        print(json.dumps(row, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
