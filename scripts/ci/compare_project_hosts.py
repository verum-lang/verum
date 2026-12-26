"""Run one application on five hosts with an optional Node interpreter control."""
import argparse
import concurrent.futures
from functools import partial
import json
import os
from pathlib import Path
import platform
import tempfile

import compare_script_hosts as hosts
import measure_interpreter_workloads as bench


def sources(language, channels, stages, samples, modules, edited, *, inline_stages=False):
    python = language == "python"
    ext = "py" if python else "mjs"
    result, imports, calls = {}, [], []
    for owner, read, gain, offset, steps in bench.curves(channels, stages, modules, edited):
        unit = f"sensor{owner}"
        definitions = []
        initial = f"(sample * {gain} + {offset}) % 1024"
        chain = [f"    x0 = {initial}" if python else f"    const x0 = {initial};"]
        for i, (name, pivot, delta, bias) in enumerate(steps):
            x = f"x{i}"
            if python:
                definitions.append(f"def {name}(x):\n"
                                   f"    return x - {delta} if x > {pivot} else x + {bias}")
                expr = (f"{x} - {delta} if {x} > {pivot} else {x} + {bias}"
                        if inline_stages else f"{name}({x})")
                chain.append(f"    x{i+1} = {expr}")
            else:
                definitions.append(f"function {name}(x) {{\n"
                                   f"    return x > {pivot} ? x - {delta} : x + {bias};\n}}")
                expr = (f"{x} > {pivot} ? {x} - {delta} : {x} + {bias}"
                        if inline_stages else f"{name}({x})")
                chain.append(f"    const x{i+1} = {expr};")
        call = f"        total = (total + {read}(stamp)) % 1000003"
        if python:
            definitions.append(f"def {read}(sample):\n" + "\n".join(chain) + f"\n    return x{stages}")
            imports.append(f"from {unit} import {read}")
            calls.append(call)
        else:
            definitions.append(f"export function {read}(sample) {{\n" + "\n".join(chain)
                               + f"\n    return x{stages};\n}}")
            imports.append(f'import {{ {read} }} from "./{unit}.mjs";')
            calls.append(call + ";")
        result.setdefault(f"{unit}.{ext}", []).extend(definitions)
    if python:
        entry = [*imports, "def main():", "    stamp = 0", "    total = 0",
                 f"    while stamp < {samples}:", *calls, "        stamp += 1",
                 "    print(total)", "main()"]
    else:
        entry = [*imports, "function main() {", "    let stamp = 0;", "    let total = 0;",
                 f"    while (stamp < {samples}) {{", *calls, "        stamp += 1;", "    }",
                 "    console.log(total);", "}", "main();"]
    return {f"main.{ext}": "\n".join(entry) + "\n",
            **{name: "\n\n".join(parts) + "\n" for name, parts in result.items()}}


def environment(home, *, host):
    env = hosts.environment(home, host)
    # Let imported modules use normal .pyc files in their own temporary tree.
    env.pop("PYTHONDONTWRITEBYTECODE", None)
    if host == "bun":
        env["BUN_RUNTIME_TRANSPILER_CACHE_PATH"] = str(home / "bun")
    return env


def stage(root, before, after):
    changed = {}
    for path, text in after.items():
        if before.get(path) == text:
            continue
        dest = root / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(text.encode())
        if not before:
            # Leave a full timestamp tick for bytecode caches with second
            # granularity. No artificial delay is charged to the application.
            t = int(dest.stat().st_mtime) - 2
            os.utime(dest, (t, t))
        changed[path] = bench.digest(dest)
    if before and len(changed) != 1:
        raise ValueError("the edit must change exactly one file")
    return changed


def run(args):
    modules = args.channels if args.modules is None else args.modules
    if min(modules, args.stages, args.samples, args.repeats, args.timeout) <= 0 or modules > args.channels:
        raise ValueError("invalid dimensions or timeout")
    spec = (args.channels, args.stages, args.samples)
    inline = getattr(args, "inline_stages", False)
    files, expected = {}, {}
    for edit in (False, True):
        vr, expected[edit] = bench.calibration(*spec, True, edited=edit, modules=modules,
                                               inline_stages=inline)
        files[edit] = {"verum": vr, **{lang: sources(lang, *spec, modules, edit, inline_stages=inline)
                                      for lang in ("python", "js")}}
    if expected[False] == expected[True]:
        raise ValueError("the reference result must change after the edit")
    commands = {"verum": ["run", "--interp", "--timings", "."], "python": ["main.py"],
                "node": ["main.mjs"], "bun": ["main.mjs"],
                "deno": [*hosts.RUN_FLAGS["deno"], "main.mjs"]}
    if getattr(args, "include_node_jitless", False):
        commands["node_jitless"] = ["--jitless", "main.mjs"]
    report = dict(schema="verum.project-hosts/1", host=platform.platform(), channels=spec[0],
                  stages=spec[1], samples=spec[2], modules=modules, hosts={}, order=[],
                  inline_stages=inline, stage_evaluations=spec[0] * spec[1] * spec[2],
                  expected_stdout=[expected[edit].decode() for edit in (False, True)])
    with tempfile.TemporaryDirectory(dir=args.work_dir) as base:
        for host, argv in commands.items():
            engine = "node" if host == "node_jitless" else host
            exe = getattr(args, engine).resolve(strict=True)
            root = Path(base).resolve() / host
            (root / "home").mkdir(parents=True)
            (root / "app").mkdir()
            lang = host if host in ("python", "verum") else "js"
            report["hosts"][host] = dict(
                version=hosts.version(engine, exe, root / "home", args.timeout),
                command=[str(exe), *argv], sha256=bench.digest(exe), samples=[],
                inputs=stage(root / "app", {}, files[False][lang]))
        for i, phase in enumerate(["clean", *(["repeat"] * args.repeats), "edit", "repeat-edit"]):
            order = list(commands)
            order = order[i % len(order):] + order[:i % len(order)]
            report["order"].append(order)
            for host in order:
                root = Path(base).resolve() / host
                row = report["hosts"][host]
                lang = host if host in ("python", "verum") else "js"
                if phase == "edit":
                    row["edit"] = stage(root / "app", files[False][lang], files[True][lang])
                answer = expected[phase in ("edit", "repeat-edit")]
                try:
                    sample, stdout, stderr = bench.observe(row["command"], root / "app",
                                                          root / "home", args.timeout,
                                                          environment=partial(environment, host=host))
                except concurrent.futures.TimeoutError:
                    sample = dict(ok=False, timeout_s=args.timeout)
                else:
                    if host == "verum":
                        bench.confirm(sample, stdout, stderr, answer, True, phase, True)
                    else:
                        sample.update(ok=sample["rc"] == 0 and stdout == answer,
                                      stdout=stdout[:100].decode(errors="replace"))
                        if not sample["ok"]:
                            sample["stderr"] = stderr[:2000].decode(errors="replace")
                sample["phase"] = phase
                row["samples"].append(sample)
                if not sample["ok"]:
                    return report, False
        for row in report["hosts"].values():
            if bench.digest(Path(row["command"][0])) != row["sha256"]:
                raise RuntimeError("executable changed during comparison")
    return report, True


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("verum", "node", "bun", "deno", "python", "work-dir"):
        parser.add_argument(f"--{name}", type=Path, required=True)
    parser.add_argument("--channels", type=int, default=96)
    parser.add_argument("--modules", type=int)
    parser.add_argument("--samples", type=int, default=1024)
    parser.add_argument("--stages", type=int, default=24)
    parser.add_argument("--repeats", type=int, default=3)
    parser.add_argument("--timeout", type=int, default=300)
    parser.add_argument("--include-node-jitless", action="store_true",
                        help="Also run the same Node executable with --jitless in its own home")
    parser.add_argument("--inline-stages", action="store_true",
                        help="Replace stage calls with their expressions on every host. "
                             "Keep all declarations, module edges and calibration inputs.")
    results, ok = run(parser.parse_args())
    print(json.dumps(results, indent=2))
    raise SystemExit(0 if ok else 1)
