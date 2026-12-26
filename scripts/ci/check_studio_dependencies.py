#!/usr/bin/env python3
"""Check each standalone Studio graph without unifying it with the CLI.

This checks dependency resolution. It cannot establish link or runtime parity.
"""

import json
from pathlib import Path
import subprocess


ROOT = Path(__file__).resolve().parents[2]
REQUIRED = {
    "verum_workbench", "verum_lsp", "verum_source_proof", "verum_kernel",
    "verum_verification", "verum_smt", "z3-sys", "verum_cbgr", "verum_vbc",
}
DEBUGGER = {"codegen", "compression", "table_dispatch"}


def validate(output: str, accelerated: bool) -> None:
    packages = set()
    vbc = set()
    for line in output.splitlines():
        # {p} includes a version and can contain a path with spaces.
        package, features = line.removesuffix(" (*)").split("\t", 1)
        name = package.split()[0]
        packages.add(name)
        if name == "verum_vbc":
            vbc.update(features.split(","))

    errors = []
    if missing := REQUIRED - packages:
        errors.append(f"missing dependencies {sorted(missing)}")
    if missing := DEBUGGER - vbc:
        errors.append(f"missing debugger features {sorted(missing)}")
    if ("mlir-jit" in vbc) != accelerated:
        errors.append(f"unexpected VBC feature set {sorted(vbc)}")
    if accelerated:
        if "verum_mlir_sys" not in packages:
            errors.append("default Studio lost its MLIR backend")
    else:
        native = {name for name in packages if name.startswith((
            "verum_codegen", "verum_llvm", "verum_mlir", "verum_lld",
            "llvm-sys", "mlir-sys", "lld-sys",
        ))}
        if native:
            errors.append(f"native backend in CPU build {sorted(native)}")
    if errors:
        raise ValueError(", ".join(errors))


def main() -> None:
    hosts = json.loads((ROOT / ".github/verum-hosts.json").read_text())["include"]
    if not hosts:
        raise SystemExit("empty host matrix")
    for host in hosts:
        target = host["triple"]
        for accelerated in (False, True):
            command = [
                "cargo", "tree", "--locked", "--color", "never", "--target", target,
                "-p", "verum_workbench", "-e", "normal,build", "--prefix", "none",
                "--format", "{p}\t{f}",
            ]
            if not accelerated:
                command.append("--no-default-features")
            label = f"{target} {'default' if accelerated else 'CPU'}"
            graph = subprocess.check_output(command, cwd=ROOT, text=True)
            try:
                validate(graph, accelerated)
            except ValueError as error:
                raise SystemExit(f"{label} — {error}") from error
            print(f"{label} OK")


if __name__ == "__main__":
    main()
