#!/usr/bin/env python3
"""Gate separately resolved runtime products for each host, before linking.

Use CARGO_NET_OFFLINE=true with a populated Cargo cache. This gate checks
dependencies and feature propagation only. Packaging and binary checks still
need to exercise a matching CLI, native worker, Studio and standard library.
"""

from dataclasses import dataclass
import json
from pathlib import Path
import subprocess


ROOT = Path(__file__).resolve().parents[2]


@dataclass(frozen=True)
class Product:
    label: str
    package: str
    features: str
    native: bool
    studio: bool
    sidecar: bool


PRODUCTS = (
    Product("runtime", "verum_cli", "runtime,stdlib-sidecar", False, False, True),
    Product("native", "verum_cli", "runtime,embedded-aot,stdlib-sidecar", True, False, True),
    Product("studio", "verum_workbench", "stdlib-sidecar", False, True, True),
    Product("cli-default", "verum_cli", "", True, True, False),
    Product("cli-cpu-studio", "verum_cli", "runtime,embedded-studio", False, True, False),
)

NATIVE = {"verum_codegen", "verum_llvm", "verum_llvm_sys", "verum_mlir", "verum_mlir_sys"}
NATIVE_PREFIXES = (
    "verum_codegen", "verum_llvm", "verum_mlir", "verum_lld", "verum_tblgen",
    "llvm-sys", "mlir-sys", "lld-sys", "tblgen", "inkwell", "melior",
)


def command(target, product):
    # A single package per invocation. Workspace-wide feature unification
    # could both hide missing functionality and reintroduce a native backend.
    args = [
        "cargo", "tree", "--locked", "--color", "never", "--target", target,
        "-p", product.package, "--edges", "normal,build", "--prefix", "none",
        "--format", "{p}\t{f}",
    ]
    if product.features:
        args.extend(["--no-default-features", "--features", product.features])
    return args


def validate(product, output):
    graph = {}
    for line in output.splitlines():
        # {p} can include spaces and proc-macro markers. A repeated Cargo
        # node ends in (*) and may have no features.
        package, sep, flags = line.removesuffix(" (*)").rpartition("\t")
        if not sep or not package.split():
            raise ValueError(f"malformed cargo tree row {line!r}")
        name = package.split()[0]
        graph.setdefault(name, set()).add(frozenset(filter(None, flags.split(","))))
    if next(iter(graph), None) != product.package:
        raise ValueError(f"expected a graph rooted at {product.package}")

    required = {
        "verum_compiler", "verum_lsp", "verum_kernel", "verum_vbc",
        "verum_types", "verum_cbgr", "verum_verification", "verum_smt", "z3", "z3-sys",
    }
    errors = []

    def feature(package, flag, enabled=True):
        # Check each feature variant independently. A build dependency
        # must not cover for a missing capability of its target variant.
        for flags in graph.get(package, ()):
            if (flag in flags) != enabled:
                state = "missing" if enabled else "unexpected"
                errors.append(f"{state} {package}/{flag}")
                break

    for flag in ("codegen", "compression", "table_dispatch"):
        feature("verum_vbc", flag)  # bytecode generation is required even without LLVM
    feature("verum_cbgr", "smt")
    feature("verum_types", "smt")
    feature("verum_compiler", "embed-stdlib-source")
    feature("verum_compiler", "stdlib-sidecar", product.sidecar)
    feature("verum_compiler", "aot", product.native)
    feature("verum_vbc", "mlir-jit", product.native)
    if product.package == "verum_cli":
        required.add("verum_dap")
        feature("verum_cli", "runtime")
        feature("verum_cli", "verification")
        feature("verum_cli", "embedded-aot", product.native)
        feature("verum_cli", "embedded-studio", product.studio)
        feature("verum_cli", "stdlib-sidecar", product.sidecar)
        feature("verum_compiler", "smt-verification")
    else:
        feature("verum_workbench", "release-sdk")
        feature("verum_workbench", "stdlib-sidecar")
        if "verum_cli" in graph:
            errors.append("standalone Studio depends on verum_cli")

    if product.studio:
        required.update(("verum_workbench", "verum_source_proof"))
        feature("verum_workbench", "mlir-jit", product.native)
    elif "verum_workbench" in graph:
        errors.append("unexpected verum_workbench")
    if product.native:
        required.update(NATIVE)
        feature("verum_codegen", "aot")
        feature("verum_llvm_sys", "lld")
    elif leaked := sorted(name for name in graph if name.startswith(NATIVE_PREFIXES)):
        errors.append(f"native dependencies in CPU product {leaked}")
    if missing := required - graph.keys():
        errors.append(f"missing packages {sorted(missing)}")
    if errors:
        raise ValueError(", ".join(errors))


def main():
    hosts = json.loads((ROOT / ".github/verum-hosts.json").read_text())["include"]
    if not hosts:
        raise SystemExit("empty host matrix")
    for host in hosts:
        target = host["triple"]
        for product in PRODUCTS:
            label = f"{target} {product.label}"
            try:
                output = subprocess.check_output(command(target, product), cwd=ROOT, text=True)
                validate(product, output)
            except (ValueError, subprocess.CalledProcessError) as error:
                raise SystemExit(f"{label} — {error}") from error
            print(f"{label} OK", flush=True)


if __name__ == "__main__":
    main()
