"""Verify the shared VBC declaration passes used by ordinary compilation and the stdlib.

The source and archive entry points use the same collector with different
source parents. Check the calls that connect them, including the declaration
interface used for cyclic dependencies. A separate bootstrap pass can silently
change the shipped archive while single-module tests still pass (T0640, T0692).
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
CODEGEN = REPO / "crates/verum_vbc/src/codegen/mod.rs"
INTERFACE = CODEGEN.with_name("declaration_interface.rs")
BOOTSTRAP = REPO / "crates/verum_compiler/src/pipeline/stdlib_bootstrap.rs"

# Every key is a grouping to inspect. Values are its direct passes in source
# order. An edge to a grouping is required even if its body still exists.
SHARED = "collect_owned_unit_declarations"
COVERAGE = {
    "collect_all_declarations": ("collect_unit_declarations",),
    "collect_unit_declarations": (SHARED,),
    SHARED: (
        "selected_source_module",
        "prepare_owned_unit_declarations",
        "collect_prepared_owned_declarations",
    ),
    # All source namespaces must be known before resolving a file's imports.
    "prepare_owned_unit_declarations": (
        "collect_source_module_owners",
        "collect_module_exports",
        "collect_protocol_definitions",
        "run_owned_declaration_prepasses",
    ),
    # Each pass runs across the unit before the next pass starts.
    "run_owned_declaration_prepasses": (
        "claim_unit_source_type_identities",
        "register_declared_type_aliases",
        "collect_blanket_impls",
        "pregenerate_ffi_struct_layouts",
    ),
    "claim_unit_source_type_identities": ("claim_declared_type_items",),
    "collect_prepared_owned_declarations": ("collect_prepared_owned_declarations_inner",),
    "collect_prepared_owned_declarations_inner": (
        "collect_sibling_declarations",
        "declared_field_type_names",
        "retain_default_method_types",
    ),
}

# These operations filter individual items, set lexical scope, or propagate errors.
# The passes invoked via the scoped codegen closure are checked individually.
SUPPORT = {
    "should_compile_item",
    "check_source_declaration_error",
    "source_file_owner",
    "with_owned_source_scope",
}

# Ignore example calls and braces in prose, diagnostics and raw string literals.
NON_CODE = re.compile(
    r'//[^\n]*|/\*.*?\*/|\b[bc]?r(?P<hash>#{0,255})".*?"(?P=hash)'
    r'|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\\n])\'',
    re.DOTALL,
)
CALL = re.compile(r"\b(\w+)\s*\.\s*(\w+)\s*\(")
SCOPED = re.compile(r"self\.with_owned_source_scope\(parent,module,\|(\w+)\|\{?\1\.(\w+)\(")
SCOPED_PASSES = {
    "prepare_owned_unit_declarations": ("collect_protocol_definitions",),
    "run_owned_declaration_prepasses": COVERAGE["run_owned_declaration_prepasses"],
}
PASSES = {name for sequence in COVERAGE.values() for name in sequence}


def read_code(path: Path) -> str:
    return NON_CODE.sub(" ", path.read_text(encoding="utf-8"))


def compact(block: str) -> str:
    """Keep multiline calls and optional trailing argument commas equivalent."""
    return re.sub(r"\s+|,(?=\s*\))", "", block)


def body(source: str, name: str) -> str:
    match = re.search(rf"\bfn\s+{name}\s*\([^{{;]*\{{", source)
    if not match:
        raise ValueError(f"missing declaration stage `{name}`")
    depth = 1
    for brace in re.compile(r"[{}]").finditer(source, match.end()):
        depth += 1 if brace[0] == "{" else -1
        if depth == 0:
            return source[match.end():brace.start()]
    raise ValueError(f"unterminated declaration stage `{name}`")


def shared_failures(source: str) -> list[str]:
    failures = []
    for stage, expected in COVERAGE.items():
        block = body(source, stage)
        scoped = SCOPED.findall(compact(block))
        receivers = {"self", "codegen", *(receiver for receiver, _ in scoped)}
        actual = tuple(
            name for receiver, name in CALL.findall(block)
            if receiver in receivers and name not in SUPPORT
        )
        for name in sorted(set(actual) - set(expected)):
            failures.append(f"UNCLASSIFIED pre-pass `{name}` in `{stage}`")
        for name in sorted(set(expected) - set(actual)):
            failures.append(f"STALE COVERAGE entry `{name}` in `{stage}`")
        if set(actual) == set(expected) and actual != expected:
            failures.append(f"Changed pass order or multiplicity in `{stage}`: {actual}")
        for name in SCOPED_PASSES.get(stage, ()):
            if name not in {method for _, method in scoped}:
                failures.append(f"Missing source scope for `{name}` in `{stage}`")

    # The same target-selected (parent, module) pairs must reach both halves.
    shared = compact(body(source, SHARED))
    for stage in ("prepare_owned_unit_declarations", "collect_prepared_owned_declarations"):
        if f"self.{stage}(&active)" not in shared:
            failures.append(f"`{stage}` must consume the active source owners")
    wrapper = compact(body(source, "collect_unit_declarations"))
    if f"self.{SHARED}(&owned)" not in wrapper:
        failures.append("The source collector must forward the owned modules")
    return failures


def bake_failures(bootstrap: str, interface: str) -> list[str]:
    failures = []
    # The whole-graph interface and the executable unit each have one entry.
    # A presence check alone would miss a second, bootstrap-only sequence.
    entries = {
        ("codegen", SHARED),
        ("declarations", "collect_owned_declaration_interface"),
    }
    seen = []
    for receiver, name in CALL.findall(bootstrap):
        if receiver not in {"codegen", "declarations"}:
            continue
        if (receiver, name) in entries:
            seen.append((receiver, name))
        elif name.startswith("collect_") or name in PASSES or name == "run_unit_declaration_prepasses":
            failures.append(f"the bake calls `{receiver}.{name}(...)` directly")
    if set(seen) != entries or len(seen) != len(entries):
        failures.append("Expected one declaration interface and one executable collector in the bake")

    driver = body(bootstrap, "compile_core_with_origin")
    executable = body(bootstrap, "compile_core_module_from_ast")
    graph = body(bootstrap, "collect_core_declaration_interfaces")
    metadata = body(interface, "collect_owned_declaration_interface")
    phases = ["collect_core_declaration_interfaces", "compile_core_module_from_ast"]
    actual = [name for receiver, name in CALL.findall(driver) if receiver == "self" and name in phases]
    if actual != phases:
        failures.append(f"Expected ordered stdlib phases {phases}, found {actual}")
    for receiver, name in CALL.findall(metadata):
        if receiver == "self" and name != SHARED and (name.startswith("collect_") or name in PASSES):
            failures.append(f"the declaration interface calls `self.{name}(...)` directly")
    for block, receiver, method, argument in (
        (executable, "codegen", SHARED, "ast_modules"),
        (graph, "declarations", "collect_owned_declaration_interface", "&sources"),
        (metadata, "self", SHARED, "sources"),
    ):
        call = f"{receiver}.{method}({argument})"
        if CALL.findall(block).count((receiver, method)) != 1 or call not in compact(block):
            failures.append(f"expected exactly one `{call}` on the stdlib path")
    return failures


def main() -> int:
    try:
        failures = shared_failures(read_code(CODEGEN))
        failures.extend(bake_failures(read_code(BOOTSTRAP), read_code(INTERFACE)))
    except OSError as error:
        print(f"check_bake_prepass_parity: cannot read sources: {error}", file=sys.stderr)
        return 2
    except ValueError as error:
        failures = [str(error)]
    if failures:
        print("check_bake_prepass_parity: FAILED")
        print("\n".join(failures))
        return 1
    print(f"check_bake_prepass_parity: OK — {len(PASSES - COVERAGE.keys())} pre-pass(es) classified")
    return 0


if __name__ == "__main__":
    sys.exit(main())
