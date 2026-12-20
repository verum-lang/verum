"""Verify the shared VBC declaration passes used by ordinary compilation and the stdlib.

The source and archive entry points use the same collector with different
source parents. Check the calls that connect them, including the declaration
interface used for cyclic dependencies. A separate bootstrap pass can silently
change the shipped archive while single-module tests still pass (T0640, T0692).
"""

from __future__ import annotations

import re
import sys
from collections import Counter
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
CODEGEN = REPO / "crates/verum_vbc/src/codegen/mod.rs"
INTERFACE = CODEGEN.with_name("declaration_interface.rs")
BOOTSTRAP = REPO / "crates/verum_compiler/src/pipeline/stdlib_bootstrap.rs"
PRECOMPILE = REPO / "crates/verum_compiler/src/precompile.rs"
PRECOMPILER = REPO / "crates/verum_stdlib_precompiler/src/main.rs"

# Every key is a grouping to inspect. Values are its direct passes in source
# order. An edge to a grouping is required even if its body still exists.
SHARED = "collect_owned_unit_declarations"
INTERFACE_ENTRY = "collect_owned_declaration_interface_with_blankets"
WORKER = "compile_core_module_from_snapshot"
CATALOG = "compile_core_module_from_ast_with_catalog"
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
    r'//[^\n]*|/\*|\b[bc]?r(?P<hash>#{0,255})".*?"(?P=hash)'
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
    # Rust allows nested block comments. Stop at the matching outer delimiter
    # so a commented-out collector cannot satisfy a required edge.
    source = path.read_text(encoding="utf-8")
    code = []
    start = 0
    while token := NON_CODE.search(source, start):
        code.append(source[start:token.start()])
        code.append(" " if token[0].startswith("/") else '""')
        start = token.end()
        if token[0] == "/*":
            depth = 1
            for delimiter in re.compile(r"/\*|\*/").finditer(source, start):
                depth += 1 if delimiter[0] == "/*" else -1
                if depth == 0:
                    start = delimiter.end()
                    break
            else:
                raise ValueError(f"unterminated block comment in {path}")
    code.append(source[start:])
    return "".join(code)


def compact(block: str) -> str:
    """Keep multiline calls and optional trailing argument commas equivalent."""
    return re.sub(r"\s+|,(?=\s*\))", "", block)


def closing_brace(source: str, start: int, name: str) -> int:
    """Find the end of a stripped Rust block, starting just after its '{'."""
    depth = 1
    for brace in re.compile(r"[{}]").finditer(source, start):
        depth += 1 if brace[0] == "{" else -1
        if depth == 0:
            return brace.start()
    raise ValueError(f"unterminated declaration stage `{name}`")


def body(source: str, name: str) -> str:
    match = re.search(rf"\bfn\s+{name}\s*(?:<[^{{;]*?>\s*)?\([^{{;]*\{{", source)
    if not match:
        raise ValueError(f"missing declaration stage `{name}`")
    return source[match.end():closing_brace(source, match.end(), name)]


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


def require_calls(failures: list[str], block: str, *calls: str) -> None:
    """Require a single call per method, with the given arguments and order."""
    previous = -1
    for call in calls:
        receiver, method = call.split("(", 1)[0].split(".")
        positions = [
            match.start() for match in CALL.finditer(block)
            if match.groups() == (receiver, method)
        ]
        if len(positions) != 1 or not compact(block[positions[0]:]).startswith(call):
            failures.append(f"expected exactly one `{call}` on the stdlib path")
            continue
        if positions[0] < previous:
            failures.append(f"Changed stdlib pass order at `{call}`")
        previous = positions[0]


def check_collectors(
    failures: list[str], source: str, label: str, receivers: set[str],
    entries: Counter[tuple[str, str]],
) -> None:
    """Also reject extra passes outside the expected function bodies."""
    seen = Counter()
    for receiver, method in CALL.findall(source):
        if receiver not in receivers:
            continue
        if (receiver, method) in entries:
            seen[receiver, method] += 1
        elif method.startswith("collect_") or method in PASSES or method == "run_unit_declaration_prepasses":
            failures.append(f"{label} calls `{receiver}.{method}(...)` directly")
    if seen != entries:
        failures.append(f"Changed collector multiplicity in {label}: {dict(seen)}")


def check_driver(failures: list[str], driver: str) -> None:
    # Both arms call a free function. Counting two calls in the entire file
    # would accept two serial calls and a parallel arm bypassing collection.
    graph = "self.collect_core_declaration_interfaces(&all_parsed_modules,&config,&target)"
    require_calls(failures, driver, graph)
    serial = re.search(r"\bif\s+workers\s*<=\s*1\s*\{", driver)
    if not serial:
        raise ValueError("missing serial stdlib branch")
    end = closing_brace(driver, serial.end(), "serial stdlib branch")
    parallel = re.compile(r"\s*else\s*\{").match(driver, end + 1)
    if not parallel:
        raise ValueError("missing parallel stdlib branch")
    last = closing_brace(driver, parallel.end(), "parallel stdlib branch")
    before = compact(driver[:serial.start()])
    freeze = "letsnapshot=BootstrapDeclarationSnapshot{"
    if not 0 <= before.find(graph) < before.find(freeze):
        failures.append("Expected ordered stdlib phases: declaration graph, snapshot, workers")
    if "blanket_impls:std::mem::take(&mutself.global_blanket_impl_registry)" not in before:
        failures.append("The snapshot must carry the graph's blanket implementations")
    if re.search(r"\bcompile_core_module_from_ast(?:_with_catalog)?\s*\(", driver):
        failures.append("the stdlib driver calls the non-snapshot compiler")
    if len(re.findall(rf"\b{WORKER}\s*\(", driver)) != 2:
        failures.append("Expected exactly two stdlib worker call sites")
    for mode, block in (
        ("serial", driver[serial.end():end]),
        ("parallel", driver[parallel.end():last]),
    ):
        code = compact(block)
        files = "let(_,files)=&all_parsed_modules[orig_idx];"
        worker = f"{WORKER}(&snapshot,&resolved_modules[orig_idx],files.as_slice(),&config,&target,orig_idx,"
        if not 0 <= code.find(files) < code.find(worker) or code.count(worker) != 1:
            failures.append(f"The {mode} branch must pass the matching files and snapshot to `{WORKER}`")


def bake_failures(bootstrap: str, interface: str) -> list[str]:
    failures = []
    check_driver(failures, body(bootstrap, "compile_core_with_origin"))
    graph = body(bootstrap, "collect_core_declaration_interfaces")
    executable = body(bootstrap, WORKER)
    metadata = body(interface, INTERFACE_ENTRY)
    owned_files = "files.iter().map(|file|(file.owner.as_str(),&file.ast))"
    owners = f"all_modules.iter().flat_map(|(_,files)|{owned_files}).collect()"
    if not re.search(r"letsources(?::[^;=]+)?=" + re.escape(owners), compact(graph)):
        failures.append("The declaration graph must collect every file with its source owner")
    if not re.search(r"letast_modules(?::[^;=]+)?=" + re.escape(owned_files + ".collect()"), compact(executable)):
        failures.append("The snapshot worker must collect every file with its source owner")
    require_calls(failures, graph, f"declarations.{INTERFACE_ENTRY}(&sources,true)")
    require_calls(
        failures, executable,
        "codegen.import_blanket_impls(&snapshot.blanket_impls)",
        f"codegen.{SHARED}(ast_modules.as_slice())",
        "codegen.compile_owned_unit_items(ast_modules.as_slice(),ItemFailurePolicy::Strict)",
    )

    # The retained catalog helper is not the bake entry. Validate its passes
    # independently while it exists, never as evidence for either worker arm.
    entries = Counter([("declarations", INTERFACE_ENTRY), ("codegen", SHARED)])
    if re.search(rf"\bfn\s+{CATALOG}\b", bootstrap):
        require_calls(failures, body(bootstrap, CATALOG), f"codegen.{SHARED}(ast_modules)")
        entries["codegen", SHARED] += 1
    check_collectors(failures, bootstrap, "the bake", {"codegen", "declarations"}, entries)

    # The normal interface wrapper excludes blankets. The stdlib invokes the
    # parameterized entry directly so its frozen snapshot can include them.
    require_calls(failures, body(interface, "collect_declaration_interface"),
                  "self.collect_owned_declaration_interface(&owned)")
    require_calls(failures, body(interface, "collect_owned_declaration_interface"),
                  f"self.{INTERFACE_ENTRY}(sources,false)")
    require_calls(failures, metadata, f"self.{SHARED}(sources)",
                  "self.register_pending_default_methods(include_blankets)")
    check_collectors(failures, interface, "the declaration interface", {"self"}, Counter([
        ("self", "collect_owned_declaration_interface"), ("self", INTERFACE_ENTRY), ("self", SHARED),
    ]))
    return failures


def main() -> int:
    try:
        failures = shared_failures(read_code(CODEGEN))
        entry = read_code(PRECOMPILER)
        if not re.search(r"\b(?:spawn\s*\(\s*run\s*,?\s*\)|run\s*\(\s*\))", body(entry, "main")):
            failures.append("The stdlib precompiler must run its worker")
        run = compact(body(entry, "run"))
        if run.count("verum_compiler::precompile::precompile_stdlib(&cfg)") != 1:
            failures.append("The stdlib precompiler must invoke precompile_stdlib once")
        require_calls(failures, body(read_code(PRECOMPILE), "precompile_stdlib"),
                      "pipeline.compile_core_with_origin(Some(&origin))")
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
