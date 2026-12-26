#!/usr/bin/env python3
"""Gate: every verdict-bearing phase must be reachable from every entry point.

`pipeline/dispatch.rs` states the invariant next to `phase_verify`:

    check ⊆ build must hold for verdicts

It was a comment, and it was violated three times in one day:

  T0105  phase_verify        never ran in check-only, so a false theorem
                             passed `verum check` and failed `verum build`
  T1095  phase_context_validation  ran under `build`, not under `check` —
                             twice over, since `check_project` and the
                             single-file `run_check_only` are separate
                             entry points and each needed its own fix
  T1101  phase_cbgr_analysis ran under `run`, not under `check`: a
                             reference outliving its referent passed
                             `verum check` clean and panicked at run time

The phase mapping gate records direct calls. This gate follows the
calls through pipeline adapters and checks that context diagnostics are
computed and delivered on the single-file and project routes.

VERDICT PHASES are listed by hand, because "does this phase decide
whether the user's program is accepted" is not derivable from the source.
The list is short and every entry cites what goes wrong when it is
skipped. A phase NOT on it is not thereby unimportant — it is merely not
one whose absence silently changes a verdict.
"""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

from pipeline_calls import PIPELINE, PIPELINE_RS, calls, load_methods

# phase -> what a user gets when an entry point skips it.
VERDICT_PHASES = {
    "phase_type_check": "a type error goes unreported",
    "phase_verify": "a false theorem is accepted (T0105)",
    "context_diagnostics": "`using [!Ctx]` forbids nothing (T1095)",
    "phase_cbgr_analysis": "a reference outliving its referent is accepted (T1101)",
    "phase_dependency_analysis": "a target constraint is not enforced",
}

ENTRY_POINTS = ("run_check_only", "run_interpreter", "run_for_test")


def reachable(methods: dict[str, str], entry: str) -> set[str]:
    """Follow method and associated-function calls once per definition."""
    pending = [entry]
    reached = set()
    while pending:
        name = pending.pop()
        if name in reached or name not in methods:
            continue
        reached.add(name)
        pending.extend(calls(methods[name]) - reached)
    return reached


def verdict_gaps(methods: dict[str, str]) -> list[str]:
    gaps = []
    for entry in ENTRY_POINTS:
        reached = reachable(methods, entry)
        for target, consequence in VERDICT_PHASES.items():
            if target not in reached:
                gaps.append(f"{entry} does not reach {target} — {consequence}")

    # A sibling module can reach context_diagnostics even if the entry module
    # was skipped. Check each call site as well as the common destination.
    # Project checking owns its own source walk outside the full phase matrix.
    for caller, adapter in (
        ("check_parsed_module", "check_context_for_owner"),
        ("phase_context_validation", "validate_context_for_owner"),
        ("check_project", "check_context_for_owner"),
        ("check_context_for_owner", "emit_context_diagnostics"),
        ("validate_context_for_owner", "emit_context_diagnostics"),
        ("emit_context_diagnostics", "context_diagnostics"),
        ("validate_context_local", "context_diagnostics"),
        ("phase_interpret", "validate_execution_inputs"),
        ("validate_execution_inputs", "phase_context_validation"),
        ("run_interpreter", "phase_interpret"),
        ("validate_module", "phase_context_validation"),
    ):
        if adapter not in calls(methods.get(caller, "")):
            gaps.append(f"{caller} does not call {adapter}")
        elif "context_diagnostics" not in reachable(methods, adapter):
            gaps.append(f"{adapter} does not reach context_diagnostics")

    # Context failures enter the session. The final gate must follow all
    # producers and precede code generation, cache capture and execution.
    # Include the propagation operators. Dropping a Result preserves the
    # call graph and still lets an invalid module through.
    def tokens(text):
        return " " + " ".join(re.findall(r"\w+|\S", text)) + " "

    def require_order(method, *steps):
        body = tokens(methods.get(method, ""))
        positions = [body.find(tokens(step)) for step in steps]
        if -1 in positions or positions != sorted(positions):
            gaps.append(f"{method} must execute in order: {', '.join(steps)}")

    require_order("validate_execution_inputs", "self.phase_context_validation(module);",
                  "self.phase_send_sync_validation(module);",
                  "let ffi = self.phase_ffi_validation(module);",
                  "let diagnostics = self.diagnostic_gate();", "ffi?;", "diagnostics?;")
    require_order("phase_interpret", "self.validate_execution_inputs(module)?;",
                  "self.compile_interpreted_vbc(")
    require_order("compile_string", "self.validate_execution_inputs(&module)?;",
                  "self.phase_interpret(&module, List::new(), siblings)?;")
    require_order("run_interpreter", "self.phase_interpret(&module, args, siblings)?;")
    require_order("run_full_compilation", "self.phase_interpret(&module, List::new(), siblings)?;")
    require_order("run_for_test", "self.validate_module(&module)?;",
                  "self.diagnostic_gate()?;", "self.phase_interpret_for_test(")
    require_order("compile_native_unit", "self.phase_context_validation(&module);",
                  "self.diagnostic_gate()?;", "self.phase_generate_native(")
    for owner, lower in (
        ("compile_string_to_vbc", "self.compile_ast_to_vbc("),
        ("run_vbc_jit", "self.compile_ast_to_vbc("),
        ("run_vbc_aot", "self.compile_ast_to_vbc("),
        ("run_mlir_jit", ".compile_module("),
    ):
        require_order(owner, "self.validate_execution_inputs(&module)?;", lower)

    # Both adapters must deliver the common validator's output. A stdlib-only
    # call or logging the result without emitting it is insufficient.
    for adapter, route in (("check_context_for_owner", "Session"),
                           ("validate_context_for_owner", "Trace")):
        if not re.search(rf"\bContextWarnings\s*::\s*{route}\b", methods.get(adapter, "")):
            gaps.append(f"{adapter} does not select the {route} context warning route")
    emitter = methods.get("emit_context_diagnostics", "")
    if not re.search(r"\bself\s*\.\s*session\s*\.\s*emit_diagnostic\s*\(\s*diagnostic\s*\)", emitter):
        gaps.append("context diagnostics do not reach the session")
    if not re.search(r"\bphase\s*\.\s*validate_module\s*\(\s*module\s*,\s*targets\s*,?\s*\)",
                     methods.get("context_diagnostics", "")):
        gaps.append("context_diagnostics does not invoke the context validator")
    return gaps


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--pipeline", type=Path, default=PIPELINE)
    ap.add_argument("--pipeline-rs", type=Path, default=PIPELINE_RS)
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()

    try:
        methods = load_methods([*sorted(args.pipeline.glob("*.rs")), args.pipeline_rs])
    except (OSError, ValueError) as error:
        print(f"check-verdict-phases: {error}", file=sys.stderr)
        return 1

    if args.self_test:
        import unittest
        tests = unittest.defaultTestLoader.discover(
            str(Path(__file__).parent / "tests"), pattern="test_pipeline_calls.py"
        )
        result = unittest.TextTestRunner().run(tests)
        if not result.testsRun or not result.wasSuccessful():
            return 1

    gaps = verdict_gaps(methods)
    print(f"check-verdict-phases: {len(VERDICT_PHASES)} verdict phases × "
          f"{len(ENTRY_POINTS)} entry points plus context routes, {len(gaps)} gaps")
    for gap in gaps:
        print(f"  {gap}", file=sys.stderr)
    return int(bool(gaps))


if __name__ == "__main__":
    sys.exit(main())
