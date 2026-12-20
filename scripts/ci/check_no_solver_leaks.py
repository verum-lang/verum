#!/usr/bin/env python3
"""Gate: third-party SMT solver names (Z3, CVC5) are internal compiler details
and must never leak into user-facing UI/UX, LSP, diagnostics, CLI, grammar, or
standard-library surfaces.

Verum selects verification behavior by semantic strategy (`runtime`, `static`,
`fast`, `formal`, `proof`, `thorough`, `reliable`, `certified`, `synthesize`),
never by external solver vendor. Once Verum self-hosts its own verification
engines, no user code, IDE protocol, manifest, CLI flag, or diagnostic text
needs to change.

    scripts/ci/check_no_solver_leaks.py [--self-test] [--check]
"""

from __future__ import annotations

import argparse
import re
import sys
import tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]

# Word-boundary match so bit-manipulation intrinsics (`clz32`, `ctz32`) do not
# trigger false positives.
SOLVER_VENDOR_RE = re.compile(r"\b(z3|cvc5)\b", re.IGNORECASE)

# Explicit, auditable non-solver mathematical/variable allowlist in `core/`.
CORE_ALLOWLIST: set[str] = {
    # Mathematical cyclic group Z/3Z (`public type Z3`, `z3_add`, theorems).
    "core/math/examples.vr",
    # Local SplitMix64 hash state variable `let z3 = splitmix64(...)`.
    "core/random/deterministic.vr",
}

# Internal Rust files in `verum_lsp` that isolate the non-Send internal solver
# context behind a dedicated OS thread; their internal comments explain Rust
# thread-safety (`!Send`), while string literals and public symbols are still
# checked strictly.
INTERNAL_COMMENT_ONLY_FILES: set[str] = {
    "crates/verum_lsp/src/smt_worker.rs",
    "crates/verum_lsp/src/service.rs",
    "crates/verum_lsp/src/refinement_validation.rs",
    "crates/verum_cli/src/main.rs",
}

# String-literal scanner (double-quoted Rust/TS strings, ignoring escaped quotes).
STRING_LITERAL_RE = re.compile(r'"(?:\\.|[^"\\])*"')
# Public Rust symbol declarations (pub enum/struct/fn/type/const + variant/field names).
PUB_ITEM_RE = re.compile(r"\bpub(?:\([^)]*\))?\s+(?:enum|struct|fn|type|const)\s+([A-Za-z_][A-Za-z0-9_]*)")
# Clap doc comments (`/// ...`) that appear in `verum --help`.
CLAP_DOC_RE = re.compile(r"^\s*///(.*)$")


def strip_cfg_test_tail(lines: list[str]) -> list[str]:
    """Stop scanning a Rust file at `#[cfg(test)] mod tests` for CLI adapter
    unit tests that exercise legacy parser aliases without exposing them."""
    out: list[str] = []
    for idx, line in enumerate(lines):
        if line.strip() == "#[cfg(test)]":
            next_line = lines[idx + 1].strip() if idx + 1 < len(lines) else ""
            if next_line.startswith("mod "):
                break
        out.append(line)
    return out


def scan_text(rel_path: str, text: str) -> list[tuple[str, int, str]]:
    """Return list of `(rel_path, line_no, excerpt)` findings for one file."""
    findings: list[tuple[str, int, str]] = []
    if rel_path in CORE_ALLOWLIST:
        return findings

    lines = text.splitlines()
    if rel_path == "crates/verum_cli/src/commands/cert_replay.rs":
        lines = strip_cfg_test_tail(lines)

    # Full-line strict scan for Studio UI, diagnostics, grammar, and stdlib `.vr`.
    strict_full_line = (
        rel_path.startswith("crates/verum_workbench/")
        or rel_path.startswith("crates/verum_diagnostics/src/")
        or rel_path == "grammar/verum.ebnf"
        or rel_path.startswith("core/")
    )

    if strict_full_line:
        for idx, line in enumerate(lines, start=1):
            if SOLVER_VENDOR_RE.search(line):
                findings.append((rel_path, idx, line.strip()))
        return findings

    # For LSP and CLI Rust files: scan all string literals, public items, and
    # clap `///` doc comments (which render in `--help`). For non-allowlisted
    # files, also scan plain comments so user-facing docstrings stay clean.
    comment_only_internal = rel_path in INTERNAL_COMMENT_ONLY_FILES
    for idx, line in enumerate(lines, start=1):
        if not SOLVER_VENDOR_RE.search(line):
            continue
        stripped = line.strip()
        is_line_comment = stripped.startswith("//") and not stripped.startswith("///")
        if comment_only_internal and is_line_comment:
            continue
        if rel_path == "crates/verum_lsp/src/smt_worker.rs" and stripped.startswith("//!"):
            continue
        if rel_path == "crates/verum_lsp/src/service.rs" and stripped.startswith("///"):
            continue
        if rel_path == "crates/verum_lsp/src/refinement_validation.rs" and stripped.startswith("///"):
            continue
        # Catch string literals, clap docs, pub items, or any user-facing code/docs.
        if (
            any(SOLVER_VENDOR_RE.search(m.group(0)) for m in STRING_LITERAL_RE.finditer(line))
            or any(SOLVER_VENDOR_RE.search(m.group(1)) for m in PUB_ITEM_RE.finditer(line))
            or (CLAP_DOC_RE.match(line) and SOLVER_VENDOR_RE.search(line))
            or not is_line_comment
        ):
            findings.append((rel_path, idx, stripped))
    return findings


def collect_target_files(repo: Path) -> list[Path]:
    targets: list[Path] = []
    # 1. Verum Studio (Rust backend + TypeScript/HTML frontend)
    wb_src = repo / "crates" / "verum_workbench" / "src"
    if wb_src.is_dir():
        targets.extend(sorted(wb_src.rglob("*.rs")))
    wb_ui_src = repo / "crates" / "verum_workbench" / "ui" / "src"
    if wb_ui_src.is_dir():
        targets.extend(sorted(wb_ui_src.rglob("*.ts")))
    wb_html = repo / "crates" / "verum_workbench" / "ui" / "index.html"
    if wb_html.is_file():
        targets.append(wb_html)
    # 2. Diagnostics
    diag_src = repo / "crates" / "verum_diagnostics" / "src"
    if diag_src.is_dir():
        targets.extend(sorted(diag_src.rglob("*.rs")))
    # 3. LSP
    lsp_src = repo / "crates" / "verum_lsp" / "src"
    if lsp_src.is_dir():
        targets.extend(sorted(lsp_src.rglob("*.rs")))
    # 4. CLI
    cli_src = repo / "crates" / "verum_cli" / "src"
    if cli_src.is_dir():
        targets.extend(sorted(cli_src.rglob("*.rs")))
    # 5. Grammar
    ebnf = repo / "grammar" / "verum.ebnf"
    if ebnf.is_file():
        targets.append(ebnf)
    # 6. Standard library
    core_dir = repo / "core"
    if core_dir.is_dir():
        targets.extend(sorted(core_dir.rglob("*.vr")))
    return targets


def scan_repo(repo: Path) -> tuple[int, list[tuple[str, int, str]]]:
    """Scan all user-facing target files under `repo`, returning `(scanned_count, findings)`."""
    targets = collect_target_files(repo)
    all_findings: list[tuple[str, int, str]] = []
    for path in targets:
        rel = path.relative_to(repo).as_posix()
        text = path.read_text(encoding="utf-8", errors="replace")
        all_findings.extend(scan_text(rel, text))
    return len(targets), all_findings


def run_check(repo: Path, *, quiet: bool = False) -> int:
    scanned, all_findings = scan_repo(repo)
    if scanned == 0:
        if not quiet:
            print(
                f"FAIL: check_no_solver_leaks scanned {scanned} source(s) under {repo}; refusing empty scan",
                file=sys.stderr,
            )
        return 1
    if all_findings:
        if not quiet:
            print(
                f"FAIL: {len(all_findings)} solver-vendor leak(s) across {scanned} inspected source(s):",
                file=sys.stderr,
            )
            for rel, line_no, excerpt in all_findings:
                print(f"  {rel}:{line_no}: {excerpt}", file=sys.stderr)
        return 1
    if not quiet:
        print(
            f"check_no_solver_leaks: OK ({len(all_findings)} leaks across {scanned} inspected source(s))"
        )
    return 0


def self_test() -> int:
    checks = 0
    # Positive controls: solver leaks MUST be caught.
    assert scan_text("crates/verum_diagnostics/src/explanations.rs", 'let s = "verified by Z3";'), \
        "must catch Z3 in diagnostic explanations"
    checks += 1
    assert scan_text("crates/verum_workbench/ui/src/main.ts", 'const label = "CVC5 timeout";'), \
        "must catch CVC5 in Studio UI"
    checks += 1
    assert scan_text("crates/verum_lsp/src/hover.rs", 'let h = "dispatches to Z3 or CVC5";'), \
        "must catch Z3/CVC5 in LSP hover"
    checks += 1
    assert scan_text("crates/verum_cli/src/main.rs", '/// Run Z3 on this goal\n#[clap(long)]'), \
        "must catch Z3 in CLI clap docs"
    checks += 1
    assert scan_text("grammar/verum.ebnf", "(* formal — portfolio (Z3 + CVC5) *)"), \
        "must catch Z3/CVC5 in grammar"
    checks += 1
    assert scan_text("core/math/tactics.vr", "// Sent to Z3 for discharge"), \
        "must catch Z3 in core/ docs"
    checks += 1

    # Negative controls: clean text, bit ops, and explicit math allowlist MUST pass.
    assert not scan_text("core/base/primitives.vr", "fn clz32(x: UInt32) -> UInt32 { ctz32(x) }"), \
        "clz32/ctz32 must not false-positive"
    checks += 1
    assert not scan_text("core/math/examples.vr", "public type Z3 is { value: Int };"), \
        "cyclic group Z3 in core/math/examples.vr must be allowlisted"
    checks += 1
    assert not scan_text("core/random/deterministic.vr", "let z3 = splitmix64(z1 ^ z2);"), \
        "local hash state z3 in core/random/deterministic.vr must be allowlisted"
    checks += 1
    assert not scan_text("crates/verum_workbench/ui/src/main.ts", 'const label = "Automated Verification Engine";'), \
        "solver-agnostic label must pass"
    checks += 1

    # End-to-end directory scan controls: empty root, leaking root, and clean root.
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        empty_root = root / "empty"
        empty_root.mkdir()
        assert run_check(empty_root, quiet=True) == 1, "empty scan must fail closed"
        checks += 1

        leak_root = root / "leak"
        ui_dir = leak_root / "crates" / "verum_workbench" / "ui" / "src"
        ui_dir.mkdir(parents=True)
        (ui_dir / "panel.ts").write_text('export const msg = "Z3 backend failed";\n', encoding="utf-8")
        scanned, findings = scan_repo(leak_root)
        assert scanned == 1 and len(findings) == 1, f"expected 1 finding in 1 file, got {scanned}/{findings}"
        assert run_check(leak_root, quiet=True) == 1, "leaking repo must fail"
        checks += 1

        clean_root = root / "clean"
        clean_ui = clean_root / "crates" / "verum_workbench" / "ui" / "src"
        clean_ui.mkdir(parents=True)
        (clean_ui / "panel.ts").write_text('export const msg = "Formal verifier ready";\n', encoding="utf-8")
        scanned, findings = scan_repo(clean_root)
        assert scanned == 1 and len(findings) == 0, f"expected 0 findings in 1 file, got {scanned}/{findings}"
        assert run_check(clean_root, quiet=True) == 0, "clean repo must pass"
        checks += 1

    print(f"check_no_solver_leaks: self-test OK ({checks} checks passed)")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true", help="Run internal self-tests and exit")
    parser.add_argument("--check", action="store_true", help="Check repository (default)")
    args = parser.parse_args()

    if args.self_test:
        return self_test()

    return run_check(REPO)


if __name__ == "__main__":
    raise SystemExit(main())
