# Contributing to Verum

Thanks for your interest in Verum. This guide covers the practical
machinery — how to build, run tests, validate changes locally, and
what the project expects from a PR.

## Prerequisites

- Rust toolchain: **nightly**, pinned by `rust-toolchain.toml`. Running
  `cargo` in the repo auto-installs the correct channel.
- LLVM, LLD, MLIR and TableGen from [LLVM 23.1.8](https://github.com/llvm/llvm-project/releases/tag/llvmorg-23.1.8).
  The [SDK pin](llvm/llvm.toml) selects the source commit and targets.
  The [bindings inventory](crates/llvm/UPSTREAM.md) records the upstream
  sources. Building LLVM and the solver needs CMake, Ninja and a C++20 compiler.
- Initialize the pinned Z3 5.5.0 source with
  `git submodule update --init --depth 1 -- vendor/z3`. The repository's
  `z3-src` build driver checks the source version and links Z3 statically.
  Check the library actually linked with
  `cargo test --locked -p verum_smt --test native_z3`.
  Optional cvc5 builds have [separate instructions](crates/cvc5-sys/README.md).
- Windows builds use the MSVC toolchain and Git Bash. Run `build-windows.ps1`
  from a developer shell so that `lld-link` is available to Cargo.

## Build the native SDK

Use `bash llvm/build.sh` for a fresh workspace. The build checks the exact
tag and commit before compiling. An existing installation is checked before
reuse. To keep build artifacts on a separate volume or replace an older
toolchain without modifying its sources, select a new absolute directory.

```bash
export VERUM_LLVM_BUILD_ROOT="/absolute/path/to/verum-llvm-23.1.8"
export VERUM_LLVM_DIR="$VERUM_LLVM_BUILD_ROOT/install"
export VERUM_LLVM_BIN_DIR="$VERUM_LLVM_DIR/bin"
bash llvm/build.sh
bash llvm/build.sh --check
python3 -B scripts/ci/check_llvm_sdk.py "$VERUM_LLVM_DIR"
```

`VERUM_LLVM_DIR` selects the installation that supplies the host headers
and libraries. External bitcode tools use `VERUM_LLVM_BIN_DIR`, then the
selected SDK's `bin` directory if no bin directory was specified. With
neither variable set they search `PATH` for the pinned release. An
incomplete explicit selection is an error. The SDK smoke test runs
`llvm-link`, `opt` and `llc` and checks the object format and target
architecture. Running the resulting code requires separate platform tests.

## Quick Build

```bash
# Workspace build. Must produce zero non-vendored Rust warnings —
# the CI `unit` job blocks on RUSTFLAGS=-D warnings.
cargo build --locked --workspace

# Fast-path: rebuild only the CLI.
cargo build --locked -p verum_cli --release
```

## Running the Test Suites

Verum has **two** regression-prevention layers. Both should pass
before submitting a PR.

### Rust unit tests

```bash
cargo test --workspace --lib --bins
```

Covers parser, type inference, SMT translation, VBC bytecode,
CBGR, codegen. ~850 tests in `verum_vbc` alone.

### VCS — Verum Conformance Suite

The language-level acceptance suite. Specs live in `vcs/specs/*` and
are classified by level (L0 critical, L1 core, L2 standard, L3
extended, L4 performance).

```bash
cd vcs

# Full gate (CI-equivalent — L0 100% + L1 100% + L2 >=95% + differential)
make ci-gate

# Individual levels
make test-l0            # ~2918 specs, strict pass
make test-l1            # ~499 specs, strict pass
make test-differential  # Tier 0 interpreter vs Tier 3 AOT

# Quick smoke (lexer + parser only, few seconds)
make test-quick
```

Baseline pass rates: see `vcs/baselines/l0-baseline-final.md` — the
later of the two L0 snapshots, and the one `ci-status.md` cites
(587/595 = 98.7%). `l0-baseline.md` is the earlier capture and reports
a different figure.

### Fuzzing

```bash
cd vcs && make fuzz           # 10 min, lexer + parser
cd vcs && make fuzz-cbgr      # CBGR memory-safety fuzzer
cd vcs && make fuzz-overnight # 8h run, all targets
```

## Writing a `.vr` Spec

All `.vr` files MUST follow `grammar/verum.ebnf`. Frontmatter drives
the test runner:

```verum
// @test: typecheck-pass|run|differential|...
// @tier: 0|1|2|3|all
// @level: L0|L1|L2|L3|L4
// @tags: memory-safety, async, ...
// @timeout: 5000
// @expected-stdout: hello\n
// @expected-exit: 0

fn main() {
    // ...
}
```

Details: `vcs/AGENTS.md` has the full reference.

## Architectural Boundaries

These rules are enforced by code review, not the compiler — violating
them creates brittle implementation dependencies that surface as
runtime bugs later.

- **Do not hardcode stdlib type knowledge in the compiler.** Affine
  types, variant constructors, protocol implementations, and method
  availability are discovered from `.vr` source, not listed in
  `verum_types` / `verum_vbc`. History: hardcoded `Heap`/`File`/etc.
  affine lists and `None`/`Some`/`Ok`/`Err` variant protection have
  been repeatedly deleted. See `crates/verum_types/src/AGENTS.md`.
- **Do not use Rust `std::vec::Vec` / `String` / `HashMap`** in new
  Verum-facing code. Use `verum_common::{List, Text, Map, Maybe}`
  (semantic types from the stdlib mirror). Compiler-internal types
  can use `Vec`/`HashMap` if they are never exposed across the
  language boundary.
- **Verum syntax is NOT Rust.** `type Name is { ... };`, not `struct
  Name { ... }`. `type Name is A | B;`, not `enum Name { A, B }`.
  `implement Name { ... }`, not `impl`. No `!` macro syntax
  anywhere — use `@macro(...)` and `f"..."` format literals. See
  `AGENTS.md` and `grammar/verum.ebnf`.

## Commit Style

```
feat(crate): describe the new feature
fix(crate): describe the bug + the user-visible symptom
perf(crate): describe the measured win (include numbers)
docs(topic): describe the doc change
chore(scope): tooling / build hygiene only
ci(scope): CI pipeline changes
```

Commits are merged directly on `main`; no PR-squash convention, so
write commit messages that would make sense in the long term.

## Before Sending a PR

```bash
# 1. Zero warnings on the unit build (matches CI gate)
RUSTFLAGS="-D warnings" cargo build --workspace --locked

# 2. Unit tests pass
cargo test --workspace --lib --bins

# 3. VCS L0 + L1 (strict)
cd vcs && make test-l0 test-l1

# 4. Clippy + fmt (advisory, but run before landing)
cargo clippy --workspace --all-targets
cargo fmt --all
```

## Where to Ask

- `grammar/verum.ebnf` — authoritative language syntax.
- `AGENTS.md` — project-wide design notes + architectural invariants.
- `docs/detailed/` — type system, context system, CBGR, cog
  distribution.
- `vcs/AGENTS.md` — test runner reference.
- Interpreter feature compatibility (GPU / dynamic FFI / `vmap`/`pmap`
  fall back to AOT) is documented in
  [Runtime tiers](https://verum-lang.dev/docs/architecture/runtime-tiers).
