# Verum implementation rules

Do not use `stacker` or any stack-growing library, dynamic stack switching,
or increased thread stacks to repair compiler/interpreter recursion. Use
explicit bounded work queues or small, structurally bounded operations.
Validate nested inputs and rejection paths on ordinary thread stacks.

Verum uses deterministic ownership and explicit release. Keep tracing garbage
collection out of the interpreter, JIT, AOT and standard library, including
opt-in runtime paths. Reachability audits are read-only. Never treat absence
from the guest roots as authority to release storage. Test lifetime changes
across repeated calls without resetting the VM, including escaped aliases,
CBGR generation checks and interrupted execution.

Implement language and standard-library primitives as VBC intrinsics. The
registry owns their identity; the interpreter executes their VBC operation and
the native backend lowers that operation to target instructions or LLVM IR.
Do not implement either tier by calling project-authored C/C++, compiling a
shim to an object or bitcode, or embedding it in Rust. A static executable
without libc is not evidence that this source boundary was respected.

Use the documented OS ABI at the platform boundary. Compiler-host bindings to
LLVM, LLD and TableGen, and independent benchmark baselines, do not implement
Verum operations. See [the intrinsic contract](docs/architecture/intrinsic-dispatch-contract.md)
and the [project instructions](AGENTS.md).

# Verum Language Platform

**No stack-growing workarounds.** `stacker`, equivalent stack switching and
raising thread stack sizes are forbidden as implementation fixes. Replace
recursive stack amplification with bounded explicit traversal and small
operations; test both valid nesting and resource-limit rejection. See [AGENTS.md](AGENTS.md).

**No authored C/C++ interlayers for Verum operations, in any tier.** Implement
primitives in VBC and lower them directly in the interpreter and native backend.
Compiling an interlayer to bitcode or linking it statically is also forbidden.
This source rule applies independently of the host/AOT dependency rules below.
See [AGENTS.md](AGENTS.md).

## CRITICAL: No libc in generated AOT programs

**AOT invariant**: Programs, libraries and objects compiled by Verum (Tier 1),
including their standard-library/runtime code, MUST NOT depend on libc,
including statically linked copies, outside the documented macOS system ABI.
AOT runtime functionality goes through:

* **Linux**: direct syscalls via `syscall` / `svc #0` instructions.
* **macOS**: libSystem.B.dylib (documented supported system-ABI exception).
* **Windows**: kernel32.dll + ntdll.dll only (no MSVC CRT, no UCRT).
* **FreeBSD**: direct syscalls.
* **Embedded**: bare-metal, no OS dependencies.

**Host CLI/interpreter requirement**: the distributed Verum executable must
run on a clean supported OS without extra runtime-library installations.
System libc and other baseline OS libraries are allowed in the host tool;
they do not become allowed dependencies of generated AOT programs. Verify
library versions and clean-OS execution separately from AOT no-libc checks.

See `docs/architecture/no-libc-architecture.md` for the full
ruleset, dated source/release-artifact audit and verification procedure.
The current implementation has recorded violations; do not claim full
conformance from one AOT smoke, a static binary or a dependency name alone.

When emitting LLVM IR, every per-platform decision (syscall
numbers, sockaddr layout, errno-fn name, socket-option constants,
…) reads `module.get_triple()` — the **target** triple — never
host `#[cfg(target_os = "...")]` directives.  HOST gates miscompile
cross builds.  Helpers in
`crates/verum_codegen/src/llvm/target_triple.rs`
(`target_is_linux` / `target_is_darwin` / `target_is_windows` /
`target_is_aarch64` / `target_is_x86_64`) are the canonical
inspection API.

## CRITICAL: Multi-session coordination (task pool)

Several sessions (Claude agents and humans) work on this repo in
parallel. All cross-session work items live in ONE shared task pool;
per-session task numbering is FORBIDDEN (the duplicate `#N` labels in
old commit history came from it).

* Pool: `<main-checkout>/.taskpool/` — reachable from any worktree as
  `$(git rev-parse --git-common-dir)/../.taskpool` (machine-local,
  gitignored). CLI: `scripts/taskpool/tp`. Full protocol:
  `docs/architecture/multi-session-taskpool.md`.
* IDs are global and monotone (`T0123`), allocated by `tp new` — never
  invented by hand. Every commit that works a task references it in
  the subject: `fix(vbc): ... (T0123)`; finish with
  `tp done T0123 -c <sha>`.
* Claim before you work (`tp claim T0123` or `tp claim --next`) —
  claims are atomic, exactly one winner. Blocked → `tp release` with a
  note. Found an unrelated defect → file it with `tp new` instead of
  stretching your claim.
* Session bootstrap: `scripts/taskpool/tp status && scripts/taskpool/tp list open`.
* Working-tree hygiene (each rule exists because its violation burned
  a real session):
  - Stage only your own paths; NEVER `git add -A`; never commit,
    stash, or revert changes you did not make.
  - Build/test with a session-private `CARGO_TARGET_DIR` (e.g. under
    your scratchpad); never trust binaries in the shared `target/`.
  - Never run two AOT test suites concurrently on this machine.

## Editor analysis

Set `VERUM_NO_AUTO_PRECOMPILE=1` in Rust Analyzer's
`rust-analyzer.cargo.extraEnv` workspace setting. Local `.vscode/settings.json`
files are ignored by Git; preserve their other settings when adding this.
Editor checks should not start a release precompiler against the mutable
integration checkout. Ordinary terminal CLI builds still use automatic
baking. An editor check does not validate a fresh standard-library artifact.

## CRITICAL: Verum Grammar Specification

**AUTHORITATIVE SOURCE**: `grammar/verum.ebnf` - The ONLY source of truth for Verum syntax.

Before writing or modifying ANY `.vr` file, you MUST verify syntax against `grammar/verum.ebnf`.

### Verum is NOT Rust! Key Differences:

| Rust Syntax (WRONG) | Verum Syntax (CORRECT) | EBNF Reference |
|---------------------|------------------------|----------------|
| `struct Name { ... }` | `type Name is { ... };` | `type_def` |
| `enum Name { A, B }` | `type Name is A \| B;` | `variant_list` |
| `trait Name { ... }` | `type Name is protocol { ... };` | `protocol_def` |
| `impl Name { ... }` | `implement Name { ... }` | `impl_block` |
| `impl Trait for T` | `implement Trait for T` | `impl_type` |
| `Box::new(x)` | `Heap.new(x)` | semantic types |
| `Vec<T>` | `List<T>` | semantic types |
| `String` | `Text` | semantic types |
| `#[derive(...)]` | `@derive(...)` | `attribute` |
| `#[repr(C)]` | `@repr(C)` | `attribute` |
| `use foo::bar` | `mount foo.bar` | `mount_stmt` |
| `crate` | `cog` | (module system) |

### Built-in Functions and Macros (NO `!` Syntax Anywhere)

Verum does NOT use Rust-style `!` suffix anywhere:

| Rust Syntax (WRONG) | Verum Syntax (CORRECT) | Category |
|---------------------|------------------------|----------|
| `println!("...")` | `print("...")` | I/O (built-in) |
| `format!("x={}", x)` | `f"x={x}"` | Format literal |
| `panic!("error")` | `panic("error")` | Control flow (built-in) |
| `assert!(cond)` | `assert(cond)` | Testing (built-in) |
| `assert_eq!(a, b)` | `assert_eq(a, b)` | Testing (built-in) |
| `unreachable!()` | `unreachable()` | Control flow (built-in) |
| `select!{...}` | `select { ... }` | Async expression |
| `join!(a, b)` | `join(a, b)` | Async function (built-in) |
| `matches!(x, P)` | `x is P` | Pattern test (is operator) |
| `my_macro!(...)` | `@my_macro(...)` | User-defined macro |

**Rule**: All compile-time constructs use `@` prefix: `@derive(...)`, `@const`, `@cfg`, `@sql_query(...)`.

### Reserved Keywords (v5.1)
Three are reserved as CORE vocabulary: `let`, `fn`, `is`.

That is NOT the list of names the lexer refuses as an identifier.
Measured (A69): at least fourteen are refused with
`error<E071>: '<name>' is a reserved keyword` — the three above, the
control-flow words (`match`, `for`, `while`, `if`, `else`, `return`,
`break`, `loop`), and `view`, `checked` and others from
`lexer_only_reserved` in `grammar/verum.ebnf`. Before naming a binding
after a short English word, check that list; `let view = …` and
`for match in …` both fail, and both reached the documentation.

### Type Definition Syntax
```verum
// Record type (like struct)
type Point is { x: Float, y: Float };

// Sum type (like enum)
type Option<T> is None | Some(T);
type Tree<T> is Leaf(T) | Node { left: Heap<Tree<T>>, right: Heap<Tree<T>> };

// Protocol (like trait)
type Iterator is protocol {
    type Item;
    fn next(&mut self) -> Maybe<Self.Item>;
};

// Newtype
type UserId is (Int);

// Unit type
type Marker is ();
```

### Rank-2 Polymorphic Function Types
```verum
// Regular function type (rank-1): caller chooses T
type Processor<T> is fn(T) -> T;

// Rank-2 function type: fn<R>(...) - function works for ALL R
// The quantified type parameters scope only within the function type
type Transducer<A, B> is {
    transform: fn<R>(Reducer<B, R>) -> Reducer<A, R>,
};

// Reducer used by transducers
type Reducer<A, R> is fn(R, A) -> R;

// Example: Stateful rank-2 transducer
type StatefulTransducer<A, B, S> is {
    initial_state: S,
    transform: fn<R>(Reducer<B, R>, &mut S) -> Reducer<A, R>,
};
```
Key difference: In `fn<R>(...)`, `R` is universally quantified inside the function type - the caller cannot choose `R`, the function must work for any `R`.

## Philosophy

**Core Principles:**
- **Semantic Honesty**: Types describe meaning (`List`, `Text`, `Map`), not implementation (`Vec`, `String`, `HashMap`)
- **No Magic**: All dependencies explicit via `using [...]`, no hidden state
- **Gradual Safety**: Three-tier references allow performance/safety tradeoff
- **Zero-Cost Abstractions**: CBGR enables memory safety at ~15ns overhead

## Critical Distinctions

### Context System vs Computational Properties

| Aspect | Context System (DI) | Computational Properties |
|--------|---------------------|-------------------------|
| **Purpose** | Runtime dependency injection | Compile-time side effect tracking |
| **Keywords** | `context`, `provide`, `using` | (inferred from code) |
| **Values** | Database, Logger, FS, etc. | Pure, IO, Async, Fallible, Mutates |
| **Phase** | Runtime (~5-30ns) | Compile-time (0ns) |
| **Crate** | (context runtime lives in verum_compiler/verum_vbc) | `verum_types/computational_properties.rs` |

```rust
// Function type combines BOTH:
Function {
    contexts: List<Text>,            // DI: using [Database, Logger]
    properties: Option<PropertySet>, // Properties: {Async, IO, Fallible}
}
```

**NEVER** call Properties "Effects" - Verum has no algebraic effects.

### Three-Tier Reference Model (CBGR)

| Tier | Syntax | Overhead | Use Case |
|------|--------|----------|----------|
| 0 | `&T` | ~15ns | Default, full CBGR protection |
| 1 | `&checked T` | 0ns | Compiler-proven safe (escape analysis) |
| 2 | `&unsafe T` | 0ns | Manual safety proof required |

**Memory Layout:**
- `ThinRef<T>`: 16 bytes (ptr + generation + epoch_caps)
- `FatRef<T>`: 32 bytes (ThinRef + metadata:8 + offset:4 + reserved:4)

## Semantic Types (MANDATORY)

```rust
// CORRECT
use verum_common::{List, Text, Map, Set, Maybe, Shared};

// FORBIDDEN - Never use Rust std types
use std::vec::Vec;        // Use List
use std::string::String;  // Use Text
use std::collections::*;  // Use Map/Set
```

## Crate Responsibilities (VBC-First Architecture)

| Crate | Purpose | Key Files |
|-------|---------|-----------|
| **verum_common** | Semantic types, no deps | `semantic_types.rs` (List, Text, Map), `types.rs`, `shared.rs`; `Maybe<T>` is a type alias in `lib.rs` |
| **verum_cbgr** | Memory safety system | `escape_analysis.rs`, `ownership_analysis.rs`, `tier_analysis.rs` |
| **verum_ast** | AST definitions | `expr.rs`, `ty.rs`, `pattern.rs`, `decl.rs` |
| **verum_lexer** | Native pure-Rust scanner | `scanner.rs`, `token.rs`, `lexer.rs`, `lossless.rs` |
| **verum_fast_parser** | Fast recursive-descent parser | `lib.rs`, main parser used |
| **verum_parser** | IDE parser: lossless + incremental | `syntax_bridge` (LosslessParser), `IncrementalDocument`; used by verum_lsp, NOT the compile path |
| **verum_types** | Type checking | `infer/` (dir), `unify.rs`, `refinement.rs` |
| **verum_smt** | SMT verification (z3) | `z3_backend.rs`, `verify.rs`, `tactics.rs` |
| **verum_vbc** | **VBC bytecode** (core execution) | `codegen/`, `interpreter/`, `intrinsics/` |
| **verum_codegen** | VBC→LLVM (AOT path) | `llvm/`, VBC lowering to LLVM IR |
| **verum_verification** | Gradual verification | `level.rs`, `vcgen.rs`, `passes/` |
| **verum_modules** | Module resolution | `loader.rs`, `resolver.rs` |
| **verum_compiler** | Compilation pipeline & interactive REPL | `pipeline.rs`, `session.rs`, `phases/`, `repl.rs` |
| **verum_lsp** | IDE support, script frontmatter & source parsing | `backend.rs`, `completion.rs`, `source_parsing.rs`, `project_context.rs` |
| **verum_workbench** | Studio workspace, agent tools and browser UI | `src/`, `ui/` |
| **verum_cli** | CLI toolchain | `commands/` (build, run, test, studio, watch) |
| **verum_kernel** | Proof kernel (trusted core) | `proof_tree.rs` (KernelRule) |
| **verum_syntax** | Lossless red-green tree parser infra | grammar-facing surface |
| **verum_dap** | Debug Adapter Protocol | debugger integration |
| **verum_protocol_types** | Shared protocol type defs | LSP/DAP wire types |
| **verum_stdlib_precompiler** | Bakes core/ into the embedded .vbca archive | build-time tool |
| **verum_core** | Core support crate | shared runtime pieces |
| **verum_integration_tests** | Cross-crate integration tests | test-only crate |

The `core/` directory is the Verum standard library written in `.vr` files
(one subdirectory per module; see `core/`). External dependency versions:
the workspace `Cargo.toml` is authoritative.

## Performance Targets

```
CBGR check:        < 15ns       (measured 1.2–1.7ns, 2026-09-05)
Type inference:    < 100ms / 10K LOC
Compilation:       > 50K LOC/sec (measured 370–490K LOC/sec parse, 2026-09-05)
Runtime:           1x native C — parity is the bar, not the ceiling (>1x sought via whole-program opt)
Memory overhead:   < 5%
```

Every figure above is a TARGET; the measured numbers are dated because a
number in a comment is the memory of a measurement, not a measurement. Both
were re-run on 2026-09-05 and both had drifted from what the tree claimed:

* parse — `cargo bench -p verum_fast_parser --bench production_targets`:
  820 LOC 448K/s, 4100 LOC 489K/s, 8200 LOC 370K/s. The tree had carried
  **~1.4M LOC/sec** since 2026-04, roughly 3x high at every size. The lex
  figure IS ~2.5M/s, which is the shape of a lex/parse conflation.
* CBGR — `cargo bench -p verum_cbgr --bench production_targets` (a DIFFERENT
  bench of the same name): 1.61ns valid, 1.69ns generation+epoch, 1.20ns
  invalid, 1.25ns per check in a 100-check batch. The tree had carried
  **~0.93ns**.

The machine was loaded (average 20–80) during both runs, so these are floors
rather than clean numbers — stated rather than hidden. Re-measure before
quoting either anywhere a reader will act on it. The gate
(`crates/verum_compiler/tests/compilation_speed_contract.rs`) checks the
50K floor, not the measured figure, and passes with room. See A83.

## Code Standards

### File Organization
- Tests in `tests/`, not inline `#[cfg(test)]`
  - **`tests/` DOES gate — the note that said otherwise was stale.**
    `.github/workflows/ci.yml` runs `--tests` for the pure tier plus
    `verum_types`, `verum_verification`, `verum_smt`, `verum_vbc`,
    `verum_lsp` and `verum_codegen` (jobs `integration` and
    `integration-vbc`), on top of the `--lib --bins` unit job. That
    campaign is T0709; check the job list before assuming a suite is
    inert, and say in the commit which job runs your gate.
  - Selected public compiler/CLI regressions also block PRs in
    `strict-gates`: archive declaration authority and project run tier
    selection. Consult the workflow for the exact targets; this does not
    cover their complete test suites. Broad AOT-heavy suites remain in
    `nightly-aot.yml` as a non-blocking measurement lane.
- Benchmarks in `benches/` (criterion)
- One implementation per feature
- Before prerelease, remove superseded Verum platform APIs and migrate their callers; do not retain compatibility wrappers solely for an unreleased API. Preserve the `@deprecated` language facility and its conformance tests for user libraries.

### Documentation

Changes to public syntax, standard-library APIs, CLI behavior or registry
workflows include reviewing and updating the affected pages in the sibling
`website` repository as part of the same work item. Follow that repository's
`CLAUDE.md` and run its required freshness, internal-artefact, link and strict
production-build gates before committing documentation.

Check examples against the grammar and actual APIs. Execute changed examples
when claiming runnable behavior; retain the tested source and tool identity in
engineering evidence. Public pages describe current behavior and limitations,
without dated status labels or an implementation history. Commit validated
language, registry and website changes in small increments in their respective
repositories.

```rust
// SAFETY: [reason] - required for unsafe blocks
// Spec: <spec-name> §section - for spec-tied code (logical name, never a path)
```

**Public-file hygiene (STANDING)**: tracked files must NEVER reference the
`internal/` directory — state the requirement in place, or cite a public doc
(`docs/architecture/*.md`, `grammar/verum.ebnf`, `website:docs/...`).
Gate: `make check-internal-refs`.

### Commits
```
feat(crate): Add feature
fix(crate): Fix issue
perf(crate): Optimize by X%
```

## Reference Documentation

| Topic | Location |
|-------|----------|
| **Verum Grammar** | `grammar/verum.ebnf` |
| **Live status / debt** | `docs/architecture/tech-debt-register.md` (LIVING) + `core-tests/INVENTORY.md` (per-module conformance truth) |
| **Multi-session task pool** | `docs/architecture/multi-session-taskpool.md` + `scripts/taskpool/tp` |
| Type System | `docs/architecture/unified-type-theory.md`; the implementation is `crates/verum_types/src/infer/` |
| Syntax | `grammar/verum.ebnf` (the ONLY source of truth) + `docs/by-example/` |
| Context System | specified in place in this file (§ Context System vs Computational Properties) + `docs/by-example/16-context-system/` |
| CBGR | specified in place in this file (§ Three-Tier Reference Model) + `docs/by-example/14-cbgr-references/` |
| **Intrinsic Dispatch Contract** | `docs/architecture/intrinsic-dispatch-contract.md` — body `@intrinsic` vs table authority, LLVM-canonical alias requirements, `static mut` cell-backed address-of, CBGR-ref bound-check, three-tier reference dispatch. Pinned rules with regression-test references. |
| **Returned-Reference Contract** | `docs/architecture/returned-reference-contract.md` — what a caller's register holds when a function returns `&T`: four producers (`RefField` 0x0C, `StructFieldAddr` FFI 0x4F, `RefListElement` 0x0B, `DerefValue` 0x1E), two conventions (ADDRESS vs pre-loaded VALUE), the declared `&T` alone cannot select a convention. The actual selected native producer and argument/result adaptations own the carrier; a callee body is evidence only when selected (T1573/T1578). Root of T1188/T1192/T1197; the `Call`-vs-`CallM` call-site trap. |
| **Meta-function registry** | `crates/verum_ast/src/meta_fn.rs` — the ONE roster of `@name(...)` in expression position: each name's arity, its per-position argument expectation, and whether a lowering EXISTS. Four judges read it (parser, attribute validation, type checker, VBC codegen); before T1124 each held a private list and they disagreed — 31 names admitted with no lowering answered `nil`. A name with `Status::Unimplemented` is REFUSED at the call, never typed. Gate: `scripts/ci/check_meta_function_names.py`. |
| **Value-Copy Contract** | `docs/architecture/value-copy-contract.md` — what copying a value MEANS, and the seven syntactic positions that copy: places copy, temporaries do not; `Shared<T>` bumps its refcount; containers copy their spine; references copy as references. One carrier (`value_copy`), pinned by unit tests + spec 628. |
| **FFI Byte-Buffer Contract** | `docs/architecture/ffi-byte-buffer-contract.md` — how byte buffers cross the Verum↔C ABI: packed `[Byte;N]` (`TypeId::U8`) vs NaN-boxed `List`; reserved-stride `FatRef`; `.as_mut_ptr()` on a subslice param (never a raw array, never `transmute`); per-platform `sockaddr` layout. Root of the B1 net-stack cascade; the `&arr`-vs-`&arr[..]` coercion footgun (task #24). |
| **Machine Verification & Theoretical Corpora** | `docs/architecture/msfs-diakrisis-machine-verification.md` + `docs/architecture/MSFS-VERIFICATION-ROADMAP.md` + `crates/verum_proof/` + `crates/verum_kernel/src/arch_anti_pattern.rs` — machine verification, proof kernel (`verum-native/1` dual substitution+NbE checker), and foundational math stdlib (`core/math/hott.vr`, `core/math/cubical.vr`) align with the sibling MSFS, Diakrisis, Math-Foundations, and HOLON corpora. Zero vacuous `ensures true`, zero `requires == ensures` tautologies, zero silent `admit`/`sorry` leaks, zero bare-`Bool` witness theater, mandatory `NonVacuity` witnesses, and semantic negative controls on every gate. |
| Cog system | `crates/verum_modules/` (loader/resolver) + `docs/by-example/10-mount-system/` |
| Roadmap / status | there is NO trusted roadmap document — implementation status truth is `docs/architecture/tech-debt-register.md` + `core-tests/INVENTORY.md` |
| SMT backend examples | `experiments/smt.rs/` |
| verum_llvm fork  | `crates/llvm/verum_llvm/` (in-tree LLVM bindings; do NOT use `inkwell`) |

## VCS: Verum Conformance Suite

`vcs/` holds the spec-test and verification infrastructure. Everything —
test-type/level tables, `@test:`/`@tier:` directive format, runner and
Makefile invocations — is documented in `vcs/AGENTS.md`, which loads
automatically when working under `vcs/`. All `.vr` test files follow the
grammar rules above (`grammar/verum.ebnf`), never Rust syntax.
