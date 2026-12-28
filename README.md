<div align="center">

<img src="assets/brand/verum-emblem.svg" alt="Verum emblem" width="112" height="112" />

# Verum

**From single-file scripts to zero-libc native systems — with explicit contracts, graded memory safety, and machine-checked proofs.**

[Documentation](https://verum-lang.org/docs/intro) ·
[Installation](https://verum-lang.org/docs/getting-started/installation) ·
[Language Tour](https://verum-lang.org/docs/getting-started/tour) ·
[Standard Library](https://verum-lang.org/docs/stdlib/overview) ·
[Verum Studio](https://verum-lang.org/studio) ·
[VS Code Extension](https://marketplace.visualstudio.com/items?itemName=MaximSereda.verum-vscode) ·
[Blog](https://verum-lang.org/blog)

</div>

---

Verum is a statically typed systems language and verification platform designed as one coherent stack: language, shared bytecode and native execution tiers, pure-Verum standard library, formal proof kernel, and integrated workbench. Run a single `.vr` script without project boilerplate, prove function contracts with bundled SMT solvers, or compile native executables without libc.

Its guiding principle is **semantic honesty**: types describe meaning (`List`, `Text`, `Map`), dependencies are declared explicitly (`using [...]`), safety trade-offs are visible in the type syntax (`&T`, `&checked T`, `&unsafe T`), and correctness claims rest on inspectable evidence rather than convention.

<br />

<div align="center">
  <a href="https://verum-lang.org/studio">
    <picture>
      <source media="(prefers-color-scheme: dark)" srcset="assets/studio/workspace-dark.png" />
      <source media="(prefers-color-scheme: light)" srcset="assets/studio/workspace-light.png" />
      <img src="assets/studio/workspace-dark.png" alt="Verum Studio workbench showing Explorer, Verum source editor, Run/Check/Prove toolbar, SHA-256 execution receipts, and Collaborator panel" width="100%" />
    </picture>
  </a>
  <p><sub><strong>Verum Studio</strong> — local browser workbench (<code>verum studio .</code>) with live LSP diagnostics, source-bound SHA-256 execution receipts, proof replay, and human-in-the-loop agent collaboration.</sub></p>
</div>

---

## A Taste of Verum

Pure domain invariants stay verifiable by the solver (`requires` / `ensures`), while runtime capabilities are wired explicitly through `context` and `provide` — no hidden globals, no macro punctuation, and exhaustive pattern matching:

```verum
type Account is {
    owner: Text,
    balance: Int { >= 0 },
};

type TransferError is
    | NonPositiveAmount
    | InsufficientFunds { available: Int, requested: Int };

public context AuditLog {
    fn record(entry: Text);
}

// Pure domain invariant — discharged statically by `verum verify`.
fn compute_debit(balance: Int, amount: Int) -> Int
    requires amount > 0
    requires balance >= amount
    ensures result == balance - amount && result >= 0
{
    balance - amount
}

// Explicit runtime dependency via `using [AuditLog]`.
fn debit(account: &mut Account, amount: Int) -> Result<Int, TransferError>
    using [AuditLog]
{
    if amount <= 0 {
        return Result.Err(TransferError.NonPositiveAmount);
    }
    if amount > account.balance {
        return Result.Err(TransferError.InsufficientFunds {
            available: account.balance,
            requested: amount,
        });
    }
    let next = compute_debit(account.balance, amount);
    account.balance = next;
    AuditLog.record(f"{account.owner}: -{amount} -> {next}");
    Result.Ok(next)
}

type StdoutAudit is {};
implement StdoutAudit {
    public fn record(&self, entry: Text) {
        print(f"[audit] {entry}\n");
    }
}

fn main() {
    provide AuditLog = StdoutAudit {};
    let mut acct = Account { owner: "treasury", balance: 1000 };
    match debit(&mut acct, 250) {
        Result.Ok(next) => assert_eq(next, 750),
        Result.Err(_)   => panic("unexpected error"),
    }
    assert(debit(&mut acct, 900) is Result.Err(TransferError.InsufficientFunds { .. }));
    print(f"balance={acct.balance}\n");
}
```

```bash
verum check ledger.vr    # type-check types, refinements, and context obligations
verum verify ledger.vr   # discharge `requires` / `ensures` contracts via SMT
verum run ledger.vr      # execute immediately on the Tier 0 VBC interpreter
verum build              # compile native Tier 1 binary through LLVM AOT
```

---

## Platform Architecture

Verum unifies execution, safety, and verification around a single intermediate representation (**Verum Bytecode, VBC**) and explicit static boundaries.

### Three-Tier Graded Memory Safety (CBGR)

Memory safety is expressed directly in reference types rather than behind a single all-or-nothing borrow discipline:

| Tier | Syntax | Layout / Mechanism | Overhead | Role |
| --- | --- | --- | --- | --- |
| **Tier 0** | `&T` / `&mut T` | Capability-Based Generational Reference (`ThinRef` 16 B, `FatRef` 32 B) | Runtime generation + epoch check | Default safe reference without lifetime annotations |
| **Tier 1** | `&checked T` | Static escape and ownership analysis proves non-escaping borrow | **0 ns** | Zero-cost compiler-verified reference |
| **Tier 2** | `&unsafe T` | Raw boundary reference outside automatic CBGR checks | **0 ns** | FFI, allocators, and audited low-level primitives |

### VBC-First Dual Execution & Zero-libc AOT

One parser, type checker, and VBC lowering drive both execution tiers, verified against each other with `verum diff-tiers`:

- **Tier 0 — VBC Interpreter (`verum run --interp`):** immediate script execution, fast iteration loops, and runtime CBGR diagnostics.
- **Tier 1 — LLVM AOT (`verum build`):** lowers VBC intrinsics directly to LLVM IR and target OS ABIs with **no libc dependency** and no authored C/C++ shims:

| Target Platform | Generated AOT OS Boundary |
| --- | --- |
| **Linux** (`x86_64` / `aarch64`) | Direct kernel syscalls (`syscall` / `svc #0`) — no glibc or musl |
| **macOS** (Darwin) | Documented `libSystem.B.dylib` system ABI boundary |
| **Windows** | `kernel32.dll` + `ntdll.dll` only — no MSVC CRT or UCRT |
| **FreeBSD & Embedded** | Direct syscalls on FreeBSD; bare-metal zero-OS target for embedded |

### Explicit Contexts vs Computational Properties

Verum keeps runtime dependency injection strictly separate from compile-time effect analysis:

| Axis | Mechanism | Phase | Overhead |
| --- | --- | --- | --- |
| **Context System (DI)** | `context`, `provide`, `using [Database, Logger]` | Runtime | Explicit scoped injection, zero hidden globals |
| **Computational Properties** | Compiler-inferred `Pure`, `IO`, `Async`, `Fallible`, `Mutates` | Compile-time | **0 ns** static tracking |

### Gradual Verification, Trusted Kernel & Architecture-as-Types (`ATS-V`)

- **Contracts & Refinements:** inline predicates (`Int { >= 0 }`), `requires` / `ensures` clauses, and gradual verification levels from runtime checks to static SMT proofs.
- **Trusted Proof Kernel (`verum-native/1`):** dual substitution + NbE term checker in [`crates/verum_kernel/`](crates/verum_kernel/) with optional independent Lean replay for supported proof exports.
- **Architecture as Types (`ATS-V`):** `@arch_module` declarations encode module boundaries, capability surfaces, and verification maturity directly in source — inspectable via `verum arch` and **Verum Studio**.

<div align="center">
  <a href="https://verum-lang.org/studio">
    <picture>
      <source media="(prefers-color-scheme: dark)" srcset="assets/studio/architecture-dark.png" />
      <source media="(prefers-color-scheme: light)" srcset="assets/studio/architecture-light.png" />
      <img src="assets/studio/architecture-dark.png" alt="Verum Studio module architecture view showing @arch_module inspection, Proof Infoview contracts, and CBGR Reference Heatmap with one-click promotion to &checked" width="100%" />
    </picture>
  </a>
  <p><sub><strong>Architecture, Proof Infoview &amp; CBGR Heatmap</strong> — inspect <code>@arch_module</code> declarations, live contract verdicts, and promotable Tier 0 references directly alongside source.</sub></p>
</div>

---

## Standard Library (`core/`)

The Verum standard library is written in Verum under [`core/`](core/) and baked into an embedded `.vbca` archive at compiler build time. See [`core-tests/INVENTORY.md`](core-tests/INVENTORY.md) for live module-by-module conformance status and the [Standard Library Reference](https://verum-lang.org/docs/stdlib/overview) for full API documentation.

| Domain | Modules | Highlights |
| --- | --- | --- |
| **Foundations & Data** | `core.base`, `core.collections`, `core.text`, `core.time` | `Maybe`, `Result`, `Heap`, `Shared`, `List`, `Map`, `Set`, `Deque`, `BTreeMap`, `Decimal`/`BigInt`/`Rational`, regex, `Duration`, `Instant` |
| **Runtime, I/O & Concurrency** | `core.io`, `core.sys`, `core.mem`, `core.sync`, `core.async`, `core.runtime` | Buffered I/O, OS syscall layers, allocators, `Mutex`, `RwLock`, atomics, structured concurrency, channels, timers, `select` |
| **Networking & Web** | `core.net` (`tls13`, `http2`, `http3`, `quic`, `weft`, `proxy`) | TCP/UDP/Unix sockets, DNS, CIDR, pure-Verum TLS 1.3, HTTP/1.1, HTTP/2 + HPACK, QUIC, HTTP/3 + QPACK, `Weft` async HTTP framework |
| **Cryptography & Security** | `core.hash`, `core.mac`, `core.subtle`, `core.security` | SHA-2/SHA-3/BLAKE3, constant-time HMAC & Poly1305, AEAD, X25519/Ed25519/P-256, HKDF/PBKDF2/Argon2id, X.509, JWT, PQ/ML-KEM/ML-DSA |
| **Data, Caching & Observability** | `core.database`, `core.cache`, `core.storage`, `core.metrics`, `core.tracing`, `core.encoding` | Native SQLite/PostgreSQL/MySQL drivers, `CacheBackend` (`MemoryCache` LRU+TTL & Redis), S3 signing, Prometheus metrics, W3C tracing, JSON/CBOR/BSON/DER/Base64/Hex |
| **Math, CLI & Verification** | `core.math`, `core.simd`, `core.term`, `core.cli`, `core.shell`, `core.proof`, `core.verify` | Linear algebra, autodiff, tensors, SIMD vectors, TUI widgets, CLI & shell pipelines, tactics, HoTT/cubical foundations |

---

## Quick Start

### 1. Install a prebuilt development binary or build from source

Daily development binaries for Linux, macOS, and Windows are published on the [dev release page](https://github.com/verum-lang/verum/releases/tag/dev) (see the [Installation Guide](https://verum-lang.org/docs/getting-started/installation) for checksum verification and platform details).

To build the `verum` CLI from source (requires Rust `1.93+` and CMake):

```bash
git clone https://github.com/verum-lang/verum.git
cd verum
git submodule update --init --depth 1 -- vendor/z3

# Interpreter, type checker, SMT verification, and LSP (no LLVM build needed):
cargo build --release -p verum_cli --no-default-features --features runtime --bin verum

# Full toolchain including Tier 1 LLVM AOT (builds managed LLVM SDK first):
./llvm/build.sh && cargo build --release -p verum_cli --bin verum

./target/release/verum doctor
```

### 2. Core CLI workflow

```bash
verum new my_app            # scaffold a new Verum project
verum run hello.vr          # run a single file (Tier 0 interpreter)
verum check                 # fast type, refinement, and context checking
verum verify                # SMT contract verification
verum test --interp         # run @test suites on the VBC interpreter
verum build --release       # compile native Tier 1 AOT binary
verum diff-tiers hello.vr   # verify interpreter vs native AOT output parity
verum studio .              # launch Verum Studio in your browser
```

### 3. Editor support (VS Code)

Install **Verum for VS Code** from the [Visual Studio Marketplace](https://marketplace.visualstudio.com/items?itemName=MaximSereda.verum-vscode) or run:

```bash
code --install-extension MaximSereda.verum-vscode
```

Opening any `.vr` file starts `verum lsp` automatically. See the [VS Code extension guide](https://verum-lang.org/docs/tooling/vscode-extension/) for configuration details.

---

## Repository Structure

| Path | Contents |
| --- | --- |
| [`grammar/verum.ebnf`](grammar/verum.ebnf) | Authoritative EBNF grammar specification for Verum syntax |
| [`crates/`](crates/) | Compiler, type checker, CBGR analysis, SMT/proof kernel, VBC VM, LLVM/MLIR codegen, LSP, DAP, CLI, and Studio workbench |
| [`core/`](core/) | Standard library implemented in Verum |
| [`core-tests/`](core-tests/) | Standard library conformance test suites and live [`INVENTORY.md`](core-tests/INVENTORY.md) |
| [`vcs/`](vcs/) | Verum Conformance Suite (`vtest`, `vbench`, `vfuzz`, language specification tests) |
| [`docs/`](docs/) | Architecture contracts, language examples (`docs/by-example/`), and engineering notes |

---

## Project Status

**Verum is in active pre-release development.** The compiler, standard library, native AOT backend, verification pipeline, and package registry are actively evolving and not yet a stable production release. The compiler is currently implemented in Rust; self-hosting is a long-term milestone. Conformance status and open platform limitations are tracked openly in [`core-tests/INVENTORY.md`](core-tests/INVENTORY.md) and [`docs/architecture/tech-debt-register.md`](docs/architecture/tech-debt-register.md).

## Contributing & License

Issues, bug reports, conformance test cases, and pull requests are welcome via [GitHub Issues](https://github.com/verum-lang/verum/issues). Before writing `.vr` code, consult [`grammar/verum.ebnf`](grammar/verum.ebnf) and [`AGENTS.md`](AGENTS.md).

Verum is dual-licensed under either of:

- **MIT License** ([LICENSE-MIT](LICENSE-MIT) or https://opensource.org/licenses/MIT)
- **Apache License, Version 2.0** ([LICENSE-APACHE](LICENSE-APACHE) or https://www.apache.org/licenses/LICENSE-2.0)

at your option.

Unless you explicitly state otherwise, any contribution intentionally submitted for inclusion in Verum by you, as defined in the Apache-2.0 license, shall be dual-licensed as above, without any additional terms or conditions.
