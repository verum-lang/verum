# A script-first Verum distribution

**T6111 · Design and opt-in build.** The production entry point stays `verum`. A developer
can install one host runtime, execute a source script offline and add native
compilation or an IDE later. The current release workflow still ships a monolithic executable.
The local build below tests the process and data boundaries independently.

The [VBC execution design](vbc-execution-and-startup.md) specifies the
execution plan, cache admission, interpreter optimizations, reporting and
performance tests. The split should remove work from the common case before
adding any new indirection.

## Local modular build

Build each executable in its own Cargo invocation. Building the workspace
together can unify features and silently link the native backend into the
host. The normal CLI build retains both bundled components. Use a dedicated
target directory and an empty installation path. On a Unix host configured
for a full Verum build, run these commands from the repository root.

```sh
set -eu
work=$(mktemp -d)
export CARGO_TARGET_DIR="$work/target"
python3 -B scripts/ci/check_runtime_graph.py
cargo build --locked --release -p verum_cli --bin verum \
  --no-default-features --features runtime,stdlib-sidecar
cp "$CARGO_TARGET_DIR/release/verum" "$work/verum"
cargo build --locked --release -p verum_cli --bin verum \
  --no-default-features --features runtime,embedded-aot,stdlib-sidecar
cp "$CARGO_TARGET_DIR/release/verum" "$work/verum-aot"
cargo build --locked --release -p verum_workbench --bin verum-studio \
  --no-default-features --features stdlib-sidecar
data="$CARGO_TARGET_DIR/precompiled-stdlib"
python3 -B scripts/ci/stage_runtime_components.py stage --output "$work/install" \
  --verum "$work/verum" --aot "$work/verum-aot" \
  --studio "$CARGO_TARGET_DIR/release/verum-studio" \
  --vbca "$data/runtime.vbca" --metadata "$data/runtime.core_metadata" > "$work/stage.json"
digest=$(python3 -c 'import json,sys; print(json.load(sys.stdin)["manifest_sha256"])' < "$work/stage.json")
python3 -B scripts/ci/check_modular_runtime.py "$work/install" --manifest-sha256 "$digest"
```

For a script-only installation, omit both optional builds and their
`--aot` and `--studio` staging arguments. The runtime keeps SMT verification,
the ordinary frontend, the VBC interpreter and CPU execution. Explicit target
selection still requires a verified machine layout. MLIR acceleration and
native target support belong to the native build. The split retains some
duplicated code, including frontend code and parts of the SDK.

For a single-file script host, select `runtime` on its own. This keeps the
standard library embedded while leaving LLVM and Studio out of the binary.
The host can run from an empty directory. Adding the sidecar builds of the
optional tools later also requires installing their matching `stdlib/` files.

```sh
cargo build --locked --release -p verum_cli --bin verum \
  --no-default-features --features runtime
cp "$CARGO_TARGET_DIR/release/verum" "$work/verum-single"
python3 -B scripts/ci/measure_script_runtime.py --work-dir "$work" \
  --verum "$work/verum-single" --verum "$work/install/verum" \
  --cold 11 --warm 60 --loops 24 --import-samples 7 --trace-startup \
  --trace-packaged-script
```

The staging tool creates a new directory and preserves the existing
installation. Run the executable checks only on trusted builds. The local
manifest checks byte identity. Distribution signing and atomic installation
are separate release requirements.

* The launcher finds optional executables beside its resolved path. Missing
  or incompatible components stop the command. No automatic download or PATH
  lookup is involved. On Unix a native handoff replaces the launcher so the
  caller retains the same PID, streams and exit status.
* The native process rechecks the tool version, host target, bake receipt
  and execution route. Disk scripts bind the canonical path, source bytes,
  policy and project inputs before native cache reuse. The native cache keeps
  its own executable identity. A launcher fingerprint cannot authorize a
  worker cache hit. A project resolves its current manifest in each process.
* The adjacent `stdlib/` contains `runtime.vbca` and `runtime.core_metadata`.
  The executable pins the expected lengths and digests. The loader verifies
  both private byte buffers before publication, even on a script cache hit.
  This intentionally charges integrity checking to startup. The symbol graph
  and compressed sources remain embedded. Omitting `stdlib-sidecar` embeds
  the other two files as well.
* Studio checks the SDK before starting the server and receives an explicit
  session token on a private input stream. Standalone `--verum` resolves
  relative to the launch directory. Without that option Studio selects the
  sibling runtime. Navigation and diagnostics share the LSP metadata reader.

## Measured packaging trade-offs

On macOS 27.2.1 arm64, one interleaved series compared four local release
builds after separating debug symbols (`strip -S -x`, local ad hoc signing).
The monolith and intermediate control used earlier source snapshots. The
two script hosts used the same 4,469-file input snapshot and matching
precompiled library. Its VBC archive contained 587 modules. These samples
predate the larger read blocks, owner filter and subsequent archive loader
changes. They do not qualify a public release.

Each cell with two times reports median / p95. The first two timing columns
measure elapsed milliseconds for a fresh process running `hello` with an
empty script cache (11 launches) or a confirmed VBC hit (60). The next
column reports median child CPU milliseconds for those two cases. Import
preparation was timed separately in seven instrumented cold processes.
The VM column uses 24 runs of 200,000 steps with checksum 534766.
Filesystem caches remained warm and other work was running on the host.

| Build | Executable bytes | Cold ms | Hit ms | CPU cold / hit ms | Imports ms | VM ns/step |
|---|---:|---:|---:|---:|---:|---:|
| 71 · monolith | 352,747,664 | 455 / 555 | 28.7 / 40.7 | 435 / 23.1 | 308 / 380 | 208 / 249 |
| 72 · Studio and library embedded | 154,243,280 | 428 / 467 | 13.5 / 23.2 | 411 / 10.0 | 317 / 368 | 209 / 275 |
| 74 · external library | 105,772,128 | 438 / 1,392 | 34.9 / 78.9 | 435 / 39.8 | 303 / 412 | 214 / 231 |
| 76 · embedded library | 150,569,664 | 422 / 463 | 13.7 / 23.0 | 407 / 9.4 | 302 / 433 | 214 / 229 |

Build 74 also requires 44,734,090 bytes of library data. With the 397-byte
manifest its minimum installation saves only 63,049 bytes over build 76.
The standalone host with embedded data is the better script candidate in
this series. The staged installation with both optional tools costs
515,930,401 bytes including one external library, manifest, the 304,252,784-byte
native tool and 61,170,784-byte Studio. Figures exclude debug files, user
caches and a separate source tree. The split increases full SDK size.

In build 76 the Mach-O instruction section spans 66,003,900 bytes.
An exact byte search for the build outputs identified 74,082,280 bytes
of embedded library data. Build 74 still embeds 29,348,190 bytes of that
data, including the 25,065,692-byte symbol graph and 3,817,861-byte
compressed source archive. Moving the remaining data to files would
reduce executable size without removing the cost of an offline installation.

The packaged script mounts `gcd` and `args`, receives one argument and
prints `hello, script 6`. With `run --interp --timings`, four cold runs
and twelve confirmed cache hits gave medians of 4,761 / 569 ms on build 71
and 4,795 / 504 ms on build 76. In a separate build 76 trace the loader
retained 13,074 functions from 31 entries and wrote 11,419,595 bytes of
cached VBC. Keep both workloads in startup reviews. A trivial script alone
misses most of the cost of linking a library body. Neither series establishes
a consistent improvement in VM throughput.

### Separating graph cost from startup cost

Version 6 of the [symbol graph](../../crates/verum_compiler/src/symbol_graph_baked.rs)
uses the sorted declarations as the leading entries of its string table.
An edge into that prefix already names its exact destination. The other
entries retain their original spellings for late resolution. An ordered
list of outgoing edges is stored once, preserving duplicates. Two aliases
can share storage while keeping distinct names and module identities.

The same 587-module library had 255,716 function rows, 553,605 edges
and 465,908 exact destinations. The graph shrank from 25,065,692 to
22,546,144 bytes. A complete traversal resolving every edge took a median
194.25 ms with version 5 and 13.57 ms with version 6 in nine alternating
trials. A script normally consults only part of the graph. In particular,
the packaged example still had to import bodies and check types.

Use a separate empty destination for each executable. The qualification
script checks the UUID, executable code, linkage and a symbolized Rust frame
against that component's own debug file before publishing the local copy.

```sh
python3 -B scripts/ci/qualify_macos_runtime.py --component verum-studio \
  --binary "$work/verum-studio" --dwarf "$studio_dwarf" \
  --destination "$work/qualified-studio"
```

Each row below compares two locally staged builds with embedded data on
the same arm64 Mac. Medians run from the earlier to the later build within
each row. The measurements alternate executables in separate processes
with a fresh Verum home for each cold launch. Each build contributed 15
cold and 60 cached launches of `hello`, nine separate traced import samples,
24 loops of 200,000 steps and eight cold and 40 cached launches of the
`gcd` and `args` script. The latter checks the entire output and run route
with `--timings`. Elapsed milliseconds include process exit. CPU times
include user and system time in the child.

| Pair | Later executable bytes | Hello cold ms | Cold CPU ms | Hello hit ms | Imports ms | VM ns/step | Two imports cold ms | Two imports hit ms |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 77 → 78 | 148,058,608 | 400 → 405 | 391 → 392 | 11.3 → 11.3 | 251 → 250 | 210 → 213 | 3,679 → 3,785 | 478 → 442 |
| 78 → 79 | 148,079,408 | 1,078 → 910 | 488 → 473 | 31.0 → 25.4 | 1,072 → 1,049 | 388 → 349 | 8,498 → 8,162 | 803 → 794 |
| 79 → 80 | 148,079,392 | 1,117 → 997 | 506 → 494 | 18.8 → 21.3 | 500 → 442 | 342 → 330 | 8,349 → 8,578 | 1,041 → 768 |
| 80 → 81 | 148,079,424 | 478 → 557 | 428 → 430 | 12.7 → 12.4 | 273 → 271 | 259 → 240 | 5,153 → 5,036 | 652 → 536 |

Build 77 occupied 150,553,424 bytes. The smaller graph in build 78 saved
2,494,816 executable bytes. The elapsed results vary substantially across
series, including repeated measurements of the same executable during
concurrent builds. No consistent cold-start reduction follows from the
graph traversal result. Import observations come from independent samples
and cannot be subtracted from the cold median.

The [project workload protocol](interpreter-workloads.md) distinguishes
recompilation, verified bytecode reuse and execution after a source edit.
An additional seven-source-file project (3,078 lines) exercised protocol
dispatch across 10,000 states. The check required a matching 742-byte
output including all invariant checks and a numerical checksum. The output
SHA-256 was `2ad3212a223227bc9d857ad105b33b11317e3ae0d82f96763fc42256942329f7`.
Each entry below is a single observation. The repeat uses the checked
project image in a new process, so its in-memory method cache starts empty.

| Build | CPU s, cold / repeat | Elapsed s, cold / repeat | Peak RSS MB, cold / repeat |
|---|---:|---:|---:|
| 79 | 144.4 / 151.5 | 194.7 / 265.6 | 1,955 / 1,052 |
| 80 | 87.2 / 81.6 | 210.4 / 256.8 | 2,100 / 1,051 |
| 81 | 87.5 / 78.0 | 216.5 / 98.6 | 2,190 / 1,056 |

Build 80 compares qualified names without constructing new strings and
keeps a bounded per-VM cache of concrete method resolutions. Cache identity
includes the active module allocation, receiver, selector and arity.
Explicit protocols, generic receivers and calls with witnesses still go
through resolution. Successful hits use ordinary call admission. CPU usage
fell on this workload. The cold elapsed time and peak memory both rose.
Repeat these measurements on an idle machine before setting a release budget.

Build 81 retained identical library bytecode, metadata and symbol graph
bytes. Its packaged executable used 148,079,424 bytes after separating
symbols from the 171,058,328-byte build output. The 97-file project and
the single-file script below performed the same 2.36 million calls and
returned identical output for each corresponding input. Cold and edited
rows are single launches. Repeats are medians of three fresh processes.

| Source layout | CPU ms, cold / repeat / edited | Elapsed ms, cold / repeat / edited |
|---|---:|---:|
| Single file | 4,024 / 814 / 4,154 | 3,531 / 891 / 4,056 |
| 97 files | 24,524 / 955 / 24,060 | 50,979 / 3,990 / 34,495 |

The project still pays nearly the entire preparation cost after an edit.
The seven-file application above has a different bottleneck. Even a
validated cache hit consumes 78 seconds of CPU. Profile dispatch and
execution separately from module preparation before extrapolating startup
measurements to application throughput.

## Developer contract

* **One command, one decision.** Keep existing entry points, including
  `verum run`, shebangs, editor buffers and project manifests. One resolver
  produces an immutable plan and explains mode selection, effective settings,
  required components and missing capabilities. Reuse that decision in CLI,
  Studio and agent sessions. Never repeat a program to collect diagnostics.
* **Predictable first use.** The default download contains the runtime
  and host library ready to execute. An optional small online bootstrap can
  install that same set on first use. Opening a source file in the editor
  or running a dependency cannot silently authorize optional downloads.
* **Reproducible projects.** Resolve an explicit user or CI selection first,
  check it against the project requirement, then use the installed default
  only when compatible. Record the precise toolchain and target identities
  separately from application dependencies. A conflicting pin fails before
  compilation. Keep the previous release usable while installing a new one.
* **One product in the IDE.** Present an install action with download and
  disk sizes only for a missing requested capability. A source-only editor
  request can open the exact matching file without installing a native
  backend. Diagnostics identify the requested action, detected host, target,
  selected release, reason, and a repair that preserves the user's work.

## Size and cost model

The [macOS packaging experiment](runtime-qualification.md) measures a
distribution copy with a matching external symbol file and the full VM.

Local release build 62, revision `576386d6ef61e4f96afbfdd6353298776c8fb16d`,
`aarch64-apple-darwin`, LLVM 23.1.8, workspace release profile.
Executable SHA-256
`5c6a248f80e3eaa610b0c9a6e0d5486a980e750a93907c4713f7258ff1fede41`.
The following Mach-O file ranges are disjoint.

| Range | Bytes | MiB |
|---|---:|---:|
| Instructions, `__TEXT,__text` | 184,419,004 | 175.88 |
| Constants, `__TEXT,__const` | 138,509,120 | 132.09 |
| Link editor data, `__LINKEDIT` | 94,524,792 | 90.15 |
| Remaining sections, headers and padding | 10,879,492 | 10.38 |
| **Whole file** | **428,332,408** | **408.49** |

The following measurements are **inside** those ranges.

* Of 446,010 function starts, ranges whose non-Rust symbols mention LLVM,
  MLIR or LLD account for about **101.8 MiB** of instructions. This is a
  name-based estimate, including alignment. Backend tables, shared utilities
  and Rust wrappers have different attribution. Only an independently linked
  runtime can establish the actual savings.
* `LC_SYMTAB` describes 1,049,932 entries of 16 bytes plus 66,786,928 bytes
  of names, **79.71 MiB** together. Measure stripping a disposable distribution
  copy. Preserve the original, a matching dSYM, PDB or ELF debug file and a
  tested path from a crash report to named frames. Keep the diagnostic
  workspace profile. Finish packaging transformations before platform signing.
* Studio's HTML, JavaScript, CSS, license text and three fonts match **1,249,447
  bytes**. That excludes its Rust code and dependencies. Moving UI assets alone
  makes little difference.

| Embedded data | File offset | Bytes |
|---|---:|---:|
| Filtered source archive | 186,215,504 | 3,794,266 |
| Dependency graph | 190,010,129 | 142,025 |
| `runtime.vbca` | 190,152,990 | 30,336,869 |
| `runtime.symbol_graph` | 220,490,131 | 25,052,488 |
| Prelude seeds | 245,542,703 | 931 |
| Symbol manifest | 245,543,634 | 226,290 |
| `runtime.core_metadata` | 245,769,924 | 14,315,020 |
| **Total** | | **73,867,889** |

To reproduce on the same build, read file ranges from `LC_SEGMENT_64`, count
the symbol and string tables from `LC_SYMTAB`, and join `LC_FUNCTION_STARTS`
with symbols by address. Charge each interval up to the next start or code
section end once, leaving ambiguous and unlabelled ranges separate. Compare
each baked file byte for byte against the executable. Decode the source zstd
frame at the stated offset and compare its path index with
`git ls-tree -r --name-only 576386d6e core`. The frame expands to 22,549,882
bytes and contains 2,587 of 2,589 source files. The host bake omits
`core/sys/embedded.vr` and `core/sys/no_runtime.vr`.

Separating 70.45 MiB of data from the executable moves those bytes into the
installation. Report executable size, compressed transfer, total unique bytes
on disk, pages actually read and peak memory separately. An extra process or
a second copy of the compiler can increase the full SDK footprint.

## What runs on each invocation

| User action | Required components | Execution boundary |
|---|---|---|
| Help or version | Host executable | Local, no package lookup |
| Source script, stdin, expression, REPL | Host executable and matching runtime data | Front end, VBC generation and VM in the same process |
| Valid script cache hit | Host executable and the referenced runtime generation | Validate bytecode, restore dispatch and execute in process |
| Native build or native run | Host driver, matching native result or native tools and target data | Check the native cache before starting a worker |
| Studio, LSP, DAP | Host development tools and matching source data | One tools binary with separate command modes |
| Optional accelerated kernels | Compatible compute provider and device capabilities | Load only for requested acceleration |

The small executable should do useful work directly. No persistent daemon,
general-purpose launcher subprocess or network check belongs on a warm script
invocation. Preserve shebangs, stdin, exit status, cancellation, project and
frontmatter tier selection, script dependencies, locks, permissions, type
checking, CBGR, verification and dynamic `core.script` compilation. A request
for native execution must remain native even when the component is missing.

### Three dependencies to break before reducing the runtime

1. **Machine facts.** Fresh scripts and cache hits share
   `Session::interpret_vbc` in `crates/verum_compiler/src/pipeline/execution.rs`.
   They request a machine before constructors if the caller supplied a
   target or the bytecode can inspect it. Tests and the REPL still call
   `Session::execution_target` unconditionally. With AOT enabled,
   `crates/verum_codegen/src/llvm/target_settings.rs` constructs an LLVM
   target machine. Without AOT, the current compiler can return the generic
   VBC layout or no capabilities. Define one immutable machine description
   consumed by configuration, declarations, metaprograms, VM and native code.
   Generate verified ABI layouts and feature definitions from the release
   backend. Combine them with host CPU and OS capability detection at runtime.
   Compare against LLVM on real hosts, including feature restrictions. Preserve
   the distinction between an implicit host CPU and an explicit target with
   the same triple. Reject unrepresentable selections or ask the native
   provider before compilation. Never reuse another machine's detected CPU
   capabilities solely because its release ID matches.
2. **Verification.** Keep the existing verification implementation in the
   first runtime. In `pipeline/phases_orchestration.rs` the branch without
   `smt-verification` can return success without performing the phase.
   Turning off a Cargo feature is insufficient. Later, separate solver
   execution only behind explicit obligations and validated results.
   A missing provider, timeout or unknown answer cannot discharge a proof.
   Include negative controls and compare diagnostics against the full build.
3. **Dependency boundaries.** The CLI directly links native and editor crates.
   Compiler defaults include AOT and VBC defaults include MLIR JIT. Give the
   runtime its own small Cargo dependency graph. Build each product with a
   separate Cargo invocation to avoid workspace feature unification. Gate
   both the resolved graph and the final link map, including static libraries.
   Audit package management, Git and distributed cache dependencies separately.
   Move optional work off the script path without breaking locked dependencies.

## Native builds and cross compilation

Prefer a host executable, `verum-aot`, with a private LLVM/MLIR/LLD stack.
Static linkage **inside the worker** is acceptable. The runtime pays no
native loader cost and the worker can exit to release backend memory.
A first prototype may forward the complete native command and inputs to
the existing compilation pipeline in the worker. Compile source once.
Measure duplicate front-end bytes before committing to this arrangement.

The desired boundary keeps the front end in one place. Resolve the target
before `@cfg`, imports, layout, type checking and VBC generation. Exchange
a versioned, length-bounded request containing the selected machine facts,
target SDK identity, typed VBC, layouts, specialization and lowering facts,
entry points, link inputs and source locations. Audit the in-memory lowering
dependencies before declaring this format sufficient. Compare with a direct
native build. A cached host script module alone is insufficient input.
Reserve a dedicated channel for requests and structured diagnostics. Stream
large payloads by checked file ranges, propagate cancellation, and publish
the output atomically only after a successful link.

If profiling shows a benefit for repeated builds, compare a reusable worker
against a private host `cdylib`. A shared library requires a versioned ABI,
bounded byte buffers, explicit ownership and release functions, error codes
and a defined lifetime. Keep Rust traits, references, allocators and LLVM
pointers on their originating side. Never implement Verum operations in
foreign shims. A process boundary alone provides no sandbox.

For example, an Apple ARM64 host building firmware runs the Darwin ARM64
worker. It selects a target backend, the firmware ABI and target-specific
stdlib, linker script and board configuration. The target never supplies a
loadable host library. Key target assets by triple, CPU/features as required,
ABI, runtime profile and SDK digest. Share backend families across targets.
Obtain SDKs separately where redistribution is restricted. Inspect artifacts
against the [target ABI contract](no-libc-architecture.md). Report code
generation, linking and actual execution as separate levels of evidence.
Apply the same distinction to GPU object generation, driver loading, kernel
execution and result checks. Keep the portable interpreter independent of
MLIR JIT and check numerical equivalence where both execution modes exist.

## Standard library and editor data

Open one immutable runtime generation for the lifetime of a session. Its
receipt binds the producer, target, source tree, archive, metadata and symbol
graph, extending `verum-stdlib-bake-v2` in
`crates/verum_compiler/build_support/bake_receipt.rs`. Replace embedded
pointer identity and global static byte references with owner-backed views.
Start with the existing matched artifacts as sidecars to isolate the cost of
storage changes. Keep a single implementation of the format readers.

| Current cost | Proposed change | Measurement |
|---|---|---|
| `stdlib_index.rs` can initialize all source text just to list paths | Store a path and module directory with independent source ranges | Bytes decompressed to enumerate paths must be zero |
| `verum_vbc/src/archive.rs::read_archive` copies every compressed frame before lazy decode | Validate the directory once, retain backing storage, fetch only reachable frames | Count bytes copied, read and decoded per invocation |
| `CoreMetadataIndex::open_static` borrows data and decodes shards on demand | Retain per-shard verification and caching with an owned backing | Count shards, decompressions and cache hits |
| Scripts and editors share large symbol data | Trace actual queries, separate essential lookup tables from optional navigation data | Prove identical resolution, dispatch, diagnostics and completion |

Keep hot directories and small frequently accessed tables directly readable.
Compare read-only file mapping with bounded positional reads. Compare plain
and independently compressed module frames under cold and warm filesystem
caches. Compress downloads independently of the installed representation.
Mapping a serialized Rust object does not make deserialization free. Use
checked offsets, defined endianness and alignment, decoded size limits and
bounded traversal. Check identity and integrity before consuming a range.
Map only when the backing cannot be truncated or modified during use.
Use verified private buffers otherwise. Test concurrent replacement and
garbage collection while an older process is reading.

Some protocols, implementations and generic definitions still require source
during compilation. Initially include all required text in the runtime pack.
Remove a source read only after an equivalent compiled representation passes
the same programs. An offline project that needs an ordinary core module must
never trigger a source download. Ship the **complete**, revision-matched
`core/` tree for navigation and cross builds, including host-excluded files.
If the measured cost is small, the default distribution can include one
indexed full source pack serving all three consumers. Extract physical
files on demand for tools that need paths.

### Studio and language services

Build and run the standalone CPU debugger from a workspace checkout with

```sh
cargo build --locked --release -p verum_workbench --no-default-features --bin verum-studio
target/release/verum-studio --workspace "$PWD" --verum /absolute/path/to/verum
```

Use the configured Cargo target directory if it differs from `target`.
This build retains VBC code generation, compressed archives, interpreter
dispatch, language services and the solver. It excludes the MLIR JIT.
The default build enables the accelerated tensor backend. Build the
standalone package separately so Cargo does not unify its features with
those of the full CLI. The editor still needs a matching CLI for external
jobs such as formatting and linting. The hosted language service uses the
runtime selected by Studio for both commands. Standalone LSP clients can
configure their own executables.

Route `verum studio`, `verum lsp` and `verum dap` to a host `verum-tools`
component. Keep Studio's in-process language service and existing public
transports. Hand off stdio, signals, cancellation, EOF and exit status
without writing installation messages to protocol streams. Pass the pinned
absolute path of the real runtime for Studio jobs and editor checks.
`current_exe()` in a worker identifies the worker.

Provide metadata, runtime projection evidence and source together. Keep
`verum-stdlib://` and `verum/stdlibSource` tied to the exact content
generation. The full tree's SDK identity and the filtered source archive's
SHA-256 have different meanings. Bind both in the receipt and verify each
requested file against its source map. Never open a similarly named file
from a different SDK. Exercise definitions, hover, references and diagnostics
while another release is installed.

## Installation and first use

Offer the same artifacts through a default offline-capable runtime archive,
a small online installer and a complete offline SDK. A package manager or
container may use a read-only prefix. A per-user installation could look like
this, with the same layout on Windows using host-native executable names.

```text
~/.verum/
  bin/verum                          active runtime entry
  releases/<release-id>/<host>/      immutable manifest and component references
  store/<digest>/                    immutable unpacked component
  state/                             installed sets, active generation, leases
  staging/                           incomplete transfers and validation
  cache/                             disposable data partitioned by producer
```

1. **Install.** The online installer resolves one authenticated release for
   the host. The runtime archive already contains the complete local set.
   Pin each executable to its compatible manifest identity. Keep one atomic
   activation point per installation. Never resolve a second global
   "latest" when starting a worker.
2. **First invocation.** A normal script uses its installed runtime locally.
   With the optional bootstrap, fetch the matching runtime set once on first
   use. On explicit requests for tools or AOT, resolve only missing components
   from that generation. Show transfer size and destination before an
   interactive install. Allow prefetch by deployment tooling. Noninteractive,
   offline and editor protocol calls must honor installation policy and fail
   with the missing component ID and remedy. A script, manifest or dependency
   cannot authorize a tool install or choose a worker path.
3. **Prepare and activate.** Verify signed metadata, supported schemas, host,
   target, lengths and digests. Lock by component ID, stage on the destination
   volume, reject unsafe paths and oversize expansion, verify unpacked files,
   then atomically publish a complete set. Simulate interrupted downloads,
   expired or invalid metadata, full disks and concurrent first use. Keep the
   previous working set available throughout.
4. **Run.** Pin a generation for the process tree. Use absolute component
   paths under the trusted installation. Keep project-controlled SDK source
   overrides separate. Avoid rescanning the full SDK, hashing every executable
   or probing the network on every launch. Keep checks of untrusted inputs
   and accessed bytes. An installation receipt by itself cannot establish
   that mutable files still match.
5. **Upgrade and recover.** Updates are explicit. Activate a verified set,
   retain rollback and collect only unreachable components without live
   leases. Keep settings, project data and source edits separate. Removing
   a cache must never uninstall the toolchain. The existing cog updater
   and `stdlib install` source export have distinct responsibilities.

Adopt the [TUF update workflow](https://theupdateframework.github.io/specification/latest/)
for online distribution, including trusted root rotation, expiration,
version checks and consistent snapshots. Use a maintained client. Explicit
local selection of a previously verified release must never rewind the
updater's trusted metadata state. Check freshness during acquisition.
Offline execution of an installed generation has no update dependency.
Publish a component inventory and
[SLSA build provenance](https://slsa.dev/spec/v1.2/build-provenance)
bound to each artifact digest, source, builder and build inputs. Verify them
against release policy before promotion. These are proposed release gates.

Extend script and build cache keys with the **relevant** compiler, VBC wire
format, verification policy and evidence, runtime pack, machine description,
source, dependency graph and flags. Include the native backend for native
output. Installing Studio should preserve warm script hits. Preserve
`deserialize_module_validated` and intrinsic and protocol restoration.
Remove the default pipeline constructor's eager Git query from eligible
cache hits. Capture observable project facts when required and include
them in the dependency record. The stdlib bootstrap has a separate
constructor.

## Migration and release criteria

Land each change on `main` with differential tests against the same source
revision. Keep the existing distribution until the replacement passes. Remove
superseded paths after cutover.

| Step | Evidence required before proceeding |
|---|---|
| 1. Measure packaging | Compare original and symbol-separated copies. Verify named crash reports and clean-machine startup on each host. |
| 2. Extract machine facts | Differential tests for implicit and explicit host, cross layout, feature overrides, atomics, metaprograms, invalid CPUs and cached execution. |
| 3. Link a runtime-only product | No LLVM, MLIR, LLD or tools in the runtime graph or link map. With those components physically absent, execute source, cached scripts and dynamic compilation offline. Compare failures and results, including contracts and CBGR. |
| 4. Externalize the bake | Prove identical module resolution and archive coverage. Reject mixed generations, bad offsets, corrupted frames and partial installs. Verify lazy loading on small and large programs. |
| 5. Deliver workers | Compare native artifacts, diagnostics and target matrices. Exercise Studio, VS Code, LSP and DAP from installed packages with a clean PATH, including cancellation and headless runs. |
| 6. Publish components | Test offline archives, bootstrap, repair, concurrent activation and rollback. Validate the same artifacts advertised by the website on all six hosts in `.github/verum-hosts.json`. |

Measure at least 30 independent process launches per warm scenario on the
same hardware. Record host, source revision, cache state and artifact hashes.
Separate first installation, first compilation, filesystem-cold execution and
warm bytecode hits. Include a trivial script, imports with generics and
protocols, invalid code, a changed dependency, a project, a native build and
an editor navigation request. Record median and p95 time to first useful
output, total time, peak RSS, bytes read and decompressed, page faults,
children, loaded images and network requests. Compare the first and repeated
native builds separately. A release candidate needs smaller **installed
runtime and transfer** sizes, unchanged validation and no reproducible
script-start regression. Publish the full SDK cost alongside the runtime.

Update `.github/workflows/build-verum.yml`, `scripts/ci/check_packaged_script.py`,
`check_host_tls_dependencies.py`, `check_release_assets.py` and the
[host packaging contract](host-transport-packaging.md) together. Replace the
current embedded-byte location check with evidence that the extracted CLI
opens the exact qualified artifacts. Run archive availability and panic-stub
scans on those bytes. Retain clean-home script and failing-source tests,
strict proof checks and target qualification as distinct reports.

Design the Cargo developer installation and OS packages alongside the
archive. A recipe that extracts just `verum` will lose its runtime data.
Version the download manifest for separate component assets and update
the website synchronizer, download choices and all localized installation
instructions before switching the default. Never advertise an unqualified
target as a supported deployment environment.
