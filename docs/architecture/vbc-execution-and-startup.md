# Fast script execution with one VBC semantics

**Design proposal · T6111.** Companion to the
[modular distribution](modular-runtime-distribution.md). Source audit at
`85758ae59`. The proposed types describe responsibilities. They do not
introduce new public runtime APIs.

See the [startup investigation](script-startup-analysis.md) for measured
costs, the distinction between archive and script caches, and the order
in which to remove repeated work. The [VBC execution measurements](vbc-execution-costs.md)
contrast two cache-hit profiles and isolate register traffic in five
equivalent computations.

Optimize for two users. A short script should reach its first useful
operation with minimal setup. A long-running service should amortize
dispatch, lookup and allocation costs without unbounded memory growth.
Both must produce the same observable result and diagnostic location as
ordinary validated VBC. AOT, an editor, a daemon and a JIT are optional.

## Resolve once, execute once

```text
CLI / shebang / stdin / Studio buffer / agent request
       |
       v
SourceSnapshot + project inputs + pinned component generation
       |
       v
ExecutionPlan   mode, reasons, machine, policy, dependencies, limits
       |
       +-- valid native hit --------------------------> host execution
       +-- requested native build or miss ------------> native worker
       |
       +-- interpreted --> check script descriptor and dependency closure
                             | hit                 | miss
                             v                     v
                         validate VBC      compile and check once
                             |                     |
                             +----------+----------+
                                        v
                                 ProgramImage
                                        |
                                        v
                          fresh RunState --> constructors --> entry
```

**SourceSnapshot.** Read the selected input once. Retain the origin, logical
path, exact input bytes, prepared bytes and offsets back to the original.
Parse the shebang and frontmatter once with explicit bounds. Avoid routing
on a fixed prefix that can end in the middle of UTF-8 or a long profile.
An unsaved Studio buffer keeps its supplied path for imports. Never replace
its content by rereading disk. Capture the manifest and dependency lock
under the same snapshot policy. If a required input changes during
preparation, discard the attempt before any user code executes.

**ExecutionPlan.** Resolve explicit flags, frontmatter, project configuration
and defaults using one precedence table with regression fixtures for each
current entry point. Check language version, permissions, dependency policy,
verification requirements, target facts and resources before dispatch. Report
conflicts at the two settings involved. Distinguish unspecified permissions
from an explicitly empty grant set. Store the reason for each effective
setting. Reject unsupported required settings. A timing flag cannot select
a different engine. Resolve native dependencies only after a native miss.

**ProgramImage.** A generation owns immutable validated bytecode, constants,
function descriptors, type and protocol lookup tables, layouts, source maps,
static initializers and dispatch evidence. The load path binds intrinsic
wrappers, protocol witnesses and the matching stdlib generation. Only a
validated image can create executable state. The compiler and cache reader
both produce this same object. Keep the compiler available for dynamic
`core.script` requests without constructing a complete pipeline on each hit.

**RunState.** Configure the VM before instantiation. Allocate a fresh
register file, frames, heap, CBGR state, static cells, capabilities, task
queues, cancellation and diagnostic context for each invocation. Treat
process environment, paths, clock, random state and external handles as live
inputs. Studio can share immutable images across runs. Never share mutable
globals or permission decisions between them. Once a constructor, user
callback or program instruction has begun, an error is final for that run.
Never recompile and replay a partially executed program.

## Cache admission and invalidation

### Local script execution

`FileRun` in `verum_cli/src/commands/file.rs` binds the input snapshot,
effective settings and start time before choosing an execution route.
A named stdin buffer keeps its own bytes even if a file exists at its
logical path. The compiler retains the registered entry file ID. Replacing
the entry symlink during preparation must never redirect compilation.

The VBC lookup key covers the source, selected language features and
project membership. The compiler and CLI share the project file enumerator
so a newly added sibling can invalidate a hit even if every previously
recorded dependency still matches. Content hashes for those dependencies
live in the cache descriptor. Lookup validates the bounded descriptor and
its dependencies before reading the payload. The payload digest binds the
bytes to the descriptor across concurrent replacements. These checks detect
staleness and corruption in the user's local cache. A writer with control of
both files can create a matching digest.

Schema 8 requires a single linked `VEX1` image for scripts and projects.
The CLI checks the cache magic through `InterpreterImage::decode_cache`
before validation. The general interpreter reader can also admit an
ordinary `VBC1` module. Archive and compiler readers require `VBC1`.
The image uses the module's section layout and instruction ABI. Type,
function and structural context declarations use bounded binary records.
An admitted image normalizes its in-memory module header to `VBC1`.

Each binary declaration must satisfy both the binary and canonical JSON
limits. The signature table charges the larger length on every use,
including back references. A definition retains its validated charge so
subsequent references need no extra serialization. The verifier still
receives typed declarations for dispatch and generic witnesses. These
checks run even on a hit with a matching digest. An invalid image cannot
reach entry execution, and the CLI can recompile from the source snapshot.

On a standalone hit, `Session::run_compiled_vbc` bypasses construction of
the compilation pipeline. Project entries still need declaration resolution.
A cold compilation also skips Git unless compile-time code requests the
revision. The first request resolves the revision for the captured project
root and shares that result, including absence, within the compilation.

The interpreter obtains immutable machine facts from the session,
initializes a new VM and installs the invocation policy
before running constructors. An explicit target always requires admission.
On a cache hit with the default host the VM can omit machine discovery
when the complete byte stream contains no machine-query instruction header.
An operand resembling a header may cause an extra lookup. Source compilation
still requests the machine layout in an AOT-enabled build.

The executable's immutable archive is opened through the same index parser
as external archives. Loading a selected member borrows its compressed byte
range. Full-list access materializes owned copies. Mutable access also
retires decoded pages and bases. Each page and base has its own first-load
lock. Failed decodes can be retried. The public member index remains
independently editable and its checks apply on cache hits.

An ambient VBC output call contributes its arguments and formatting
requirements to archive selection. A named import, alias, matching wildcard
export or first-class function value can still require a library function of
the same name. Collect local declarations and imports across the source
units before resolving those demands. Resolve formatted variables within
their own source unit and combine the resulting demands.

`verum run --timings` reports the selected route on stderr. Interpreted
timings include VM execution. Native timings end at handoff. For total
elapsed times use the [process benchmark](runtime-qualification.md).
`diff-tiers` requires two successful child exits, a confirmed route for
each tier and identical stdout bytes, including the final newline. An
execution failure, a missing route and a byte mismatch are distinct
reasons for a failed comparison.

### Requirements for distributed components

1. Derive a deterministic lookup key from canonical, length-delimited
   semantic fields. Include the input kind, logical and resolved entry
   identities, prepared source and relevant raw headers, project and lock
   digests, effective language flags, tier, verification policy, optimization,
   permission policy, ABI, machine and relevant component identities. Avoid
   debug-format strings. Include actual compile-time observations as
   dependencies. Mark a result uncacheable if an input cannot be captured
   reproducibly. Keep credentials and unrelated environment out of reports.
2. Read a bounded descriptor first. Validate its schema and the transitive
   dependency closure, including changes to resolution such as newly present
   shadowing files, moved modules, changed import roots and symlink targets.
   Hash changed or untrusted inputs from stable snapshots. Size and mtime alone
   cannot prove identity. A warm lookup never walks the entire installed SDK.
3. Only then open the exact payload and check lengths, integrity, decoding
   limits, VBC validation, declaration authority and required evidence.
   A digest stored alongside writable data is insufficient proof of origin.
   For executable reuse require an authorized producer and binding to all
   inputs. Never execute an untrusted shared native cache entry. Keep
   permission enforcement in the running VM even on a valid hit.
4. A stale or damaged disposable entry can be rebuilt once from trusted
   source before execution. Record the reason. Fail explicitly on an invalid
   required SDK, missing verification evidence or policy denial. A read-only
   cache can serve valid entries. A write failure cannot invalidate a correct
   run or weaken checks.
5. Publish a complete entry with one writer per key. Readers retain the
   generation they opened. Compress at most once when transfer or storage
   benefits warrant it. Keep incremental size accounting and batch access
   updates. Reconcile the directory during maintenance. A concurrent listing
   must never delete another writer's temporary files.

Regression cases include switching a language feature on the same script,
changing an import without changing its size or timestamp, renaming the
entry, changing a manifest, updating only Studio, replacing a target pack,
interrupted publication, two concurrent writers and a constructor that
appends one record before throwing. The last case must append exactly once.

## Interpreter design

The existing VM has register windows, 64-bit NaN-boxed values, a table of
256 dispatch entries, a pinned module and cached function byte slice.
Small register operands and integer arithmetic already have fast paths.
Build on these in `crates/verum_vbc/src/interpreter/`. Keep canonical VBC
compact for cold code. A short script should never pay for decoding the
entire stdlib or building a second instruction stream.

### 1. One instruction contract

Define operand order, widths, register use, references to other tables,
branch targets, observable failure points, yielding and instruction charges
once. Generate or derive the encoder, bounded operand readers, validator
metadata and disassembler from this description. All backends consume
the same logical operands. Keep operation semantics explicit and reviewable.
Require coverage for every registered opcode and intrinsic. An unknown or
unbound instruction must fail with the function, PC and reason.

Top-level byte `0x82` is permanently retired (T6112). The former `CallC`
encoded a cache slot without identifying an authorized callee. Keep
specialization data outside executable bytecode. A direct `Call` still
identifies the function, and a method call still requires resolution of
the receiver and implementation. Decoders reject the retired opcode at
its own byte offset, even if the following bytes form valid operands for
a direct call. Extended instructions have independent sub-opcode spaces.

### 2. Reduce work before dispatch

Use proven types, liveness and ownership to avoid redundant moves, constant
loads, boxing and oversized register windows during VBC emission. Retain
source mappings and required checks. Preserve copy and drop behavior,
escaping addresses, captured variables, call witnesses and reference tiers.
An optimization must respect the
[value-copy contract](value-copy-contract.md) and
[returned-reference contract](returned-reference-contract.md).
Keep instruction-limit semantics explicit when changing emitted programs.

Use one fallible frame-entry operation for direct, method, closure,
intrinsic and tail calls. Check ABI, operand ranges, call depth and capacity
before committing state. Reserve all needed storage before moving arguments.
On failure leave the caller and ownership state coherent. Reuse register
windows only where initialization, liveness and aliasing are proven. Preserve
CBGR generation changes, epochs and retirement on every exit, including
exceptions and cancellation. Use bounded explicit frames on ordinary stacks.

### 3. Specialize only repeated work

* Stay on the compact byte stream by default. Collect cheap saturating
  counters at selected call sites and loop edges. Compare the overhead
  against a build without counters. Prefer static specialization whenever
  the compiler has complete evidence.
* Keep adaptive state separate from the immutable image. Within a VM,
  identify a site by image generation, function and original PC. Resolve
  a dynamic call through ordinary semantics first. Cache a guarded result
  only when the receiver type, generic arguments, protocol witness,
  implementation identity and dispatch generation justify reuse. Recheck
  mutable authorization. Bound polymorphic entries and stop specializing
  unstable sites. A miss returns to the authoritative resolver.
* For repeatedly executed blocks, compare a compact decoded plan with the
  current byte stream. Each plan records original PCs, operand ranges and
  exits. Start with single-instruction fast paths. Consider combining common
  straight-line sequences only after individual plans win. Never combine
  across a branch target, exception boundary, observable call, suspend
  point or debugger stop. A type mismatch resumes at the first unexecuted
  instruction with all completed writes preserved.
* Cap plan bytes and construction work per VM. Compile plans with bounded
  explicit traversal. Publish only complete plans. Fall back to ordinary
  validated dispatch if a plan is unavailable. Discard plans on generation
  change. Never serialize machine addresses, mutable counters or dispatch
  pointers into portable VBC.

The approach draws on [V8's register bytecode](https://v8.dev/blog/ignition-interpreter)
and [PEP 659's local specialization](https://peps.python.org/pep-0659/).
Verum's static type evidence, protocol rules and CBGR determine when a
specialization is legal. Keep one logical frame and source-location model
across optimized execution and debugging, a useful precedent from
[Sparkplug](https://v8.dev/blog/sparkplug).

### 4. Preserve the observable instruction boundary

The dispatch loop checks the instruction ceiling per instruction and
cancellation and deadlines every 256 instructions. An optimized block
can run as a unit only if its steps fit the remaining fuel and do not
cross a pending observation. Otherwise execute the required prefix with
ordinary dispatch. On a fault charge exactly the instructions reached.
Retain task-turn limits, throw and return handling, CBGR diagnostic sites,
breakpoints and single-step behavior. Switching a module invalidates the
cached code slice before the next instruction.

For example, a four-instruction plan entered at count 254 must check for
cancellation at 256. With a maximum of 256 instructions, instruction 257
cannot modify a register. Compare the exact count, PC and pending task with
the baseline, including its check order. Repeat with a throw in each slot,
a guard miss after a completed write, and a debugger stop inside the plan.

### 5. Scale without taxing small scripts

Initialize I/O reactors, thread pools and device backends only when required.
Do not allocate an OS thread per async task. Retain bounded task turns and
apply backpressure to runnable work, queued I/O, buffers and pending jobs.
Avoid holding shared locks across user code, blocking calls or suspension.
Partition execution feedback by VM. Share read-only program and stdlib pages
across sessions. Account for retained pages and high-water marks, including
cancelled tasks and dropped closures. Test steady-state latency and memory
after repeated project reloads.

Profile allocation, reference traffic, dispatch, branch misses and instruction
cache pressure separately. Compare release builds with representative
profile-guided optimization only after collecting independent training and
evaluation workloads. Keep the declared CPU baseline. Optional hardware
specialization must check actual features. A result measured with MLIR JIT
or a GPU belongs in its own column.

## Transparent tools

Keep ordinary use quiet. Reuse existing surfaces. The additional fields
and behavior in this table are proposed.

| Surface | Guarantee |
|---|---|
| `verum version --verbose` and `verum info --llvm` | Render installed versions and claims from the pinned receipt. Mark a live probe separately. No implicit downloads. |
| `verum doctor --json` | Preserve line-oriented records, stable check IDs and remedies. Distinguish runtime readiness, optional tools, target readiness, cache writability and install permissions. |
| `verum run --interp --timings script.vr` | Show the selected route, cache outcome and reason, validation, compilation, VM preparation and first user instruction on stderr. Preserve stdout byte for byte. |
| `--runtime-report` with `--runtime-run-id` | Bind a bounded report to one observed run, exact source, buffer revision and execution generation. Never initiate a second run. |
| Studio and `verum serve --agent` | Use the same resolver and reason codes for capability discovery, an execution preview without side effects and the actual run. Mark stale previews and results. |

Extend `verum.runtime-report/2` through a coordinated schema change in
`verum_common`, CLI, Studio and protocol consumers. Retain original and
prepared source hashes, observation status and losses. Add generation,
selected tier and reason, target, effective limits, validation and cache
outcome, module and byte counts, first-op timings and child attribution.
Expose requested versus applied options. Report absent, unsupported,
cancelled and truncated observations distinctly. Do not count nested method
times twice. Avoid per-op events by default. Keep code, environment values,
credentials and full paths out of aggregate profiles.

Show the reason at the point of action. If a dependency changed, identify
the affected import and the resulting recompilation. If an offline cross
build lacks a board package, show the required digest, host, target,
size and explicit preparation action. If a program fails after writing a
file, show the mapped source span and exit result without offering a
transparent retry. A report can explain an execution. Verification evidence
has its own authority.

## Qualification

Use an independent parent timer for actual startup and time to first useful
output. Compare identical artifacts and inputs with capture off and on.
Observation can perturb the workload. At the audited revision `--timings`
excludes the earliest native cache path, and runtime reports can cause extra
source loading. Prove route equality before interpreting timing deltas.

| Experiment | Positive evidence | Adverse cases |
|---|---|---|
| VM correctness | Same returned values, stdout, stderr, visible state changes, fault PC and resource accounting | Invalid operands, overflow, NaNs, aliasing, exhausted depth and fuel, cancellation |
| Dynamic calls | Same receiver, witness, implementation and result with plans on and off | Alternating receiver types, changing generation, ambiguous resolution, closures |
| Memory and tasks | Same value copies, drops, task outcomes and diagnostic sites | Escaping references, epoch rollover, reallocation, suspension, cancellation during I/O |
| Installed runtime | Real script runs offline with no native tools, no full SDK scan and no Git process on an eligible hit | Clean HOME, read-only prefix, changed input, damaged cache, offline first use |
| Developer flow | Saved file and unsaved buffer run their exact bytes, one consistent run ID | Concurrent edit, old session during update, missing component, failing constructor |

For fixture comparisons run the baseline and proposed runtime in separate
clean sandboxes. Require the expected outcome and evidence of the selected
path on each side. Two failing commands with equal exit codes do not prove
equivalence. Compare raw program streams separately from tool progress.
Use controlled fixtures for time, scheduling and file writes. Never run a
user's live program twice for a comparison.

Start from the existing `verum_vbc` suites `bytecode_roundtrip_tests`,
`debug_dispatch`, `debug_instruction_count`, `cbgr_epoch_caps`,
`method_dispatch_profile`, `dynamic_protocol_witnesses` and
`cooperative_task_turns`. Exercise all of them with and without each new
optimization. Run `dispatch_microbench` for isolated operations and
`interpreter_benchmarks` for VM costs. Assert expected results outside the
timed section and require nonzero case counts. Include real scripts using
text and file processing, collections, dynamic dispatch, nested imports,
async I/O and long-lived services. Reserve a held-out workload set.

**Initial engineering budgets, pending baseline calibration.** Record raw
samples, exact hardware, power mode, build identity and cache state. Randomize
paired runs. Use at least 100 launches per warm scenario and repeat on
independent hosts. Report cold launches separately. Keep p50, p95, confidence
intervals, memory and artifact size alongside throughput. Record a noisy or
underpowered result as inconclusive.

* Eligible warm script hits require zero compiler pipelines, Git processes,
  backend loads, network requests and synchronous cache maintenance.
* A speculative optimization should improve its target workload by at least
  5% with a paired 95% confidence interval excluding zero. Investigate a
  repeatable p95 startup or throughput regression above 2% on any reference
  workload. Measure the cost of unsuccessful specialization too.
* Test the first prototype with an 8 MiB maximum for adaptive state per VM,
  allocated on demand, then sweep lower and higher limits. A zero budget
  exercises ordinary execution. The cap includes counters and decoded plans.
  Bound total memory across concurrent VMs separately.
* Reject any behavioral divergence, lost diagnostics, skipped verification
  or unbounded growth regardless of speed. Publish measurements of the
  actual installed runtime before claiming speed relative to other tools.
