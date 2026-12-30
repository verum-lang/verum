# A small native tier for verified VBC

**Decision for the first experiment (T6607).** Keep the portable interpreter
as the default. Prototype a Verum-owned, optional compiler for hot regions.
Use the same checked operation graph for interpretation and code emission.
No executable memory or native entry point is enabled by this decision.

A native tier earns its place when an application saves more time than it
takes to prepare, emit and publish the code. A large application can
consist almost entirely of cold functions. A two-line script can spend
most of its time inside one library routine. Measure demand at the actual
call sites and loop headers.

## What the available plans cover

An instrumented replay of the optimized VM at `e4751e3e2` counted the cost
returned by `loop_region::Plan::execute` after its existing entry guards.
Each completed round contributes its original VBC instruction count.
The denominator includes constructors and the first entry invocation on
the same thread. Output was checked against the workload reference.
The [mixed workloads](../../scripts/ci/mixed_workloads) used the tree
at `24f8f01c2994a23e10d31bf9a57f7361c60657c6`. The two synthetic
96-module inputs are [throughput controls](vbc-executable-lowering.md).

| Frozen workload | Logical steps | Steps in completed loop rounds | First distinguishing operation |
| --- | ---: | ---: | --- |
| UHM, M1 | 555,047,950 | 351,588 (0.063%) | Append |
| Route grouping, 19,321 paths | 133,584,782 | 29,425,664 (22.0%) | Indexed read |
| Outline processing, 129 documents | 96,444,723 | 44,648,224 (46.3%) | Indexed read |
| 96 modules, calls | 381,361,166 | 0 | No plan entered |
| 96 modules, inlined | 343,612,430 | 0 | No plan entered |

This counter measures one existing loop executor. It excludes other
optimizations such as scalar leaves. Group plans by the first applicable
condition in order of indexed read, append, typed copy or drop, remainder,
other unsupported operation and unsupported input tag. No completed
rounds remained for a pure integer emitter in these samples. A plan with
an indexed read can have other barriers too. Instruction coverage alone
cannot establish CPU savings or an upper bound for a different compiler.

Use pure integer code only to qualify correctness. For application speed,
first collect sampled CPU and per-site visits across calls and backedges,
including sites rejected by the current plans. Track the reason for each
exit. Prioritize safe read-only spans, explicit bounds, versioned values
across basic blocks and direct calls with verified callee identities.
An interpreter can reuse the same facts. Only fuse a mutating operation
when its commit point, capacity, aliasing and failure order are explicit.

## What to share

1. The [image loader](../../crates/verum_vbc/src/interpreter/image.rs)
   admits an immutable image. Bind an executable plan to that owner, the
   verified function and PC range, host ISA, CPU features, ABI and lane
   representation. Keep permissions and mutable caches in the VM. A
   different image, changed bindings or a new observer invalidates entry.
2. Reuse the [scalar leaf graph](../../crates/verum_vbc/src/interpreter/dispatch_table/handlers/scalar_leaf/region.rs)
   and [loop plan](../../crates/verum_vbc/src/interpreter/dispatch_table/handlers/scalar_run/loop_region.rs).
   Each definition names a value version. A move can alias a version.
   Add original PC and logical cost to each operation, including eliminated
   moves. Preserve the order of reads, potential failures and observable
   writes. The emitter receives this representation after validation.
   It never re-parses the byte stream.
3. The interpreter owns input guards, materialization of constants, effect
   boundaries, permissions, interrupt checks, call frames and publication
   of changes. The initial ABI admits fixed-size lanes, an exit reason,
   and, for loops, an iteration allowance and completed round count.
   No Rust enum layout, VM pointer, import, allocation,
   host call or persistent guest address crosses that boundary.

Start with a straight-line leaf with a fixed cost and known output slots.
The dispatcher already charged its first opcode. Check the remaining
cost before publication, add only `steps − 1` and resume at the outer
`Ret`. The dispatcher executes that return. A later conditional version
also needs a validated path cost for the selected arms. If a guard fails,
execute the original handler with the original first charge intact.

The first loop experiment admits a pure integer recurrence with a checked condition,
invariants, moves, increment, decrement and wrapping add, subtract or
multiply. Preserve integer and boolean tags across backedges. Check every
required intermediate against the inline integer range. Preserve signed
comparisons. Decline division, remainder, floating point, arbitrary memory
operations, typed copies, drops and unresolved calls before any mutation.
Represent the current and trial iteration separately. Even a swap must
read all old values before overwriting them.

For loops, return only completed rounds. On a failed guard discard the speculative
bank. Publish registers from the last complete round, charge exactly
`completed × wire_count`, leave the PC at the header and run the
unfinished round under normal dispatch. Never charge the already-taken
backedge twice. Limit work to the next mandatory poll and remaining fuel.
A debugger, suspended task, stale plan or insufficient allowance must be
able to take the ordinary path with the same observable state.

## Backend choices

* Start with one-pass emission on the development host, then add a second
  ISA only after independent validation of the first. Begin with a small
  volatile register set, last-use information, explicit spill slots and a
  fixed resource bound. Reject unsupported graphs before allocating code.
  Keep architecture-specific encodings out of VBC and the archive format.
* In [Cranelift's context](https://github.com/bytecodealliance/wasmtime/blob/2984ebe33cde25d67ea118063785fd101690c13b/cranelift/codegen/src/context.rs#L134-L208)
  disabling optimizations still leaves graph and lowering work.
  [Fast register allocation](https://github.com/bytecodealliance/wasmtime/blob/2984ebe33cde25d67ea118063785fd101690c13b/cranelift/codegen/src/machinst/compile.rs#L27-L94)
  changes a single stage. [Winch](https://github.com/bytecodealliance/wasmtime/blob/2984ebe33cde25d67ea118063785fd101690c13b/winch/codegen/src/codegen/mod.rs#L395-L454)
  is a useful reference for validating before emitting. Use these design
  ideas independently. Keeping a generic backend fork would introduce a
  second IR, a dependency tree and ongoing porting work.
* The existing [LLVM path](../../crates/verum_compiler/src/pipeline/tier_constructors.rs)
  compiles a program. Calling its main function from a running VM would
  lose the live frame and risk repeating initialization. As an experimental
  control, let an optional host lower the same leaf to closed LLVM IR and
  use [MCJIT preparation](../../crates/verum_codegen/src/llvm/jit.rs).
  Keep code, execution engine and context alive together. Reject imports,
  TLS and external symbol resolution for these leaves. Compare the same
  operation graph, guards, invocations and poll interval. Treat LLVM ORC
  as a separate possible materializer. Neither LLVM nor Cranelift is
  required by the proposed portable tier.
* A prebuilt template backend is worth comparing only after counting
  instruction shapes, relocations and duplicate code bytes per host.
  Use target instructions directly. No authored C/C++ shim implements
  a guest operation.

## Two costs measured before selecting a backend

* On Apple arm64, changing the handler result to carry a boxed error
  retained an indirect result on the sampled move handler. A second
  experiment returned a tag and value directly with a separate error
  slot. Relative entry CPU changes on UHM, routes and outlines were
  +0.45%, +1.34%, −2.20% and +6.40%, −1.40%, −1.99% respectively.
  Two runs per VM per workload in ABBA or BAAB order, and concurrent
  build activity during the second experiment, limit the conclusion.
  There is insufficient evidence for changing the dispatch ABI (T6604).
* Counting the size of the ordinary VEX1 declarations without producing
  JSON tokens (T6436) reduced median decode and validation CPU by
  11.66 and 10.68 ms for routes and 7.11 and 14.63 ms for outlines.
  Each of the two series used eight runs per VM per small input, opposite
  starting orders, the same image bytes and checked output and step
  counts. This saving occurs before any guest code can become hot.

## Publication and tests

Require explicit host authorization. Compare the running host ABI and
features with the emitted code, independently of any AOT target. A
supported cross target does not authorize local execution. Keep Tier 0
on hosts without an allowed publication mechanism.

Use a dedicated code allocator with bounded resident and pending bytes.
Complete relocation and validation privately. Enforce the platform's
write/execute separation, instruction-cache synchronization and required
control-flow landing instructions before making an entry visible.
Never reuse permanently writable executable pages from FFI. Publish
immutable code only on complete success. A running invocation owns its
code until it returns, including during eviction. Cache capacity and
failed compilation attempts must both be bounded.

Compare all live registers, aliases, budget, PC, observable failures and
output to ordinary dispatch. Test first-round rejection, overflow in a
discarded intermediate, parallel swaps, changed image, stale generation,
missing permissions, publication failure, eviction during use, exceptions
and fuel immediately before, at and after a poll. Verify instruction
encodings against an independent assembler in tests. Count successful
native entries separately from attempts. Existing LLVM checks cannot
certify another emitter.

## Deployment and memory

The [ownership and loop experiments](vbc-ownership-and-loops.md) specify
which facts belong to a compiled body, which depend on a particular frame,
and how to check the two costs independently.

* **T6605, T6608.** Move project-local code and checked references into the
  project cache. Resolve library declarations and bodies from immutable,
  versioned runtime storage. Bind relocations to the owning archive,
  exact type witnesses, ABI and target. Validate every offset and
  initialization dependency before execution. Keep process addresses,
  caches and constructor state outside the shared image. Pin a matching
  set of runtime, source and tools across offline installs and upgrades.
  Measure the dependency closure of the installed host. Today the
  [CLI manifest](../../crates/verum_cli/Cargo.toml) still defaults to
  embedded AOT and Studio and requires the solver dependency.
* **T6369, T6652, T6876.** Retire storage at verified ownership
  boundaries. A source destructor and a storage release have different
  obligations. Neither allocation nor a budget poll may initiate a
  reachability scan. Use the read-only diagnostic to account for
  suspended frames, closures, aliases, pending cleanup, callbacks, host
  pins and side tables. A missing path from VM roots does not authorize
  release. Check register generations and epochs at the actual transfer.
  Measure boxed wide integers separately from heap objects.
* **T6609, T6610.** Move byte-span operations and proven collection
  operations through the intrinsic registry and both tier lowerings.
  Preserve key equality, custom hash witnesses, value copying, UTF-8
  boundaries and failure order. A textual method name cannot authorize
  an intrinsic.

## How to decide

For comparable invocations, break-even requires positive per-visit savings.
The minimum profitable count is the first integer strictly greater than
`(extra preparation + emission + publication) / (interpreter time per visit − native time per visit)`.
Measure the entire guard, execution and exit cost on each side. Include
engine loading, invalidation and eviction in the application result.
Do not extrapolate CPU percentages from opcode frequencies.

Measure cold, warm, edit and repeated runs with output checks on UHM,
route grouping, outline processing, both 96-module variants and a
polymorphic guard-miss control. Report process wall time, entry CPU,
preparation, code bytes, peak RSS and retained bytes separately.
Compare release CLI sizes with and without the optional component.
Keep the experiment disabled if one-shot execution, code size or bounded
memory regress without a demonstrated deployment benefit.
