# A small native tier for verified VBC

## Execution in the current VM

For [project runs](../../crates/verum_cli/src/commands/run.rs) at Tier 0,
the [compiler](../../crates/verum_compiler/src/pipeline/interpreter.rs)
lowers checked source to VBC, [derives typed facts](../../crates/verum_compiler/src/pipeline/vbc_codegen.rs)
and calls `InterpreterImage::from_linked`.
A cache hit uses `InterpreterImage::decode_cache`. Both paths prepare
dispatch and [instantiate the VM](../../crates/verum_compiler/src/pipeline/execution.rs)
before constructors and the entry call. The [image](../../crates/verum_vbc/src/interpreter/image.rs)
records the verified function range before dispatch adds wrappers.

* Ordinary Tier 0 includes scalar and loop plans. The optional
  [`portable_loops` executor](../../crates/verum_vbc/src/interpreter/dispatch_table/portable/mod.rs)
  interprets verified multi-block loops without allocating executable
  memory. A new backedge site can request discovery when the ordinary
  loop plan is missing or skips an arm. With a native cache, the portable
  executor waits until native verification or publication has declined
  both the function and its loops. A guard failure, a retry at a shallower
  call depth or a temporary lack of fuel leaves native priority intact.
* The [baseline JIT](../../crates/verum_vbc/src/jit/mod.rs) is off by
  default. Set `VERUM_BASELINE_JIT=1` before launch or select
  `JitPolicy::AllowNative` in `InterpreterConfig`. A value in
  [`CompilerOptions::baseline_jit_policy`](../../crates/verum_compiler/src/options.rs)
  overrides the process default for that session, including explicit
  denial. Instruction-counted tests default to disabled. Instantiation also
  requires a nonempty verified range and typed facts to install the
  cache. The [allocator](../../crates/verum_vbc/src/jit/exec_mem.rs)
  must be able to publish executable pages on the
  [host backend](../../crates/verum_vbc/src/jit/backend.rs).
* [Dispatch](../../crates/verum_vbc/src/interpreter/dispatch_table/mod.rs)
  can try native code at PC zero after validating the frame. An unmetered
  [direct call](../../crates/verum_vbc/src/interpreter/dispatch_table/handlers/calls.rs)
  can bypass the callee frame for eligible scalars and checked views.
  Ordinary calls and resolved methods share the admission check. Tracing,
  recording CBGR diagnostics and exact metering require normal dispatch.
  Only a rejected whole-function slot permits on-stack replacement (OSR)
  at a verified loop header. OSR restores the written registers and
  resumes Tier 0 at the exit PC. If a site fails verification or code
  publication, the VM can still execute the original VBC.
* An unmetered `Ref` can enter a [group of read-only calls](../../crates/verum_vbc/src/jit/borrowed_run.rs).
  The [image-local plan](../../crates/verum_vbc/src/jit/borrowed_calls.rs)
  follows register flow through moves and positional calls. A contiguous
  group produces two to sixteen independent scalar results from the same
  immutable record. Each child needs verification and an observed direct
  target. The VM checks the current loan, live storage, native cells
  and nested frame limits on each entry. Readers share checked views and fuel. The native caller
  keeps all results private until the last reader succeeds. On a guard
  failure, side exit or integer that needs boxing, dispatch runs the
  original, already charged `Ref`. No guest write has been published.
  With a sealed local list in the caller, the group must prove its
  receiver and every destination disjoint from every protected slot.
  No suspended loan or pending publication may be crossed. A list
  field that needs a second register lookup also forces normal dispatch.
* Two neighbouring sites in the reader plan can use the same receiver
  register and record layout with intervening instructions. A single
  reader at such a boundary can reuse its compiled entry with the
  ordinary scalar return ABI. Truncating a group after a child fails
  verification cannot create a single-reader entry.
* A [checked scalar branch](../../crates/verum_vbc/src/interpreter/dispatch_table/handlers/scalar_run/indexed_reads/graph/readers.rs)
  can connect a committed group of two to fifteen readers to one more
  reader. The branch may read only surviving scalar results of the group.
  The successor must use the same receiver and pass a fresh check of
  its destination slots and views. If admission fails, the published
  results remain visible and dispatch resumes at the unpaid instruction.
  This path stops after the successor, even if the successor has its own
  outgoing branch. Independently linked single readers can form longer
  chains within the same sixteen-reader limit.
* Dispatch executes other gaps normally. A group can prepare the loan
  and argument move of an ordinary call, leaving the call itself unpaid.
  A subsequent reader checks the current binding again, so replacing a
  receiver across that call takes effect.

The dispatch loop uses one byte-indexed table to select candidate
scalar runs, OSR headers and reader groups. A `Len` can try both OSR
and a scalar indexed run. Only a completed structural scan can rule
out all reader groups in a function. This negative result is local to
the pinned module and archive links. A cold child or a failed loan
check leaves other sites eligible.

For a successful group, `live_frame_exits().returned` increases by one.
`borrowed_sequence_exits()` counts these returns and
`borrowed_sequence_calls()` counts the guest calls they completed.
With `dispatch_samples`, subtract clean OSR exits and successful groups
from the total to get whole-function returns. The `function_exit_breakdown()`
projection splits that figure into ordinary frame and direct-call returns
(`ordinary.returned`), individual readers outside paired entries (`readers`),
and each published half of a pair (`pair_first`, `pair_second`). An early
exit after publishing only the first result contributes only to `pair_first`.
The projection returns `None` for saturated or inconsistent totals.
`native_window_returns().total()` counts physical returns from outer JIT
entries, including discarded attempts. A pair returns once even when it
publishes both results. Nested native calls and callbacks stay inside the
outer entry. With `heap_census` also enabled, `jit_direct_return` identifies
a direct call at its call opcode.
`jit_reader_return` identifies a single reader at its initial `Ref` PC
and names the actual callee. This counts as one whole-function return
and leaves both group counters unchanged. `jit_shared_readers` uses the
first `Ref` PC of the group.
`jit_frame_return` records the parent and its continuation PC for a
physical child frame. Decode the original call and the moves from its
borrow to compare sites across entry paths. A root return is tagged
`jit_root_return` at entry PC zero.
Check for lost samples and unassigned exits before attributing totals.
Use a separate build without either diagnostic feature for timings.

The [VBC crate defaults](../../crates/verum_vbc/Cargo.toml) include
`mlir-jit` and omit `portable_loops`. The [default CLI](../../crates/verum_cli/Cargo.toml)
enables `mlir-jit` through `embedded-aot` and the compiler's `aot` feature.
The feature serves [tensor kernels](../../crates/verum_vbc/src/interpreter/kernel/mod.rs)
independently of the baseline policy. The compiler’s [LLVM JIT](../../crates/verum_compiler/src/pipeline/tier_constructors.rs)
and [MLIR JIT](../../crates/verum_compiler/src/pipeline/mlir.rs) run program
entry points separately. Project Tier 1 builds and runs an AOT binary.
The [REPL](../../crates/verum_compiler/src/repl.rs) admits each cell through
the same checked image and session policy. Cancellation applies before and
after constructors, as well as during dispatch. Native entries belong to
that cell's immutable image.

The cache binds each function slot to the exact immutable module instance
and metering mode. A cached [body rejection](../../crates/verum_vbc/tests/interpreter/jit_body_admission.rs)
skips whole-function entry on direct calls and after frame validation.
A compilation depth limit permits a retry from a shallower caller.
Only published loop groups occupy the separate dense list.
Changing metering mode clears the slots and published loop groups before
releasing the executable arena.
Revoking native permission on a live VM stops native entry and retains
the previous counters for inspection.

After checking the bytecode digest and parameter arity, the verifier can
retain a [loop candidate](../../crates/verum_vbc/tests/jit_osr_live_out.rs)
even if it rejects the body before reaching a backedge. A complete scan
without a backedge rules out OSR. Each published loop requires its own
verified header. If emission fails for a loop, the cache continues with
the remaining verified loops.

The [code arena](../../crates/verum_vbc/src/jit/exec_mem.rs) publishes a group
of individual loops and any verified chains in one operation. It copies
the entries directly into the new span at 16-byte boundaries. If the host
refuses that group, the cache can try the individual loops together once.
A failed span is retired, including any pages whose protection may have
changed. Only successful publications contribute to the code byte count.

Apple Silicon uses a thread-local write window. Hosts with page-level
protection changes seal fresh whole pages for each publication and
never reopen pages holding earlier entries. Independent small entries
can therefore cost one page each. For example, 256 separate publications
of sub-page functions can occupy 1 MiB with 4 KiB pages. Entries in a
[batch](../../crates/verum_vbc/tests/interpreter/jit_publication.rs) share
pages, including the last one. The mapped byte counter covers complete
slabs, including retired spans in slabs that remain live.

Instruction limits, deadline or cancellation polling and a counter near
overflow require frame dispatch for metering. Folding a constant getter
preserves the original call's [guest stack and step costs](../../crates/verum_vbc/tests/jit_stack_depth.rs)
even inside an OSR loop.

### Native handoff and recovery

Each native activation has a bounded register window. The verifier
classifies each parameter as a scalar or a view. At entry the VM validates
the views and writes scalar arguments directly into the initialized
prefix of the window. The same native calling convention serves direct
calls, existing frames and loop entries. Exits borrow that window until
the live registers have been restored. The explicit region execution API
returns an owned snapshot to callers that outlive the activation.

For [indexed views](../../crates/verum_vbc/tests/interpreter/sete_extent.rs),
each entry resolves the receiver's loan and live owner before selecting
the layout. An `ARRAY` stores values inline. A `LIST` requires a valid
descriptor and a separate check of any backing allocation. A `List` parameter
accepts only the descriptor layout. An array accepts either layout with
the required extent. Writes require permission from each owner and
exclude outstanding projections on the container or its backing.

[Array lifetime checks](../../crates/verum_vbc/tests/array_owner_observations.rs)
track both operands of supported unary math, including on cold paths.
A verified positional call can remain unvisited. The actual borrow or
return still requires an observed handoff. For confined arrays, release
at proven ownership boundaries prevents accumulation over repeated calls
without tracing garbage collection. Absence from the root set never
authorizes release.

A guard that declines before entry leaves the instruction to Tier 0.
A read-only direct call can restart after a speculative exit. A direct
call with a writable view must resume from the recorded bytecode offset
using the slot map for that offset. If converting a completed result to
a VM value fails, the VM propagates the error. Restarting such a method
could repeat a write that the caller can already observe.

The VM bounds each native segment including nested calls. Near the end
of the instruction counter's range it reserves the remaining representable
steps even when no user limit is configured. The tests cover
[method writes and resumption](../../crates/verum_vbc/tests/jit_method_policy.rs),
[argument windows](../../crates/verum_vbc/tests/jit_call_parity.rs) and
[the final representable step](../../crates/verum_vbc/tests/jit_retired_steps.rs).

For a nested native `Call`, the [verifier](../../crates/verum_vbc/src/jit/verify.rs)
maps each child view to a caller slot, checking element types, field
origins and fixed extents. The VM checks the live owners, generations,
backing allocations and current lengths at entry. Both emitters use the
[same rule](../../crates/verum_vbc/src/jit/backend.rs) to pass a slice of
that table to a linked reader. The mapped slots must be consecutive, in
order and read-only on both sides. Gaps, duplicates, permutations or a
writable source require a separate table. The direct link excludes children
with writable views or runtime bridge operations.

Each nested reader can pass a smaller slice until it returns. Frame
limits and fuel accounting still include every call. If a child exhausts
its fuel, the caller reports its own `Call` as the resume point. Earlier
writes remain intact. The [view tests](../../crates/verum_vbc/tests/interpreter/jit_view_window.rs)
check all three calling conventions during emission and exercise nested
calls, remapping and changing lengths on the host.

### Sharing facts inside a native basic block

Both machine code emitters use [BlockFacts](../../crates/verum_vbc/src/jit/block_facts.rs)
while compiling a block. It owns local value numbers, integer expression
results, checked indices and available field and element values. The four
tables have fixed capacities. Eviction costs a missed optimization.
The generated code performs no table lookup. Each emitter still chooses
physical registers, implements guards and decides where a real call or a
control-flow join ends a straight-line sequence.

The lifetime of a successful bounds check differs from that of a load.
A fixed extent can establish the same index bound for another view of
equal fixed length. Two dynamic lengths require separate checks.
Reading a value from a register always requires the same view, index
value and element representation. Reusing a register invalidates the
facts for its bank. A block reset discards the checks and the contents
together before value numbers can be reused.

A successful numeric `SetE` establishes the contents of one element.
The emitter first guards and performs the actual store. Both `SetE` and
`SetF` then discard all previous view reads because the storage may
overlap. If the unboxed source is still in a tracked register, `SetE`
records that register for a subsequent `GetE`. A scratch register used
to pack an integer cannot supply the unboxed result. If the index
changes and the subsequent read fails, Tier 0 resumes at the read with
the original store already visible. The [table tests](../../crates/verum_vbc/tests/interpreter/jit_block_facts.rs)
and [emitter tests](../../crates/verum_vbc/tests/interpreter/jit_sete_forward.rs)
cover invalidation, branches that bypass the store and the exact failure
after an index change. Entry still requires a live owner and write access.

### Index ranges across native blocks

The [range analysis](../../crates/verum_vbc/src/jit/index_ranges.rs) runs
on the final verified control flow before register allocation. Both emitters
consume its result at the instruction that reads or writes an element.
For example, if every incoming edge preserves `0 <= i < 4`, the index
`3*i+1` fits an array of length 11. Length 10 still needs the check at
the access, after any earlier stores. A strict comparison against a
dynamic `Len` establishes an upper bound for that view. Its lower bound
needs independent evidence. Physical register contents remain local to
each block.

The entry state admits every integer, including on mid-loop entry.
Joins retain facts common to all incoming paths. Expanding endpoints
widen at backedges. Possible arithmetic wrap loses the affected result.
The analysis saves at most 8,192 register facts at branch targets and
requires a stable pass within eight scans. Either limit discards the
entire result. Calls and runtime operations retain their ordinary checks.
This pass never removes element representation, ownership or write
checks. Explicit view callers must supply the verified extents and keep
the backing storage live for the duration of the call.

For the general native entry, both targets build a
[NativePlan](../../crates/verum_vbc/src/jit/backend.rs) from the final
region and the target's register and conversion constraints. The loop
allocator uses the same index proof as the emitter. A proven access still
needs a data pointer. It contributes no demand for a length register.
Another access with an unknown bound or a dynamic `Len` in the loop can
still require that register.

Two adjacent cold exits can share recovery code when the VBC PC, status
and full writeback state agree. The state includes any child frame that
must be released. The two branches keep their original positions. Their
live fuel and instruction counters reach the shared exit unchanged. A
different status changes how much work the exit charges, even at the
same PC. Recovery code belongs to one native body and one metering mode.

The [control-flow tests](../../crates/verum_vbc/tests/interpreter/jit_index_ranges.rs)
check both native encodings, the order of writes and the exact stop at
an instruction limit. The [interval tests](../../crates/verum_vbc/tests/interpreter/jit_index_boundaries.rs)
use wider arithmetic to check signed endpoints and overflow.

### Sharing a receiver across calls and loops

A [group of read-only calls](../../crates/verum_vbc/src/jit/borrowed_run.rs)
uses the largest native register prefix of its members, including inlined
temporaries. Deferred results start immediately after that prefix. A single
call uses the ordinary result pointer. Admission still reserves the full
guest frame depth and register capacity. The cache links static layouts
once both entries belong to the same caller in the active image. The
[planner](../../crates/verum_vbc/src/jit/borrowed_calls.rs) keeps an
unconfirmed loan in constant space. It commits the source offsets of the
loan and forwarding moves only when a valid call consumes them. A long
accepted prefix may require a second pass over its interior moves. These
intervals are disjoint. A rejected prefix leaves no capacity in the plan.
Changing metering mode releases the entire caller table, including cached
rejections. [Lifetime tests](../../crates/verum_vbc/tests/interpreter/jit_borrowed_lifetime.rs)
cover both discarded moves and retained source offsets.

The [ARM64 pair](../../crates/verum_vbc/src/jit/borrowed_run/pair.rs)
validates the current receiver, frame capacity and write permissions
before entering either reader. It checks the first reader, the scalar
edge and the second reader against every protected slot. These checks
hold through the second publication only while the receiver is unchanged,
both readers are read-only, and the edge cannot call guest code, replace a
frame or mutate the heap. A new field is resolved only on the taken path.
The admission expires on return to dispatch. No owner address is cached.

The pair uses the maximum backedge count to check that the second
reader fits. After committing the first result and the scalar edge it
checks the actual PC, remaining allowance and exact charge against that
ceiling. Only executed steps are charged. If the second result cannot be
published, the VM resumes at the unpaid reference instruction. Tests
cover [sealed slots and actual loop charges](../../crates/verum_vbc/tests/interpreter/jit_borrowed_fallback.rs).

The [loop verifier](../../crates/verum_vbc/src/jit/verify/guarded_join.rs)
can join two independently verified loops over the same read-only array
views across one forward conditional. The fallthrough arm remains in the
interpreter. Its first bytecode offset is a side exit. A taken branch
continues into the second loop with the same fuel and register window.
The shorter entry stays available when a new scalar input, owner check
or budget rules out the longer path. Tests cover [both branches, register
bounds and backedge accounting](../../crates/verum_vbc/tests/interpreter/jit_osr_guarded_join.rs).

After code generation the cache binds both exits to intervals in the
same immutable register write table. The branch to the second loop can
finish with a clean return. The fallthrough still resumes dispatch at
its own PC. Only the table offsets survive between invocations. Each
entry validates the current owners and restores values from its own
register window. If the prefix retires a slot, installation rejects any
later row that writes that slot or reads it as an alias source. Earlier
guards, runtime errors and fuel exhaustion use the original PC map.
The [resume tests](../../crates/verum_vbc/tests/interpreter/jit_osr_resumes.rs)
exercise these cases with the bound rows removed from the map.

### Re-entering the VM after a stop

An explicit host call can start while an older register window is still
observable. Its final return goes directly to the host. The destination
is a private register number outside the VBC encoding. This also works
after a tail transfer. Returning leaves the older PC and registers alone,
including any intentional writes through references to those registers.
When an older handler or exception packet is live, the call is synchronous.
Its failure unwinds only its own frames, preserves the charge for instructions
already executed and restores the older exception context for resumption.

A completed unhandled throw leaves its frame observable. A fresh host call
can retire a returned fixed array above this frame if the producer and
consumer are both strictly newer, their register slots are unborrowed and
the ordinary ownership proof covers both the binding and the temporary.
The recorded boundary identifies the frame by depth, function, PC, register
extent, generation and epoch. Nested callbacks park this permission. A
budget stop cannot create it. Reset invalidates it even for the same module.
No scan or collection of older objects is involved.

The regression cases in `interrupted_prefix`, `host_reentry` and
`jit_returned_extent` check the stopped frame, aliasing and heap lifetime
on subsequent calls. Keeping two allocations per *failed* call is observable
in these cases. Successful calls must release their own proven pairs without
altering either allocation from the earlier failure.

### Measuring native execution

Run the same CLI and standard library with both baseline policies using
the [qualification driver](../../scripts/ci/qualify_vbc_performance.py).
Each policy receives its own empty home directory. The driver alternates
the launch order and checks fresh and cached routes, including an edit
and a repeat of the edited program for the multi-module cases.

```sh
python3 -B scripts/ci/qualify_vbc_performance.py run --mode verum-jit \
  --verum "$VERUM_BIN" --uhm-dir "$UHM_DIR" --work-dir "$WORK" \
  --out "$WORK/paired.json" --repeats 6
python3 -B scripts/ci/qualify_vbc_performance.py verify "$WORK/paired.json"
```

The paired ratio divides the Tier 0 duration by the duration with
native compilation permitted. A ratio above one indicates a shorter
run with permission enabled. The process comparison records the
requested policy. A CLI with the timings observer also emits a single
`Baseline JIT` JSON line on stderr after VM execution. The driver records
it as `observed_jit`. If any sample includes this observation, the paired
panel requires consistent observations for every sample. A panel from an
older binary without observations measures the policy only.

To compare the native-permitted policy directly with Bun, use two
distinct executables. This mode requires the timings observer on every
Verum launch, including the startup control.

```sh
python3 -B scripts/ci/qualify_vbc_performance.py run --mode verum-jit-vs-bun \
  --verum "$VERUM_BIN" --bun "$BUN_BIN" --uhm-dir "$UHM_DIR" --work-dir "$WORK" \
  --out "$WORK/jit-bun.json" --repeats 6
python3 -B scripts/ci/qualify_vbc_performance.py verify "$WORK/jit-bun.json"
```

Here the numerator is Verum. A paired repeat ratio below one means
a shorter Verum duration. Check wall time and CPU intervals separately.
The `jit_by_phase` counts distinguish returns, deoptimizations and runs
without native exits. In particular, a faster `no_cache` sample measures
startup or interpretation. Both programs receive the same input bytes
for routes and outlines. The bundle retains both M1 outputs so that
`verify` can recheck all 31 finite values and the exact Verum digest.
The verifier checks consistency of the recorded inputs and executable
digests. Pin binaries and fixtures independently for a release decision.

Embedders can opt into the same snapshot via
[`Session::set_jit_reporting`](../../crates/verum_compiler/src/session.rs)
and consume it once using `take_jit_report`. An execution error after
entry gives `run_ok=false`. A failure before admission clears any old
report. A snapshot covers the invocation, including constructors.

Cache presence and code bytes show preparation only. In a live VM,
use `state.baseline_jit()` to read `JitCache::live_frame_exits()` before
and after the invocation.
`returned` includes successful direct calls, function returns and clean
OSR exits. `deoptimized` includes native entry guards that retired no
steps. With `dispatch_samples`, [OSR counters](../../crates/verum_vbc/src/jit/osr_samples.rs)
separate clean exits, deoptimizations and entry guards by function and
PC, with an unattributed remainder. For [logical step checks](../../crates/verum_vbc/tests/jit_retired_steps.rs)
set a nonzero `max_instructions` to meter frame and loop execution.
Unmetered fuel counts backedges. Enabling `count_instructions` disables
these native paths.
For a group of readers, one completed native invocation contributes one
return. To reconstruct the logical count, subtract completed groups from
the return count and add the number of calls in those groups. Report
side exits separately. For a conditional loop join, a skipped arm can
add a side exit even as the total number of exits falls.

## Original experiment and measurements (T6607)

The following design criteria and measurements describe the initial
experiment. Its loop counts predate the native execution paths above.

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
