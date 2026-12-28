# VBC register placement, call resolution and scalar execution

The [executable lowering decision record](vbc-executable-lowering.md)
compares fresh and cached execution, measures the cost of dropping derived
image facts and proposes a common representation for typed regions.

See [what scales with a VBC program](vbc-execution-scaling.md) for
controlled measurements of archive selection, strict image admission,
call targets and repeated execution.

The [initial measurements](vbc-execution-costs.md) separate repeated protocol
resolution from the cost of small calls. Each change below has a different
lifetime. The byte stream remains portable. Prepared state contains no
addresses into register storage or into a particular process's code.

| Lifetime | Work | When to discard it |
|---|---|---|
| Compilation | Choose register ranges and result destinations | A new compilation makes these choices again |
| Linked image in one interpreter | Prepare parameter layouts and remember successful protocol selections | Replacing or mutating the shared module invalidates its identity |
| Activation | Assign arguments and witnesses, validate access to packed elements | On return, throw, cancellation or unwinding |
| Dispatch | Consume a bounded run of scalar instructions | At its first guard failure or observable boundary |

## What survives strict image loading?

[InterpreterImage](../../crates/verum_vbc/src/interpreter/image.rs) keeps
the module private through admission. The reader resolves external
declarations once. The validator compares those declarations with the
selected slots, checks both fingerprints and walks the encoded bodies,
including bodies that the entry point never reaches. An unused import may
later receive an intrinsic wrapper. A duplicate or local id cannot become
an import through wrapper synthesis. Archive members can carry unresolved
imports to their linker. A subsequent validation of a public module
derives its own evidence from the current declarations.

During the instruction walk the interpreter collects lexical context ids
and named handlers separately. Each collection retains at most twice the
dynamic capacity before compaction. Sort and deduplicate each group,
allocate lexical slots first and assign the remaining names in ascending
order. Slots 0–31 belong to the runtime. A request beyond slot 255 fails.
Both tiers use the same module projection. An interpreter executing an
assembled module without a projection derives it on first use. Replacing
the module or editing it through copy-on-write invalidates the projection.

The [image tests](../../crates/verum_vbc/tests/interpreter/image.rs) cover
empty images, duplicate ids, wrapper preparation, capacity and edits.
The [binding tests](../../crates/verum_vbc/tests/decoded_callable_identity.rs)
check ambiguous names, mutated mappings and malformed unused functions.

### Which declarations belong in a linked interpreter cache?

Scripts and projects use the same [cache writer](../../crates/verum_vbc/src/serialize/cache.rs).
The input is the linked program after entry selection. Compiler imports,
archive members and native compilation use the full declarations. A script
cache image is private to replay. In particular, the compiler may distinguish
a transparent alias by looking for its inherent implementations.

| Record | Rule at publication |
|---|---|
| Bytecode, functions, type layouts, signatures, protocol witnesses and source locations | Keep executable and diagnostic evidence across the entire image, including uncalled functions |
| Inherent implementation | Keep the complete declaration if any structural operation has a candidate method with matching receiver type, name and both source offsets |
| Anonymous binding origin | Keep every corresponding anonymous implementation since it can be the only owner |
| Other inherent implementations | Check counts, carrier role, representation limits and pure-write evidence before omitting the source row |

The selection deliberately keeps ambiguous candidates. The strict validator
still decides whether a particular provider is legal. The writer retains the
method bodies in bytecode even when their source rows can be omitted.
See [projection checks](../../crates/verum_vbc/tests/interpreter_cache_projection.rs)
and [a replay with a structural provider](../../crates/verum_cli/tests/script_cache_validation.rs).

The [key](../../crates/verum_cli/src/script/cache.rs) includes schema,
wire version, host OS and architecture, compiler identity and version,
source bytes and the invocation's ordered inputs. Project membership,
manifest, language options and the stdlib build enter through the
[project front end](../../crates/verum_cli/src/commands/run/project_cache.rs).
Dependency freshness, declared lengths and payload integrity are checked at
lookup. These checks assume a locally controlled cache directory. An actor
able to replace both files can supply a new internally consistent pair.
All instructions and retained witnesses still go through strict admission.
A miss or rejection can lead to compilation only before execution begins.

After reading the strings, the [table reader](../../crates/verum_vbc/src/deserialize/tables.rs)
can overlap type and function decoding for a large linked image. Each
stream has its own cursor and resource limits. One process-wide permit
bounds additional readers. Small inputs, single-CPU hosts, a busy permit
and a failed thread start all use the serial path. A failed type read
cancels any remaining function rows and takes precedence over their error.
Both readers finish before the module is published or its cross-table
references are checked. [Boundary tests](../../crates/verum_vbc/tests/format/independent_tables.rs)
exercise concurrent readers, nested operands and truncated sections.

## What can an ordinary call reuse?

An ordinary [call site](../../crates/verum_vbc/src/interpreter/dispatch_table/handlers/direct_calls.rs)
remembers its decoded operands and resolved body after successful frame
entry. The lookup first indexes the caller, then a group of five byte
positions, the minimum width of a call. The saved caller, exact operand
position and enclosing byte limit must all match. Entries belong to a single
module allocation. The two index tables each hold at most 65,535 entries,
and the interpreter retains at most 8,192 reached sites. On exhaustion the
ordinary resolver continues to handle uncached sites.

Tracing still runs the resolver. Intrinsics and wrapper interceptions retain
their own dispatch rules. Every hit allocates a fresh activation, reads the
current argument values and differentiable origins, and checks the selected
frame's parameter convention before its first instruction. The instruction
counter advances in the dispatcher. [Regression tests](../../crates/verum_vbc/tests/interpreter/direct_calls.rs)
exercise recursion, changing operands, collisions, limits and module edits.

### Which type arguments can a generic call reuse?

At the same byte position, `CallG` can instantiate a different body signature
on each visit. Its separate 256-slot table compares the ordinary site key
and the caller's entire ordered list of concrete type IDs. An absent table
and an empty table are distinct. The fast path accepts at most two input
IDs and one or two concrete outputs. Other calls still resolve each
argument before frame entry, including all structured types.

A successful plan stores immutable output witnesses. Each activation owns
a share until it unwinds. Evicting a plan cannot invalidate a suspended
frame. Reset also releases witnesses held by interrupted frames and clears
any method arguments or receiver waiting for the next instruction.

## What belongs in the compiler?

[Register placement](../../crates/verum_vbc/src/codegen/direct_registers.rs)
relies on declaration evidence that a decoder cannot reconstruct from a
sequence of register numbers. A plain synchronous call can use the existing
argument range when those immutable, initialized integer bindings are
adjacent and in parameter order. Evaluating the complete argument list must
have emitted no instructions. Even a single later argument that mutates a
place can make an earlier snapshot necessary. References, aliases, pinned
places, captures in cells, conversions and reordering keep staging.

For a result, prove that the producer owns a temporary, the destination is
reserved and the copy has no incoming branch. A branch result or a new
binding can then be written directly. Do not erase a named owner's cleanup
or merge unrelated source locations. Source-mapped generation retains the
original stepping sequence. See the [generator and reload tests](../../crates/verum_vbc/tests/direct_registers.rs).

Changing emitted code may change logical instruction counts. For a **fixed**
image every engine must charge every logical instruction, including those
inside a scalar run. Compare limits and fault locations on identical images.

## Which call facts survive a return?

The [frame layout](../../crates/verum_vbc/src/interpreter/dispatch_table/conventions.rs)
is prepared on demand. Its dense part is indexed by the actual function
slot. Only functions with reference parameters need an auxiliary list.
Check the caller and callee conventions in the original rejection order.
At entry, combine the prepared parameter indices with the capture prefix
and actual frame length. The active witnesses, referent layout, signedness
and permissions still belong to this activation.

The [protocol cache](../../crates/verum_vbc/src/interpreter/bound_cache.rs)
has three distinct questions to answer.

1. Does a concrete, witness-free call already have a body with no output
   witnesses? The receiver ID, full selector and arity suffice for this case.
2. Is the *entire* closed application the same? Include the actual receiver,
   projected protocol, selector, arity and ordered method witnesses. A hit
   reconstructs fresh witnesses in the resolver's **output** order.
3. If those checks miss, is the declaring protocol known for this nominal
   step, selector and static/instance mode? This saves a declaration scan.
   The resolver still checks the actual implementation, substitutions,
   arity, alias precedence and ambiguity.

Each table has 256 slots, allocated on first use. A weak module reference
prevents address reuse without retaining the old module contents. Slot
selection is only a hint. Equality compares the whole stored key. The
[bounded application representation](../../crates/verum_vbc/src/interpreter/bound_cache/application.rs)
accepts concrete IDs and one level of nominal instantiation with up to two
concrete arguments. An absent protocol, a concrete protocol and an empty
instantiation are distinct. Nested, open or wider applications and output
witnesses outside this representation use the normal resolver. Only
successful applications enter these tables. See [collision and replacement tests](../../crates/verum_vbc/tests/interpreter/bound_cache.rs).

Two other lookups have narrower contracts.

- The [instance declaration lookup](../../crates/verum_vbc/src/interpreter/bound_cache/instance.rs)
  remembers whether the original selector and arity identify exactly one
  declaration in this image. A missing or ambiguous declaration keeps all
  other dispatch routes available. Numeric receiver checks run on each call.
- A [bound method prefix](../../crates/verum_vbc/src/interpreter/bound_cache/prefix.rs)
  can reuse a successful resolution of an adjacent `CallM` when its encoded
  receiver and optional protocol are closed. The lookup checks the caller,
  byte position, operand boundary and prefix kind. The current receiver
  still comes from its register. Dynamic objects, additional method
  witnesses, dereference retries and method profiling use the resolver.
  [Prefix tests](../../crates/verum_vbc/tests/interpreter/method_prefix.rs)
  check changing receivers, operand limits and open substitutions.

### What must be repeated for each witness?

The [substitution check](../../crates/verum_vbc/src/mono/substitution.rs)
validates the shape that will be produced, including lifted replacements.
It keeps the current item locally and defers only its siblings. Count that
item against the frontier budget before visiting any child. Otherwise a
malformed child can change the first error for an already oversized type.
The [frontier tests](../../crates/verum_vbc/tests/substitution_frontier.rs)
exercise this ordering, the shared output budget and simultaneous binding.

The runtime borrows the caller's witness table. A root lookup or a compact
list of up to eight arguments uses declaration order directly. Wider
composite substitutions index references to the arguments for the duration
of the operation. [Frame tests](../../crates/verum_vbc/tests/substitution_frame.rs)
compare these paths with owned substitutions, including sparse binder IDs,
partial applications, invalid extents and capture under nested binders.

The separate [free-parameter query](../../crates/verum_vbc/src/types.rs)
follows references, arrays, slices and single arguments directly. Wide
argument lists enter the work list in bulk. In a function, defer the
parameters together and visit the result immediately. A saved sibling
carries its own binder depth. Leaving a nested function or a dynamic
protocol must restore the enclosing depth. A projection can contain a
free variable in its qualifier even when all argument types are closed.
See the [scope tests](../../crates/verum_vbc/tests/generic_scope.rs).

## Where can execution advance?

The [scalar path](../../crates/verum_vbc/src/interpreter/dispatch_table/handlers/scalar_run.rs)
can start at a move, integer literal, or a typed copy or drop. It consumes at most eight consecutive
operations directly from the current frame's operand envelope. It shares
move, literal, inline arithmetic and slot retirement semantics with the
single-instruction handlers. Each guard must succeed before its instruction
can write. If a wide register, boxed operand, unsupported operation or
truncated operand interrupts the run, resume at the first unconsumed byte.
Previously committed operations must never run twice.

A short concrete type operand is already a usable execution descriptor inside
the pinned byte slice. Read its tag and ID within the current operand boundary.
The copy policy determines whether the value can pass through unchanged. For
Text this requires an inline value on this execution. Both paths publish the
destination through the same automatic differentiation hook. A zero work
budget, a wider encoding, a generic witness or a nontrivial owner leaves that
opcode to the ordinary handler. Slot retirement still updates generations.
Nothing from this decision survives a change of frame, module or operand.

The dispatcher has already charged the initial instruction. It charges
exactly the remaining completed operations and never advances through the
next cancellation or deadline poll. Near fuel exhaustion the ordinary path
handles the boundary. Tracing, individual instruction statistics, reference
diagnostics, pending yields and entry-depth returns also require individual
dispatch. The debugger keeps its own stepping loop. There is no mutable
bytecode, compiled trace, speculative branch or cache of raw pointers here.

Relevant controls cover [fallthrough and traps](../../crates/verum_vbc/tests/scalar_run.rs)
and [outer dispatch and cancellation](../../crates/verum_vbc/tests/scalar_entry.rs).

### When can two indexed field reads share work?

The [indexed read planner](../../crates/verum_vbc/src/interpreter/dispatch_table/handlers/scalar_run/indexed_reads.rs)
numbers register values within a straight-line region. Two projections must
use the same receiver binding, field and index computation. Reusing a
register after a write does not establish equality. Starting execution in
the middle also gives the region a different identity.

At every entry the VM resolves the current receiver, checks its lifetime
and borrows the actual list. It computes each distinct value once and
publishes the final state of all written registers. Both operands of the
consumer are still present. Any failed check leaves the region untouched
so the ordinary instruction reports the original error. A field scan has
its own bounded set of sites to keep unrelated misses from displacing
direct list plans. See the [differential cases](../../crates/verum_vbc/tests/interpreter/indexed_reads.rs).

### When can the interpreter elide a returned variant?

The [lifetime proof](../../crates/verum_vbc/src/interpreter/transient.rs)
starts from the selected producer and the caller's return PC. The
consumer must finish using the new value on every reachable successor.
A field projection, a store through an alias and an implicit observer
place different constraints on that proof.

When the entire transfer fits in one dispatch, a tag with zero fields
or a single inline integer can pass straight into the caller's registers.
The allocator checks an existing vacancy, charges the logical allocation
and retirement and advances the generation. It leaves the vacancy free.
The private address bits never become a published object. The normal
frame return still pops contexts and retires registers.

At a poll, a budget boundary, an observable operation or a page transition,
the interpreter constructs the object normally. A proven last use can
still retire it early. The [heap tests](../../crates/verum_vbc/tests/interpreter/heap_transient.rs)
check slot reuse and generation rollover. The [dispatch tests](../../crates/verum_vbc/tests/transient_variant.rs)
compare fuel boundaries, aliasing and exceptions against individual steps.
Heap accounting therefore measures logical work. Use independent allocation
counters to determine how many objects actually reached storage.

### What can be prepared once for a verified body?

The [entry planner](../../crates/verum_vbc/src/interpreter/dispatch_table/handlers/iteration.rs)
looks at the selected function after parameter validation. It recognizes two
fields of the same receiver, an ordered integer comparison and a conditional
branch. On fallthrough it can forward up to six additional reads, copies,
moves or literals. Preparation stops at the first unsupported boundary.
Call target selection and every subsequent write to a field remain with
the ordinary handlers. There is no dependency on a type or method name.

The plan stores register numbers, field indices, immediate values and wire
offsets. It belongs to one immutable module and one verified function ID.
The lazy table has 64 slots. A collision can forgo preparation. It cannot
select another function's plan. Admission of a different image clears the
table. The plan confers no authority to read memory.

Each execution borrows the live record and checks the two field slots again
before writing any destination. A register reference must point into an
earlier frame and have a live generation. A mutable interior, bridge, exported
backing slot or nested reference needs normal resolution. Aliasing the owner,
encountering a non-inline integer, entering a limited operand envelope or
approaching an observable boundary also keeps the original path. No borrowed
address outlives the reads. Successful execution charges the selected path,
writes all observable registers and resumes at the original successor PC.

The [receiver tests](../../crates/verum_vbc/tests/direct_field_access.rs)
change carriers at the same read site. The [region tests](../../crates/verum_vbc/tests/iteration_region.rs)
compare both branch directions with counted execution. The
[entry tests](../../crates/verum_vbc/tests/interpreter/iteration.rs)
also require successful entry and rejection after a change of authority.

## What can sibling modules share?

The interpreter's [project pipeline](../../crates/verum_compiler/src/pipeline/compile_orchestration.rs)
can prepare the compiler-inserted prelude once for siblings with a uniform
declaration prefix. The [seed](../../crates/verum_types/src/infer/core/sibling_prelude.rs)
is local to a single compilation with an embedded library. Capture it after
import checks and before checking the first function body. A user mount, a
nested module, non-function declarations or attributes disqualify the group.

Each reuse requires the same registration roots, module parent, metadata
identity, registry generation, method table, target and checker settings.
Only a clean prelude can be cloned. Keep bounds and import receipts with
the variables and declarations to which they belong. The destination keeps
its own module path and file, and checks every function body. Changing
one file cannot turn a previous success into evidence for the edited body.
The directory checker, entry parser and sibling checker share the same
[declaration checks](../../crates/verum_compiler/src/pipeline/cross_file.rs).
This matters even if a file is ineligible for prelude reuse. For example,
a layout attribute on a free function must name the offending file and
position, including inside an inline module. The
[project diagnostic test](../../crates/verum_compiler/tests/check_project_reports_body_errors.rs)
also requires a body error in the same project to survive.
The [invalidation tests](../../crates/verum_types/tests/sibling_prelude.rs)
exercise both hits and misses. Check the actual hit count with
`VERUM_TRACE_PHASES=1` on a fresh project run. A hit here says nothing
about reuse of previously compiled function bodies between processes.

### How much of a real project qualifies?

The [workload driver](../../scripts/ci/measure_interpreter_workloads.py)
records `stdlib_work.sibling_prelude` for each generated project. It checks
the denominator against the actual source set and reports eligibility,
capture and successful forks separately. A standalone script has no
siblings and reports `null`. The first producer cannot count as a hit.

```sh
python3 -B scripts/ci/measure_interpreter_workloads.py \
  --verum "$VERUM" --work-dir "$SCRATCH" --trace-stdlib-work \
  --channels 96 --modules 96 --stages 24 --samples 16384
```

On build 84 the project produced 95 hits in 96 siblings both before and
after a one-function edit. With the same operations grouped into one
sibling, it produced zero hits. Both partitions retained 9,804 of 18,517
functions in the first archive pruning pass. Yet the implementation
registration count went from 1,440 to 8,850 as the partition count grew.
The difference was 78 registrations per additional sibling in
`protocol.rs` and `send_sync.rs`. Registration counts do not assign CPU cost.

An isolated control constructed and dropped 95 protocol checkers per
sample, rotating the three cases across 18 rounds. Median process CPU
was 9.67 ms for fresh initialization, 3.27 ms for cloning a prepared
checker with a new identity and 0.01 ms for an empty checker. This used
the identical type library from builds 83 and 84 with build 83 support
libraries. Even eliminating all that constructor work would explain
only milliseconds of the multi-second project run. An empty checker
also loses 31 protocols and 78 implementations on a prelude miss.

The seven-file scientific project had zero hits in six siblings. Its
constants, type declarations and annotated proofs fall outside the shared
prefix rule. The rule applies to the group as a whole. Measure this case
with the phase trace on a private copy of the application. It has its own
implementations, so registration totals cannot be attributed solely to the
standard library. Trace variables disable project cache admission. Verify
the normal cached route separately, with tracing off.

## How to separate application execution from startup

Use a trusted project, a private home and an explicitly identified binary.
First verify the output and the two routes with `verum run --interp --timings .`
from that project. Expect `ProjectInterpreter` then `ProjectCachedVbc`.
Retain the LZ4 project payload, its metadata and an independent expected
stdout. Pin the payload BLAKE3 digest, compressed length and decoded length
from that run. A digest supplied by the same untrusted party as an image
does not establish its origin.

Pin one [measurement executable source](../../crates/verum_vbc/examples/measure_project_image.rs)
for all revisions. Keep the compiler, dependency graph, features,
optimization settings, input and invocation directory identical.
The following commands apply to revisions that register the example.

```sh
cargo build --locked --release -p verum_vbc --example measure_project_image \
  --no-default-features --features compression,table_dispatch
cargo test --locked -p verum_vbc --example measure_project_image \
  --no-default-features --features compression,table_dispatch
```

The first four historical revisions predate this example. For those
comparisons we compiled the same harness separately against each revision's
library, with one codegen unit for the harness and 32 for the library.

Run the resulting binary directly in the application directory. Supply
the digest as 64 hex digits and lengths in bytes.

```sh
"$BENCH" "$IMAGE" "$PAYLOAD_BLAKE3" "$VBC_LEN" "$DECODED_LEN" "$QUALIFIED_MAIN" \
  > "$OUT/observed" 2> "$OUT/measurements" &&
  cmp "$EXPECTED" "$OUT/observed"
```

The last stderr line gives load, constructor and entry durations plus
logical counts. Bound the process externally, since host I/O can block.
Keep the exit status, stdout digest, CPU, elapsed time, first output and
per-process peak RSS. Reverse the run order in the second round. A changed
answer, count on the same image, timeout or error invalidates a timing
comparison. This measures a validated image in isolation. It omits source
admission, cache selection and CLI preparation including synthesis of
intrinsic wrappers and the `resolve_protocol_dispatch` pass. Dynamic protocol
lookups during execution remain in the measurement. Use the
[cross-host workload](../../scripts/ci/compare_project_hosts.py) for full
process comparisons, including the one-file edit.

### Distinguishing CPU work from elapsed time

Use the same measurement executable source for each side of a comparison.
Pair `load_ns`, `ctors_ns` and `execution_ns` with `load_cpu_ns`,
`ctors_cpu_ns` and `execution_cpu_ns`, respectively. CPU readings cover the
whole process between phase boundaries. An unavailable or decreasing clock
produces JSON `null`. A measured zero is possible for a short phase. The
process totals also include startup and teardown outside these boundaries.

Keep the individual observations, including slow runs. Repeat the two
builds in opposite orders on the same payload, then repeat each build
against itself if the signs disagree. For a serial workload, compare the
change in elapsed time with the change in CPU time and the remaining
interval. The latter can include waiting for scheduling, I/O and faults.
Use an independent scheduler trace or runnable-time counter to distinguish
them. On a parallel workload, CPU times add across threads and can exceed
elapsed time. Do not interpret their difference as a wait measurement.

The five entries under `load_phases` partition the same load interval, each
with `elapsed_ns` and `cpu_ns`. `read_and_verify` includes opening the image,
the length checks, BLAKE3 and the LZ4 prefix check. `decompress` covers the
LZ4 expansion. `decode_and_validate` checks the interpreter cache schema,
deserializes the module and releases the temporary buffers. A general VBC
file with valid compression and digest fails the cache check.
`prepare_dispatch` synthesizes import wrappers and resolves protocol
dispatch before either arm selects the entry. Earlier four-phase measurements
omitted this work and must be kept separate. `entry_and_vm` includes the
optional discard of derived facts, selects the entry point
and constructs the interpreter. Compare sums within a single run before
aggregating. Missing CPU measurements remain null. No reporting or
serialization runs between these boundaries.

## Measurements on fixed images

Apple Silicon, 2026-12-26. Each entry is the mean of two processes, run
in increasing and then decreasing revision order. Values are process CPU
seconds. The same compiler, library dependencies, optimization level 3,
32 codegen units and abort-on-panic settings were used for all five VM
variants. Code generation was excluded from these harness builds. Both
images predate the register-placement change. All 20 runs reproduced the
respective reference stdout byte for byte.

| Cumulative VM change | 97-file calibration | 7-file scientific application |
|---|---:|---:|
| Baseline `f5faae343` | 10.390 | 80.988 |
| Frame layouts `899800b79` | 9.066 | 81.001 |
| Declaring owner `6bad4b05f` | 8.918 | 58.102 |
| Scalar groups `bfbea9f29` | 7.623 | 56.765 |
| Closed applications `e0360d2ad` | 7.474 | 45.014 |

Including constructors, the respective instruction counts stayed at
570,104,974 and 678,989,075. The scientific workload ran 10,000 states.
Its source is private. It was compared against its own baseline output,
without an independent validation of the scientific model. The calibration
uses 96 channels, 24 stages and 16,384 inputs.

Other builds were running. On the scientific application, mean elapsed
time fell from 115.16 to 89.72 seconds while time to the first output
rose from 0.47 to 1.07 seconds. Mean peak RSS stayed within 1 MiB of
baseline for both workloads. Small differences and first-output latency
need more samples on an idle host. Use end-to-end runs with a fresh user
cache to assess source admission and changes in emitted code.

### What work disappeared?

Separate instrumented runs counted visits inside the entry function
and its callees. Their timings are excluded. For each run the logical
count equals dispatcher iterations plus grouped operations minus group
entries. A separate decoder also checked the calibration's executed
opcode counts against the input recurrence and branch targets.

| Calibration | Logical instructions | Dispatch iterations | Mov | DropTyped |
|---|---:|---:|---:|---:|
| Baseline | 570,104,846 | 570,104,846 | 195,035,139 | 75,513,859 |
| New VM, original image | 570,104,846 | 311,519,574 | 195,035,139 | 75,513,859 |
| New VM, register placement enabled | 381,361,166 | 252,787,310 | 6,291,459 | 75,513,859 |

The number of direct calls stayed at 39,321,600. The placement change
removed 188,743,680 moves, many already grouped by the new VM. The
reductions in instructions and dispatch iterations are not additive.

As a control, inline every stage in the source for 16 channels, eight
stages and 32,768 inputs. Compare the script's entry body with the body
from the one-file project used for counting. In each version the two
bodies were byte-identical. Their full images differ. Register placement
reduced the frame from 807 to 295 registers and the body from 10,436 to
7,346 bytes. With zero calls in the entry, the logical count changed from
50,513,198 to 42,124,590. The entire difference is 8,388,608 fewer moves.
Both VMs on both project images returned the same output as each CLI
invocation of the source, `469742`.

On the unchanged scientific image, 10,562,699 requests reached the
protocol resolver before caching. Afterward, one full resolution inspected
33 implementation rows and eight candidate bodies. The other 10,562,698
requests hit the closed-application cache. Originally those inspections
totaled 348,569,067 rows and 84,501,592 bodies. The hit ratio reflects a
particularly repetitive workload. It does not predict hit rates on open
or deeply instantiated types.

### Dispatcher alternatives

An experimental arm64 build derived a direct match from the table's
229 explicit and 27 default opcode entries. Disassembly confirmed that
the ordinary dispatcher used direct handler calls. The test executable
grew by 15,696 bytes. On the images from build 82, mean CPU time for the table
and match was respectively 6.342 and 6.300 seconds on calibration,
43.413 and 43.650 seconds on the scientific application. Two samples
per variant give no basis to replace the table.

A shared narrow-operand decoder also passed the boundary tests but
increased calibration CPU from 7.818 to 8.020 seconds on the image from
build 81 (six samples each) and from 6.087 to 6.273 seconds on the image
from build 82 (four samples each). Neither experiment is enabled in the runtime.

The scalar loop already retires trivial typed slots inside a group.
Allowing a group to *start* on `Extended/DropTyped` reduced calibration
CPU from 7.440 to 7.138 seconds on the image from build 81 and from 6.161 to
5.852 on the image from build 83. On the scientific workload, CPU increased
from 42.825 to 44.527 and from 43.255 to 44.538 seconds respectively.
Each pair ran twice, in opposite orders. Outputs and logical counts
matched across engines on each fixed image. This variant was rejected.
Trivial destruction still requires
clearing the value and advancing the physical slot's generation.

## Compiler and process measurements

The [project comparison](../../scripts/ci/compare_project_hosts.py)
uses 96 modules plus an entry file. Each process must print `332542`
before the one-function edit and `348926` after it. Compare CPU time
within each series. The first process has an empty application cache.
The second column of timings is the median of three new processes.
Each edit and its following launch are single observations. The OS page
cache was warm. Separate versions were measured under different system
loads, so small changes in the figures are inconclusive.

On the intermediate build with scalar windows, three separately traced
runs spent 22.120, 20.411 and 21.166 seconds of elapsed time in the outer
`phase_type_check`. In the build at `b072f811c` the three times were
3.231, 2.986 and 2.681 seconds. All three runs reused a single prefix in
95 of 96 sibling modules. These elapsed times already include the work
reported by the inner type-check timer. Keep them separate from CPU
measurements with tracing off.

The table gives process CPU seconds on macOS arm64. These are local
runtime-only release builds with the full default precompiled library.
The rows correspond to builds 81 through 84 in order.
The first four timings are from the generated cross-host calibration.
The last two are single observations on the scientific application.

| Snapshot | First | Repeat | Edit | Repeat edit | Scientific first | Scientific repeat | CLI bytes after stripping |
|---|---:|---:|---:|---:|---:|---:|---:|
| Baseline | 33.546 | 8.965 | 31.984 | 8.993 | 85.298 | 79.985 | 148,079,424 |
| Intermediate scalar windows and register placement | 30.896 | 5.981 | 29.914 | 6.295 | 62.066 | 56.407 | 148,359,184 |
| Full call keys and prelude sharing | 11.139 | 5.592 | 11.379 | 5.725 | 47.154 | 42.758 | 148,376,128 |
| Sibling attribute checks at `14c895bcd` | 11.266 | 5.783 | 11.537 | 6.133 | 49.197 | 44.803 | 148,376,432 |

From the first to the last snapshot, elapsed seconds on the first and
repeated runs went from 41.19 and 11.94 to 16.81 and 7.21 for calibration,
and from 153.83 and 162.10 to 66.73 and 53.96 for the scientific project.
Peak RSS on first use rose from 1,462 to 1,542.5 MiB and from 2,036 to
2,097 MiB respectively. Repeat RSS was about 269 and 1,007 MiB on the
last snapshot. Rechecking the source after an edit remains expensive.

On that last calibration, the repeat medians for Python 3.12.8, Node
24.13.0, Node with `--jitless`, Bun 1.4.4 and Deno 2.9.8 were 1.843,
0.380, 0.862, 0.473 and 0.298 CPU seconds respectively. Each host runs
the same recurrence in its own language. Only Verum reports the compiler
and cache route. The scientific application was run only in Verum.

The three repository scripts show why the project results cannot be
generalized to all startup costs. With an empty application cache,
`raw_decode.vr` took 9.006 CPU seconds in build 81 and 9.234 in build 84
(one run each). Its median of three cached runs fell from 0.911 to 0.874
seconds. The corresponding cached medians for `290_interp_interpreter.vr`
were 0.339 and 0.332 seconds, and for `term_compose_demo.vr`, 0.493 and 0.467.

The measurements predate the follow-up unifying declaration diagnostics
for directory checks. The measured release rejected all eight malformed
layout-attribute runs, but six lacked a source location at the CLI.
After the change at `e804d0cac`, a separate development build reported the
expected path, line and column in all eight runs and four directory checks.
The [CLI regression](../../crates/verum_cli/tests/project_diagnostic_parity.rs)
covers both commands. Release validation on other targets remains open.
