# Decision record for lowering VBC to executable regions

The reference dispatch loop remains the semantic oracle. The migration
below has a working subset. The following boundaries describe which
proofs the current interpreter consumes and where it still needs dispatch.

See the [native tier decision](vbc-baseline-execution.md) for the proposed
region interface, deployment boundaries and measurement criteria.
The [execution boundary audit](vbc-execution-boundaries.md) separates
import admission, loop dispatch, storage and scalar publication costs.

## Implemented boundaries

* [Admission](../../crates/verum_vbc/src/interpreter/image.rs) (T6533).
  A linked module passes version, declaration and executable validation.
  For each retained structured body, relocate its branches, encode it
  into reusable scratch storage and compare every byte with its own
  range. Discard the redundant view. Cache replay still checks its wire
  schema separately. Both producers now grant the same kind of execution
  evidence only for the original function range. Synthetic wrappers get
  context slots but no inherited evidence. A failed entry or constructor
  leaves no candidate for publication. An arbitrary embedded module gets
  no such evidence.
* [Library loading](../../crates/verum_compiler/src/archive_ctx_loader/retention_index.rs)
  (T6535). Index immutable declarations once per decoded member within
  one load. Rebind aliases and recompute the worklist on every extension.
  A newly visible direct declaration can shadow an earlier alias. Function
  IDs remain local to their archive member. Compare the retained rows at
  **each** frontier with `VERUM_RETENTION_TRACE_DIR` pointing at an empty
  directory. The trace adds I/O and must be disabled for timings.
* [Scalar regions](../../crates/verum_vbc/src/interpreter/dispatch_table/handlers/scalar_leaf/region.rs)
  (T6534). Versioned integer lanes support bounded diamonds and one level
  of direct calls. The evaluator prepares all destinations and generation
  changes before writing any of them. A declined region leaves the original
  PC and budget intact. Success leaves the original return to dispatch.
  Indexed reads followed by floating-point expressions have a different
  exit contract. When the continuation declines after the read prefix,
  the prefix survives and the first remaining operation runs normally.
  A [read region](../../crates/verum_vbc/src/interpreter/dispatch_table/handlers/scalar_run/indexed_reads.rs)
  numbers versions across at most 32 instructions and four list sources.
  Each entry borrows the current storage again. Two field projections
  can share one checked backing only when their actual values agree.
* [Iterator updates](../../crates/verum_vbc/src/interpreter/dispatch_table/handlers/iteration.rs)
  (T6534). Within the selected frame, forward field reads, comparisons,
  copies and the scalar update. Keep the last version of each destination.
  Publish the operand boundary before the common field store. A failed
  store or a failing constructor follows ordinary exception dispatch at
  its own PC. The constructor cannot repeat the store. Preserve logical
  charges even when the region consumes several wire instructions.
* [Temporary sums](../../crates/verum_vbc/src/interpreter/transient/consumer.rs)
  (T6369). Last use covers multiple private projections and checks the
  actual selected target before using an ordinary call as evidence.
  A receiver-only scalar operation can discharge an obligation at the
  selected implementation. A conditional branch around a single such
  call requires a separate proof for the destination and handler paths.
  Match both ends of that edge at runtime. Reject an address taken from
  an earlier lifetime of the same physical result slot.
  An observed alias, cleanup obligation or unknown target retains the
  owner. Source-level destruction and physical retirement remain separate.
* [List growth](../../crates/verum_vbc/src/interpreter/dispatch_table/handlers/memory_collections/growth.rs)
  (T5375, T6369). Only a fresh list in a checked frame can lend authority
  to a bounded scalar initializer or a counted push loop. On replacement,
  check the scheduled visit, physical slot, both allocation identities,
  capacities and outstanding projections after publication. Error and
  host exit cancel the permission. The final buffer needs its own proof.

### Preparing ownership operations

[Typed sites](../../crates/verum_vbc/src/interpreter/dispatch_table/handlers/typed_sites.rs)
link a verified instruction to an action at its first eligible execution.
The key contains the function and the byte offset of the first operand.
The image admission holds a weak module identity and clears all sites before
admitting a replacement. A site inside a bounded operand envelope always
uses the decoder. A collision can discard a link, never transfer one.

The 256 entries are allocated on demand. A link retains the continuation,
register numbers and one of three actions.

* Immediate retirement distinguishes references from budgeted owners.
* A closed destructor retains its declaration plan across nested dispatch.
* A closed copy retains the structural plan, with an explicit bound on
  both node and child storage. Copy plans containing callable signatures
  or shared retain evidence still use the full builder.

Every execution checks the current budget and reads the current source.
Neither a successful allocation nor a previous witness is evidence about
the next value. Frame-dependent declarations still resolve in their own
frame. The continuation is published before executing a potentially
failing operation, just as it is after decoding the last operand.
The [warm-site tests](../../crates/verum_vbc/tests/linked_typed_sites.rs)
exercise repeated host entries, changing budgets and module replacement.

For field and index instructions, the decoder takes a single bounded
operand slice. It records each operand start independently so even a
truncated wide operand reports its own byte offset. The
[operand tests](../../crates/verum_vbc/tests/collection_operands.rs)
cover assembled, linked and loaded code.

### First scalar regions

On the eight-module input below, two orders of replay of **the same**
checked image on macOS arm64 gave the following entry CPU times. The
probes used optimized VM code and excluded CLI startup and image decode.
These small samples locate work and do not qualify a release.

| Entry | Previous VM | Combined changes | Logical instructions |
| --- | ---: | ---: | ---: |
| Scientific, 10,000 states | 6,854 ms | 7,023 ms | 555,047,650 |
| Generated 96 modules, direct calls | 3,380 ms | 698 ms | 381,361,166 |
| Same expressions in the callers | 2,781 ms | 743 ms | 343,612,430 |

The first entry left 101,401,525 bytes registered, down from 141,780,125.
The difference is exactly 1,009,465 fewer 40-byte objects. This is a heap
accounting measurement. On a second call without recreating the VM,
the two totals grew to 202,800,685 and 283,558,085 bytes respectively.
At that stage the second invocation added 101,399,160 bytes. The
counters alone cannot classify objects as unreachable.

The application issues 10,562,699 iterator steps. Together with the
receiver binding and tag, branch and payload consumers these account for
236,768,077 logical operations. Another 133,770,000 occur in a repeated
39-operation indexed floating-point block. Logical coverage and elapsed
time require separate measurements. A pure integer region misses both.

### Checked updates and storage lifetimes

The next comparison used the same three images, once in each order,
starting at `7683034f7` and ending at `0c0b80628`. Each row includes
the preceding changes. Values are mean entry CPU milliseconds from
two fresh replays per case. The replay checks the payload, output bytes
and logical instruction count. VM code was built at optimization level
3. The two 96-module controls show no clear improvement in this sample.

| Change | Scientific | Direct calls | Inline |
| --- | ---: | ---: | ---: |
| Baseline | 6,828 | 682 | 727 |
| Index arithmetic across projections | 6,574 | 699 | 746 |
| Iterator store and constructor | 6,103 | 681 | 734 |
| Retire superseded list storage | 5,963 | 691 | 729 |
| Separate unrelated slots in the caller | 5,957 | 677 | 729 |
| Confirm receiver-only projections | 5,964 | 681 | 745 |
| Confirm a taken edge around one call | 5,983 | 687 | 736 |

For the scientific input, the fresh replay process used 277.2 MiB peak
RSS on average before these changes and 227.0 MiB after. Its sampled
host instruction count fell from 134.6 to 120.1 billion, including image
loading. The last two rows reduce retained bytes without a corresponding
CPU gain. The memory table below accounts for the second invocation.

Separate counters on the scientific input recorded 331,439,506 reads and
385,188,429 writes through `RegisterFile::get` and `set` before the changes.
With cursor, index and ownership checks enabled these fell to 277,392,165
and 335,810,661. This instrumentation preceded a final restriction of
exit proofs to conditional branches. The logical instruction count and
retained bytes matched the final build. Absolute accesses, local scratch,
CBGR metadata and heap operations are outside these counts.

The instrumented version committed 7,066,475 indexed regions, including
3,001,923 linked floating-point continuations, and 307,331 separate
floating-point regions. Of 10,067,660 committed cursor prefixes, 980,702
took the early branch. The other 9,086,958 delegated the store and typed
constructor to the standard handlers. These counts exclude failed probes
and do not imply that every call or result allocation disappeared.

### Passing a version to the cursor store

At `69bda77a6` the successful arithmetic definition reaches its own
`SetF` directly. The [cursor handler](../../crates/verum_vbc/src/interpreter/dispatch_table/handlers/iteration.rs)
still publishes the definitions, charges the store and advances the PC.
Only the value travels across this boundary. The store checks the owner,
generation, write capability and layout again. A declined store delegates
to the regular handler with the original operands. A failed constructor
after a successful store cannot restart the cursor.

A paired instrumented replay of the same scientific payload at `8ad39ca45`
forced the ordinary field handler in one run and allowed forwarding in the
other. The 9,086,958 writes eliminated exactly 18,173,916 relative reads
(277,474,177 to 259,300,261 across the entry). Both paths performed
27,775,940 absolute reads, 335,851,667 relative writes and 555,047,650
logical steps. The additional reads and writes compared with the earlier
experiment above include the checks and clearing of private array slots.
Two independent uninstrumented replays per path, before changing the array
lifetime, averaged 6,220 and 5,977 ms of entry CPU time. The count is
reproducible on that payload. The time difference is a small sample.

### Application boundary

A new process with a populated project cache took 7.809 s before and
6.558 s after on the eight-module scientific application (three-run
medians). Both builds used optimization level 1 for the compiler and
CLI and level 3 for the VM. These are development probes on arm64 macOS.
Two runs per build with an empty application cache took 18.43 and
20.99 s before, 18.27 and 17.64 s after. Peak RSS on those first runs
rose from 1,156–1,222 MiB to 1,313 MiB. The samples cannot establish
a reliable cold-start speedup.

In a separate trace the entry began at 12.059 s and returned at 18.209 s.
Type checking took 8.139 s. VBC preparation took 3.470 s, including
2.883 s applying lazy archive contents with types. All seven siblings
contain theorem declarations, excluded by the [function-only prelude
guard](../../crates/verum_types/src/infer/core/sibling_prelude.rs).
The trace recorded zero prelude hits. At `726c2111b` the guard also
accepts specific theorem, constant and unit declarations. The first
sibling prepares the imported names and six siblings reuse them. The
consumer checks the registry and the injected import. Each file retains
its own declarations, verification configuration and diagnostics.
User mounts and unsupported declaration shapes still take the normal
path. This reuse applies within one compilation. A source edit still
invalidates the project cache.

### Full release comparison

The comparison from `46d09c2f4` to `8ad39ca45` includes all intervening
changes. Both default arm64 macOS builds include the native backend and
Studio. A fresh bake at the latter revision produced 587 modules and
53,399 functions. The VBC archive matched the earlier one byte for byte.
Relocation at `ff6748c89` borrows the linker's name indexes when merging
function bodies. It still has to decode the required archive members
and resolve ownership across waves.

These measurements link the [replay tool](../../crates/verum_vbc/examples/measure_project_image.rs)
against the VM from each full build. The two orders of execution are
averaged. Each invocation runs in a new process on the same cached image
as its counterpart. The timing is entry CPU only. Peak RSS covers the
process, including loading. Other builds were active on the machine.

| Input | Entry steps | CPU ms before | CPU ms after | RSS MiB before | RSS MiB after |
| --- | ---: | ---: | ---: | ---: | ---: |
| Scientific | 555,047,650 | 6,887 | 6,043 | 300.5 | 198.9 |
| 96 modules with calls | 381,361,166 | 3,366 | 744 | 43.5 | 44.3 |
| 96 modules with inline arithmetic | 343,612,430 | 2,908 | 795 | 42.3 | 43.7 |

The controls spend much more of their time on the supported scalar paths.
In the scientific profile three straight-line cursor loops with complete
caller bytecode account for 220,220,000 charged steps on successful
iterations, including the observed producer path. The figure includes work
already covered by smaller regions. It measures neither exclusive CPU time
nor a projected speedup. Chaining any of these paths requires a recovery
point after the cursor write and before the typed result construction.

The corresponding packaged CLI measurements use eight source modules
and the project manifest. Each run starts a new process. Fresh runs use a
new home and project directory in each order. Five further launches use
the populated cache. The harness requires `ProjectInterpreter` on the
fresh directory, `ProjectCachedVbc` on reuse and identical output bytes
throughout. It does not evict files from the OS cache.

| Scientific input | Wall seconds | Process CPU seconds | Peak RSS MiB |
| --- | ---: | ---: | ---: |
| Previous, fresh mean | 15.806 | 14.229 | 1,652 |
| Current, fresh mean | 10.481 | 8.963 | 1,327 |
| Previous, cached median | 8.018 | 6.975 | 348 |
| Current, cached median | 6.853 | 6.100 | 227 |

Separate diagnostic runs with `VERUM_TRACE_PHASES=startup` and
`VERUM_TRACE_LOADCOST=1` bypass the project cache. Report individual
intervals rather than summing nested timers. Type checking took
2,051 and 797 ms respectively. VBC preparation took 1,919 and 2,007 ms,
including 760 and 765 ms decoding archive entries and additional owners.
These samples do not establish a reduction in VBC preparation time.
The unchanged project hit, a forced trace, a source edit and its repeat
all produced the same payload when the edit added only a comment. The
edit forced a miss and the repeat hit the newly published cache.

Short-script controls remain important. A follow-up with six fresh
directories per build and alternating order gave median wall times of
505 and 468 ms for the minimal program and 4,189 and 3,327 ms for a
packaged script with imports. For the latter, eight cached launches
took 222 and 231 ms respectively, with 233 and 244 ms of process CPU.
This small regression needs separate investigation. The scientific
application speedup cannot be generalized to short scripts.

### Recovery after a committed prefix

The cursor region needs two distinct recovery points. Before a
cursor update, recheck the selected method, actual receiver place and
write permission. Decline without mutation if any check fails. After
the store, continue at the next instruction with the original payload
and precise cleanup state. Never replay the store. For the indexed block,
carry only versions live on the back edge and materialize observable
registers at every exit. Keep publication, retirement and generation
changes for any slot visible via a reference. A borrowed storage pointer
cannot cross an allocation, mutation, poll or unproven call.

An offline upper bound is useful for deciding whether to widen the region.
In a straight section, version each destination. Count a version as a
candidate only if overwritten or retired before the next observer. Keep
all versions read within the section as inputs to the subsequent operations.
On this trace, 117,564,679 of 358,440,127 writes met that conditional test.
They all had readers. Existing indexed and floating-point regions already
cover shapes accounting for up to 88,847,822 of those writes, assuming
every runtime guard succeeds. The trace lacks guard outcomes and 202 steps
have no recorded PC. Use runtime counters for committed regions and their
side exits before attributing further savings to this estimate.

## What a change has to explain

The full arm64 macOS release at `46d09c2f4` includes the default host
library, Studio and AOT. Tests used the interpreter. A new process ran each
CLI sample. A clean run had a new application home. OS file caches stayed
warm. Timings below are screening results on one machine.

The eight-module scientific application at `0ac5735718` exercises 10,000
states. Output SHA-256 was
`2ad3212a223227bc9d857ad105b33b11317e3ae0d82f96763fc42256942329f7`.
Four alternating process pairs against `e1202a55e` put its median at
14.83 → 14.14 s with a new home and 8.07 → 7.37 s with a cache hit. Peak
RSS on a hit was 449 → 347 MiB, with a clean home 1,730 → 1,690 MiB.
These are cumulative changes. They leave three different critical paths.

| Observation on the new release | What it isolates |
| --- | --- |
| Two separately traced source runs took 3.48–4.06 s from CLI main to entry and 9.81–9.99 s in the application | Both compilation and the execution mode selected by compilation matter |
| The same strictly decoded image took 9.773 s of entry CPU with the derived facts discarded, 6.452 s with them retained | Recomputing program facts and materializing values inside execution is expensive |
| The 96-module integer calibration recorded zero VM heap allocations in both replay arms and still took 4.183 and 3.118 s of entry CPU | Eliminating heap allocation alone cannot resolve the throughput gap |
| A fresh 30-byte script spent 234–264 ms preparing imports, 0.035–0.075 ms in its body | The implicit prelude is work on the startup path |
| A 154-byte script using arguments and gcd spent 2.31 s applying library modules on a traced miss. Its 16,204,947-byte decoded image took 131 ms to admit on traced hits, its body 0.33 ms | The archived unit of loading is too coarse for this import surface |
| Across 24 warm pairs on the same earlier sources, median hello via posix_spawn was 23.69 ms with default features and 10.71 ms with the runtime profile | Test packaging and process costs independently. This comparison changes feature composition and linking together |

Trace runs are separate from untraced timings. Project tracing changes
[cache eligibility](../../crates/verum_cli/src/commands/run/project_cache.rs).
A profile of a hit must verify the reported route. A replay times entry
separately from load and constructors. Medians from different processes
cannot be subtracted to infer an unmeasured phase.

### Counterfactual on the same executable

The [source pipeline](../../crates/verum_compiler/src/pipeline/interpreter.rs)
hands an assembled module to [InterpreterImage](../../crates/verum_vbc/src/interpreter/image.rs).
That constructor supplies an empty context directory and zero verified
functions. Strict decode records both, and instantiation binds the verified
prefix to the exact module. This gates the transient result, iteration,
indexed read, scalar leaf and float plans. Existing-module validation and
cache decode have different evidence and different synthetic wrappers.

The [replay tool](../../crates/verum_vbc/examples/measure_project_image.rs)
now has an explicit diagnostic control. Run the same binary in both orders,
in the application directory, with the same checked inputs. Use only trusted
local applications. Keep the external timeout on each process.

```sh
"$PROBE" "$FILE" "$BLAKE3" "$STORED" "$DECODED" "$ENTRY"
"$PROBE" --discard-image-facts "$FILE" "$BLAKE3" "$STORED" "$DECODED" "$ENTRY"
"$PROBE" --entries 2 "$FILE" "$BLAKE3" "$STORED" "$DECODED" "$ENTRY"
"$PROBE" --profile-sites "$NEW_FILE" "$FILE" "$BLAKE3" "$STORED" "$DECODED" "$ENTRY"
```

The control drops the context slots and verified prefix **after** all
checks, sharing the identical module. It cannot show how much each fact
contributes individually. It does not simulate compiling from source.
The measured module already contains linked code. The default replay
and control must reject a changed payload digest before application output.

Four pairs per workload used the full release VBC library in one harness.
Both arms agreed on stdout, return status, constructors and logical fuel.
Scientific payload BLAKE3 was
`06190b2a9fb3566d8d475b5846017b3273041e20cdbca9fdf9f2d7389adcf0e6`.

| Scientific entry | Facts discarded | Facts retained |
| --- | ---: | ---: |
| Logical instructions | 555,047,650 | 555,047,650 |
| Logical allocations including constructors | 11,874,517 | 11,874,517 |
| Published VM objects including constructors | 11,874,517 | 3,525,400 |
| VM bytes still allocated at return | 480,675,253 | 141,780,125 |
| Median load CPU including VM setup | 135.824 ms | 135.357 ms |

No proposal may copy the function count into an unchecked module. Taking
the entire measured CPU difference as expected product speedup would omit
the cost of creating equivalent evidence on the fresh path.

### Where the dynamic work is

The debug site hook assigned 555,047,448 logical visits to 2,491 sites in
40 functions. The remaining 202 are unassigned. Two functions accounted
for 199,060,000 and 195,546,281 visits respectively, matrix construction
and iterator advance. Across the program there were 95,446,122 moves,
55,536,086 field reads, 29,750,360 element reads, 31,645,172 typed drops,
26,403,989 typed clones and 10,562,699 variant constructions. Grouped
execution already handles some of these in bulk. Logical counts are a
semantic workload measure, never a CPU attribution.

Separate macOS stack samples of the unstripped release used a 1 ms
interval, the cached CLI route, unchanged output and the same executable
UUID. Three windows contained 3,230, 3,242 and 3,238 dispatcher samples.
One window of two samples was excluded by the 200-sample minimum in
[the analyzer](../../scripts/ci/analyze_vbc_samples.py). Partitioning by
the first visible frame below the innermost dispatcher gave the following
disjoint counts. Code inlined into the dispatcher remains in its bucket.

| Sample location | Stacks out of 9,710 |
| --- | ---: |
| Dispatcher itself | 2,172 |
| Extended handler subtree | 1,275 |
| Indexed read plan | 1,131 |
| Field write | 500 |
| Iterator prefix | 473 |
| Two method call handlers combined | 829 |
| Generic index read | 363 |
| Float region | 251 |
| Other subtrees | 2,716 |

No isolated handler explains an order of magnitude. Extending each current
recognizer independently adds guards and another potential slow path to
every program. The [iterator prefix](../../crates/verum_vbc/src/interpreter/dispatch_table/handlers/iteration.rs)
stops before writes. The [scalar leaf](../../crates/verum_vbc/src/interpreter/dispatch_table/handlers/scalar_leaf.rs)
enters after frame setup. Neither can remove a whole loop-carried aggregate
or its call convention.

### Separate calls from general execution

Run [compare_project_hosts.py](../../scripts/ci/compare_project_hosts.py)
with `--channels 96 --modules 96 --stages 24 --samples 16384 --repeats 4 --include-node-jitless`,
then with `--inline-stages` added. Supply the six path arguments from
`--help`. Each version checks the output before and after an edit
(332542 and 348926). The generator changes the stage uses on every host,
keeping declarations and module edges. This is a calibration with
37,748,736 stage evaluations. It is separate from the scientific program.

| Host | Calls, ms | Expressions, ms | Calls, peak RSS MiB |
| --- | ---: | ---: | ---: |
| Verum 0.1.0 | 3,207.8 | 2,853.2 | 59.7 |
| Python 3.12.8 | 1,841.8 | 1,098.7 | 15.3 |
| Node 24.13.0 with --jitless | 814.6 | 377.8 | 47.3 |
| Node 24.13.0 | 177.8 | 138.7 | 329.5 |
| Deno 2.9.8 | 144.1 | 98.9 | 214.6 |
| Bun 1.4.4 | 136.3 | 89.6 | 53.8 |

Values are medians of four new-process hits. The source change also
changes code layout and scheduling. This is not an estimate of the exact
cost per call. The original arithmetic payload executed 381,361,166
logical instructions, including 39,321,600 calls, 80,248,835 integer
loads and 75,513,859 typed drops. Of 3,287 production stack samples, 1,371
stopped at dispatch, 448 entered the ordinary call subtree and 498 the two
return subtrees. Even the version with expressions remains slow.

Use two distinct performance objectives. Compare the portable interpreter
with [V8 in interpreter-only mode](https://v8.dev/blog/jitless) to examine
the execution substrate. Also measure default user configurations including
their adaptive execution tiers. [V8 describes its lowering and JIT tiers](https://v8.dev/blog/maglev)
and [WebKit describes speculation and recovery in JavaScriptCore](https://webkit.org/blog/10308/speculation-in-javascriptcore/).
These architectures motivate checking typed regions and recoverable exits.
No tier selection in an individual competitor run was inferred from timing.

## Proposed boundary between compilation and execution

Keep the portable instruction definitions, the ownership and numeric
semantics, the validator and the slow interpreter. Replace the use of the
portable encoding as the primary representation of hot execution.
The new layer is derived, immutable for a given image and discardable.
There is no persistent machine pointer or mutable value in its cache.

```text
source → checked declarations → resolved bodies → linked executable projection
                                                       ↓
disk → strict decode and manifest checks → common image admission
                                                       ↓
                                    checked bodies and dependency identities
                                         ↓                          ↓
                               reference execution          bounded region builder
                                         ↑                          ↓
                               canonical side exits ← typed register operations
```

### 1. One admission contract (T6533)

Move the distinction between a producer and an invocation into the type
boundary. The compiler owns mutable source metadata and relocation work.
The image owns the sealed instruction bytes, checked descriptors, callable
and witness identities, context projection, wrapper origins and verified
ranges. The invocation owns arguments, permissions, cancellation, relative
FFI resolution, globals, constructors, mutable caches and heap.

* First create an in-memory differential oracle using the exact
  [cache projection](../../crates/verum_vbc/src/serialize/cache.rs), strict
  decode and dispatch preparation before execution on a disposable copy.
  Record the extra cost. Publish cache bytes only after the existing success
  and source-stability checks. Run constructors once per invocation.
* Build the same projection directly from linked values. Compare instruction
  boundaries, descriptor tables, imported providers, synthetic ranges,
  dispatch targets and context mappings with the oracle. A structured list
  and encoded bytes must agree wherever either can affect execution.
  The [validator](../../crates/verum_vbc/src/validate.rs) distinguishes
  existing and decoded inputs. Reconcile these obligations before allowing
  a structured producer to grant the same facts.
* Bind every derived table to its image. A wrapper appended after validation
  cannot inherit a verified body slot. Treat a modified module as a new
  image. Unchecked embedding APIs retain conservative semantics. Invalid
  checked images fail before any constructor or side effect.
* Reject the change on differences in exit, output, diagnostics, observable
  lifetimes, reflection, capability checks or cancellation. Also reject a
  steady-state implementation which must serialize then decompress its own
  output on every fresh run.

### 2. Reduce the input reaching admission (T6227, T6394, T6419, T6436)

Keep a compact immutable index of prelude names, owner identities,
visibility, schemes, implementation headers and group boundaries in the
SDK. A new checker creates a small overlay with fresh inference variables.
Resolve local shadowing, conflicts, imports and configuration before binding
a body. Never share the mutable checker across invocations.

Today [archive loading](../../crates/verum_compiler/src/archive_ctx_loader.rs)
can merge bodies in several waves. Generating the source can then introduce
more demands. Separate declaration availability from required bodies.
Use stable identities scoped by bake, member and declaration through
type checking and generation. Start a bounded reachability queue with the
entry, initialization, reflection requirements, drops, callbacks, witness
providers and dynamic dispatch obligations. If resolution stays open,
retain the admissible target set or report the unresolved obligation.
Never infer absence from a missing profile hit.

Commit numbering only once. Validate each selected member under the
existing trust contract, including discarded bodies. Relocate retained
bodies once. Preserve ownership, ABI, target, feature set, source and SDK
identity in the cache key. Share immutable validated sections within their
trust boundary. A checksum alone cannot establish a valid instruction
stream. Measure required versus admitted functions, bytes decoded, repeated
member visits, peak live compiler bytes and time to first output.

For tiny hits use a small runtime host with version-bound compiler, Studio
and AOT components. Keep one argument parser, one permission decision and
one constructor sequence. Exercise upgrade skew, missing components,
offline use and cross-target selection independently. Process startup,
resident service throughput and repeated entry are separate metrics.

### 3. Lower program regions instead of recognizing byte strings (T6534)

There are already virtual registers. The missing step is to retain typed
values across operations and control flow, including through a selected
call. The generic [MIR optimization phase](../../crates/verum_compiler/src/phases/optimization.rs)
counts inline decisions without splicing blocks at this revision. The
interpreter path does not run that phase. Its statistics are not evidence
of transformed interpreter code.

1. Build a bounded, worklist-driven graph from checked instruction
   boundaries. Split at branch targets, exception scopes, suspension,
   debugger boundaries and operations with externally observable effects.
   Version each write. At joins merge incoming versions explicitly and
   retain the conservative representation on an incompatible incoming edge.
   Track storage identities and memory dependencies separately from values.
2. Infer representation from actual selected declarations and checked
   operations. Distinguish immediate integers, overflow-capable integers,
   floating-point lanes, tag and payload pairs, borrowed projections,
   owning slots and opaque values. Retain exact wide-integer and NaN
   behavior. A type name by itself never licenses a raw load.
3. Propagate constants and direct destinations, eliminate redundant copies,
   prove scalar cleanup, and fuse compare, branch and data movement in the
   graph. Hoist invariant bounds or layout checks only across operations
   that preserve the observed storage. Supply a limited inlining budget
   based on code bytes, exit count, register pressure, call frequency and
   compile time. Preserve argument evaluation, logical call depth, caller
   cleanup, tracebacks, inout writes, dynamic witnesses and fallibility.
4. Assign typed frame slots from live intervals and parallel edge moves.
   Keep only used registers at recovery points. Treat a region as a bounded
   sequence of directly indexed operations with a separate cold side table
   for origin PCs, logical step counts, ownership actions and reconstruction
   maps. Compare it to the compact reference stream on instruction-cache
   pressure, allocation, compilation and entry CPU before selecting a layout.
5. On a failed guard resume at the **first unexecuted** operation. Commit
   observable writes once. At a partial fuel boundary, poll, throw, callback,
   yield or debugger stop, reconstruct the logical frames and the exact
   live values at that boundary. Fall back before entering an unsupported
   region. Never repeat a destructor, write or permission check after it
   ran. Count rejected plans and cap plan bytes per image.
6. Start with a direct scalar call inside a loop, including both successors
   of a comparison and a caller use. Then lower a general record cursor and
   sum return consumed by a branch. A proven local result travels as
   tag and payload. Materialize it before escape or an observable operation.
   Neither optimization may depend on a library name, a workload, or a
   specific nominal identifier. Replace subsumed recognizers after parity.

A portable backend comes first. An optional native hot tier could use
the same typed regions and exit maps where executable memory is available.
It needs separate permission, startup, memory, portability and performance
gates. Report it independently of interpreter-only and offline AOT results.

### 4. Give storage its own lifetime (T6369, T5375, T6404)

The [drop planner](../../crates/verum_vbc/src/drop_plan.rs) can classify
an array of trivial elements as requiring no element cleanup. That fact
says nothing about the lifetime of its backing store. The [heap threshold](../../crates/verum_vbc/src/interpreter/heap.rs)
increases without tracing roots. CBGR checks use of a reference. It does
not compute reachability.

After constructors the earlier full VM held 1,480 bytes. Consecutive entries in
the same VM left 141,780,125 and 283,558,085 bytes. A separate instrumented
replay attributed its matching first-entry net increase to variant storage
(75,380,832 bytes), list objects and buffers (66,397,400) and strings (413).
An allocation census alone cannot prove which objects remain reachable.
The checked replacement-buffer path now recovers 22,038,912 bytes per
entry on that input. At `0c0b80628`, the first two entries left
53,814,741 and 107,626,957 bytes. An independent allocation census
reconciled the 410,486 additional objects on the second entry. It matched
the issued allocation on retirement and counted the remaining allocations
by producer and size. No timing result uses the instrumented binary.

| Site of allocation | Additional objects | Additional bytes |
| --- | ---: | ---: |
| Replacement buffers still registered | 51,016 | 27,344,576 |
| Typed copies of lists and backing storage | 42,032 | 12,273,344 |
| Initial list headers | 64,054 | 3,074,592 |
| Initial buffers still registered | 13,039 | 1,665,976 |
| Variant shells | 240,345 | 9,453,728 |
| Total | 410,486 | 53,812,216 |

The first four rows covered 82% of that increase. A final list
owner and a value copy can have independent lifetimes even when the
element drop plan is trivial. The next ownership proof must distinguish
each backing transferred to a caller from each unobserved local. A source
variable going out of scope alone cannot authorize either release.

#### Frame-local numeric arrays

At `8ad39ca45` a [bounded analysis](../../crates/verum_vbc/src/interpreter/transient/consumer/lists.rs)
follows the producer and its single binding through ordinary continuation
edges. It checks the array shape, call operands and address observations.
At most eight candidates from one frame are tracked. A matching typed drop
records the consumption of the binding. The original temporary can still
be read at that point. Only a [checked frame departure](../../crates/verum_vbc/src/interpreter/dispatch_table/handlers/memory_collections/growth/locals.rs)
can clear it and retire both allocations. This requires matching live slot
and allocation identities, a consumed binding, no projections, no returned
address and a final scan of at most 1,024 scalar elements. Interruptions
invalidate the pending observations. Escaped and ambiguous objects retain
their existing lifetime.

On the same second invocation this discharged 41,016 pairs of allocations,
each comprising a 48-byte header and a 536-byte backing. The reduction of
23,953,344 bytes reconciles with the following separate producer census.

| Still registered after the next entry | Additional objects | Additional bytes |
| --- | ---: | ---: |
| Typed list copies and backing storage | 42,032 | 12,273,344 |
| Variant shells | 240,345 | 9,453,728 |
| Replacement buffers | 10,000 | 5,360,000 |
| Initial buffers | 13,039 | 1,665,976 |
| Initial headers | 23,038 | 1,105,824 |
| Total | 328,454 | 29,858,872 |

This census matches the live counters after both entries. Reachability
from guest and host roots is still unknown. In particular, a numeric array
copied into a record can outlive the frame that constructed it. Its owner
needs a transfer proof and a physical layout even when semantic element
cleanup is empty.

Six successive calls in the same release VM left 29,867,237, 59,726,109,
89,584,981, 119,443,853, 149,302,725 and 179,161,597 bytes registered.
The constant increment is evidence of linear growth on this interval.
An independent ownership audit traced 21,016 array copies into 10,508
records. At each observed owner drop an additional register still held
the owner address. The audit granted no additional child retirements.

Define two independent obligations for every creation and every exit.

* **Semantic cleanup.** Move, copy, borrow, user drop, partial initialization
  and unwinding each have an explicit owner. Emit exactly the required
  destructors in source order, including through an exception or a callback.
* **Physical lifetime.** Track allocation provenance, slot generation,
  layout, initialized prefix, backing ownership, aliases and address export.
  A proven local uses a frame slot or a bounded region. Transfer or promote
  on escape. An unknown observer forces stable storage. A replacement is
  published completely before the last unobservable old backing is retired.
  Allocation failure must leave the original valid.

Start in audit mode. Record the proposed retirement, the reason for retention
and subsequent observations. Test aliasing, old addresses after growth,
nontrivial destructors, callbacks, projection creation, address reuse,
cancellation, unwinding, suspension and resume. Treat exported host values,
temporary roots held during reentry, tasks, contexts, globals, TLS and
pending drops as explicit roots. Address-exporting operations require pinning.
Before any general collection, define physical pointer maps at allocation
and a host root protocol. Scanning by nominal type ID alone is insufficient.
A VM reset is not a substitute for correct repeated application entry.

## Separate dispatch cost from the number of guest operations

Use the mixed workload [runner and corpus preparation](../../scripts/ci/mixed_workloads/README.md)
for process measurements. Generate input from tree `24f8f01c2`. For an
execution comparison, run the same verified image through
`measure_project_image` on both sides, alternating order. Require the same
payload digest, logical instruction count, output and generation checks.
Profile in a separate invocation. A change to the source library needs a
second comparison with the VM held fixed, since the image itself changes.

### Exact equality lookup (T6551)

On macOS arm64, a sample of the large path workload found `handle_eqg` on
2,042 of 2,966 main-thread stacks. Each nominal equality operation scanned
up to 19,133 function descriptors. The nominal dispatch contract chooses
the first exact owner in table order, including when different string IDs
encode the same owner. The general resolver also searches qualified suffixes
and ranks bodies, so it cannot answer this query. The VM now indexes only
owners of exact `.eq` methods on first use. A weak module identity invalidates
both hits and misses on replacement or copy-on-write. Byte slices keep
structural equality and unresolved names keep their previous fallback.

The following entry CPU medians use two runs per variant in reverse order
between pairs. Both use the library from `34b8a16ba`. The VM revisions are
`522b38687` and `9bab3e797`. Loading, constructors, compilation and process
startup are excluded.

| Workload | Logical operations | Before (ms) | After (ms) |
|---|---:|---:|---:|
| 302 paths | 2,988,280 | 387.60 | 115.86 |
| 19,321 paths | 176,567,819 | 24,039.56 | 6,187.85 |
| Outline of 22 documents | 6,839,472 | 187.23 | 185.21 |
| Outline of 129 documents | 281,789,133 | 5,894.44 | 5,820.45 |

The repeated profile of the large path input found two `handle_eqg` stacks
in 1,353 observations. These are partial samples. The outline had little
change. Loading its image alone still took about 231 ms of CPU. On the
small outline, replacing per-byte string construction removed 160,708
`Text.push_byte` entries, yet the interpreter body of `memcpy_addr` still
executed 2,623,651 logical operations (T6547, T6550).

### Numeric cycles and array loans (T6534, T6369)

The scalar loop plan assigns each definition its own lane. Two alternating
banks preserve the last complete round on guard failure. A complete round
must fit before the next cancellation poll and within the instruction
budget. Commit physical slot retirements in order even if later writes
reuse the same register. A borrowed array may retire only when the frame
and reader proofs hold. The proof follows every handler edge until a
definite overwrite of the temporary used for the loan. An observer on any
of those paths prevents early retirement.

On unchanged images, four paired observations of entry CPU gave 13.99 to
5.13 ms for the oscillator and 41.43 to 22.69 ms for Euclid's algorithm.
The eight-module numerical application still took about 5.94 seconds.
The two calibration variants rose from 678.34 to 695.21 ms and from
727.65 to 743.12 ms. A pair of scalar
benchmarks is insufficient evidence for an application throughput claim.

Five calls of the numerical application in one updated VM retained
24,028,405, 48,047,861, 72,067,317, 96,086,773 and 120,106,229 bytes.
The increment fell from 29,858,872 to 24,019,456 bytes and from 328,454
to 308,456 objects per call. Lifetime qualification still fails. The
increment is constant over the four observed intervals. The next question
is whether a record returned across frames transfers its backing storage
when a caller still has multiple register aliases. The previous ownership
census cannot by itself establish that any of these aliases is dead.

### A guarded append in a register loop (T6534)

[The executable loop](../../crates/verum_vbc/src/interpreter/dispatch_table/handlers/scalar_run/loop_region.rs)
records the definition reaching a push, including when a later operation
overwrites that source register. Only the execution attempt borrows the
current backing store. The plan retains neither its address nor its capacity.
Every scalar guard for a round runs before the append becomes visible.
A capacity miss returns to ordinary execution with the original growth
and ownership semantics. A failed round charges no extra instructions.

A diagnostic build on the eight-module M1 image counted 4,453,191 attempts
to repeat a loop from a back edge. The first filter declined 4,218,140.
Of 22 plan constructions, 14 succeeded. The loop handler committed
2,349,718 rounds with a push, or 14,098,308 of 555,047,650 logical
instructions. This measures one handler. Other handlers for index reads,
iteration and floating-point expressions also use registers. Neither
96-module calibration completed a round through this particular handler.

Four runs per variant on identical images produced these median CPU times
in milliseconds inside the entry point. Each row preserved its output
and logical step count. The four columns use `ec18c7e41`, `ca2df377d`,
`84f00beab` and `8c7264aec` respectively. The images predate the new
library, so this comparison isolates changes in execution. Some samples
overlapped compilation on the same machine.

| Workload | Original | Byte operations | Register push | Deferred release |
|---|---:|---:|---:|---:|
| M1 | 5,999.52 | 6,046.06 | 5,881.30 | 5,835.27 |
| 96 modules with calls | 709.40 | 711.11 | 715.82 | 725.52 |
| Inlined calibration | 800.92 | 783.39 | 819.35 | 785.50 |
| Oscillator | 6.06 | 5.34 | 5.86 | 5.93 |
| Euclidean algorithm | 23.49 | 24.23 | 25.02 | 25.82 |
| 302 paths | 178.80 | 187.46 | 181.81 | 172.76 |
| 22 documents | 524.96 | 531.95 | 539.21 | 532.24 |

A continuation after a call needs the actual return PC, the exact
outstanding instruction charge and a frame map for every exit. In
particular, a decline after a cursor store must never repeat the store.
A loop plan cannot infer a receiver or skip a callback from frequency.

### Accounting for retained storage (T6369)

The [deferred variant check](../../crates/verum_vbc/src/interpreter/transient/deferred.rs)
keeps the original object available through a nested traversal. It needs
a verified consumer, the actual numeric method selections and the same
frame and slot identity on replacement or departure. An ambiguous
selection invalidates the permission to release. The semantic drop plan
and permission to reclaim physical storage are separate decisions.

On five successive invocations of the same M1 image, retained bytes rose
by 18,418,056 per interval, down from 24,019,456. The object count still
grew by 168,421 per interval, down from 308,456. A separate diagnostic
replay tracked each issued object until retirement, checking generation,
epoch and size at reuse. There were 31 objects and 1,480 bytes after
initializers. The next two calls ended at 168,458 and 336,879 objects,
or 18,425,485 and 36,843,541 bytes. The complete second increment was
accounted for at these allocation sites.

| Origin | Objects | Bytes |
|---|---:|---:|
| Typed copies of arrays and their backing | 42,032 | 12,273,344 |
| Iterator result variants | 100,310 | 3,852,328 |
| List creation and growth | 26,079 | 2,292,384 |

Two 49-element float array copies per state in the Cholesky constructor
alone account for 11,680,000 bytes. The caller moves a returned record
between registers, leaving another copy of the address. A physical
retirement plan needs to transfer fresh child identities through field
stores and the return, account for both registers, and prove that every
borrow ends on every path. The trivial element destructor supplies none
of this evidence. An independent plan trace also identified a prior
method receiver in the slot used for 80,000 iterator results. The same
slot number in a later iteration cannot prove that a previous borrow
expired. The repeated-entry memory criterion remains open.

### Byte transfers in the precompiled library (T6550)

The raw address functions retain their signed length guards and return
the destination. A positive transfer goes through the registry to one
[span operation](../../crates/verum_vbc/src/interpreter/dispatch_table/handlers/byte_span.rs).
It checks both operands and the overlap contract before writing. Integer
addresses alone do not establish packed storage. An unproven layout
retains checked word access. Native lowering emits LLVM memory operations
behind its guards. The source transfer itself has type Unit. Unknown
cleanup of an invented return value had blocked the synchronous callbacks
in two stdlib modules even after the operation was marked synchronous.
The type checker still checks every argument, including calls that may
suspend.

The same VM replayed the same programs against the previous archive
from `34b8a16ba` and the new one from `8e8369820`. Both include the
earlier Text changes. The order was ABBA BAAB, with the newer archive
first. All 32 entry results matched the expected bytes. The table gives
median entry CPU and logical steps, excluding the instrumented runs.
Concurrent compilation varied across the sequence, so use the change
in instruction count as the more reproducible result.

| Input | Earlier steps | New steps | Earlier ms | New ms |
|---|---:|---:|---:|---:|
| 302 paths | 2,988,280 | 2,222,240 | 128.79 | 116.87 |
| 19,321 paths | 176,567,819 | 133,582,117 | 6,892.55 | 6,355.36 |
| 22 documents | 6,839,472 | 3,149,805 | 190.00 | 146.35 |
| 129 documents | 281,789,133 | 96,442,058 | 6,245.54 | 3,454.06 |

In a separate profile the small outline executed 4,382 copies and 4,376
fills at the transfer instruction, with no calls to either old per-byte
helper. The live object byte totals at exit were unchanged on all four
inputs. Internal host work can still scale with the number of bytes
even when the VBC instruction count stays constant.

### Full host run after the transfer changes (T6534, T6369, T6550)

The macOS arm64 build of `8e8369820` used LLVM 23.1.8, the default
embedded AOT and Studio components, and a fresh precompile of the host
library. The producer emitted 53,405 functions in 587 modules. Both
archive scans decoded every module. The diagnostic gate found zero
field guesses, generated panic stubs and explicitly unavailable sites.
These checks do not cover arbitrary source-level refusals (T6065).
The packaged executable measured 347,456,560 bytes.

The [mixed workload driver](../../scripts/ci/compare_mixed_hosts.py)
ran on inputs generated from `24f8f01c2`. A separate driver ran the
eight-module numerical M1 self-test from SYNARC-Omega `0ac573571`.
The ports process 10,000 states and check 31 numbers including seven
exact aggregates. A fresh home and five subsequent processes sharing
that home were used per case and engine. The table gives the median
wall time in milliseconds of the five subsequent processes. CPython
3.14.3, Node 24.13.0, Bun 1.4.4 and Deno 2.9.8 ran on the same host.
The first two file workloads run independent utilities on the same
inputs and verify the output bytes. The calibration is synthetic.

| Workload | Verum | CPython | Node --jitless | Node | Bun | Deno |
|---|---:|---:|---:|---:|---:|---:|
| M1 | 6,633.71 | 1,059.19 | 751.65 | 73.12 | 55.56 | 138.66 |
| 19,321 paths | 7,486.43 | 43.18 | 65.65 | 55.16 | 32.20 | 51.38 |
| 129 documents | 3,987.19 | 43.44 | 59.92 | 49.79 | 25.75 | 53.27 |
| 96 modules with calls | 711.30 | 1,760.44 | 835.98 | 182.92 | 141.63 | 158.24 |
| One line | 33.44 | 28.18 | 36.89 | 33.05 | 11.95 | 15.62 |

The M1 process ranged from 5.98 to 8.88 seconds under concurrent system
load. A further eight runs alternated the packaged builds from `8ad39ca45`
and `8e8369820` in ABBA BAAB order. The corresponding median CPU times
were 5,823.30 and 5,699.55 ms, with wall times of 6,158.27 and 5,958.94 ms.
Four samples per build give limited precision.

Replaying the new CLI image with the same release VM libraries took
143.50 ms of CPU for loading and a median 5,473.28 ms per entry over
five invocations. The output matched on every invocation. The observed
retained increment remained 18,418,056 bytes. Improving cached image
loading alone cannot close the execution gap. First runs also remain
expensive. The first process preparing the 129-document utility reached
1,729 MiB peak RSS and took 10.97 seconds.

### Register continuations and retained words (T6534, T6369)

The interpreter links a successful iterator projection to an indexed read
only when its move and the destination register are known. A diagnostic
run on the M1 image counted 7,536,722 projections, 5,178,353 completed
indexed continuations and 980,702 iterator exits. These are observations
at those hooks. One visit can reach several hooks.

[Integer regions](../../crates/verum_vbc/src/interpreter/dispatch_table/handlers/scalar_run/integer_region.rs)
assign versions to intermediate words. A move preserves the version until
the last alias dies. The ordinary dispatcher must first select a primitive
conversion on that image at that call site. A subsequent call can stay
in registers when the receiver and continuation qualify. Preserve the
observed iterator slot through the floating-point suffix and discharge
the ownership obligation at the actual call boundary. If a later observer
can see an old word, publish it. Traps and insufficient budgets replay at
the original instruction with the register state still intact. Separately,
[T6539](../../crates/verum_vbc/tests/interpreter/arithmetic_references.rs)
validates the live register scope and generation on ordinary numeric reads.

The [array transfer](../../crates/verum_vbc/src/interpreter/dispatch_table/handlers/memory_collections/growth/locals/transfer.rs)
requires exclusive ownership of the wrapper and backing allocation, an
exact field layout, no live projections and a complete terminal cleanup
sequence. It checks all fields before publishing the first one. It keeps
logical allocation, generation, poll and failure boundaries. On the second
M1 invocation this change alone avoided materializing 39,440 objects
and 11,516,480 bytes. The returned record still retains the arrays.

The [image replay tool](../../crates/verum_vbc/examples/measure_project_image.rs)
now reports indexed thread storage separately from the guest heap.
Capture `thread_value_tables` and `vm_heap` with `--entries 5` in a
dedicated process. Compare successive entries without resetting tables
or running constructors again. The counts include issued handles that
might no longer be reachable. Capacity includes unused slots.

#### Measurements on macOS arm64

The source comparison is `60c8753b6` to `8558bdb71`. The VM library and
replay executable were built with optimization level 3. The baseline
includes a read-only census of the same four tables. Both consume the
same previously compiled images. M1 uses the eight modules and 10,000
states described above, with VBC file SHA-256
`d0a441adb167a592db2775dfc16e1076f6714706cd5a60b3cab50aeed915519f`.
Each result matched its reference bytes, image, constructor count and
logical entry count. M1 took 555,047,650 logical steps per invocation.

A separate control on the updated M1 executable used
`--discard-image-facts`. It produced the same output, constructors and
logical steps. It retained 480,675,253 guest bytes on return compared with
15,001,517 with the facts available. This control removes the whole set
of retained image facts, including pre-existing optimizations. Use the
paired runs below to assess the incremental change.

The following medians measure CPU milliseconds inside the entry point
in four fresh processes per version, in ABBA BAAB order. CLI startup,
compilation, loading and constructors are outside the interval. The
first two utilities use the [mixed inputs](../../scripts/ci/mixed_workloads).
The last four rows are synthetic controls. Small differences on this
shared machine do not establish a speedup or a regression.

| Workload | Before | After | Change |
|---|---:|---:|---:|
| M1 | 5,902.64 | 5,189.71 | -12.1% |
| 19,321 paths | 6,043.41 | 5,936.09 | -1.8% |
| 129 documents | 3,368.33 | 3,289.86 | -2.3% |
| 302 paths | 113.11 | 112.64 | -0.4% |
| 22 documents | 136.81 | 135.87 | -0.7% |
| 96 modules with calls | 701.58 | 709.47 | +1.1% |
| Inlined | 764.24 | 749.43 | -1.9% |
| Euclidean algorithm | 23.99 | 24.34 | +1.5% |
| Oscillator | 5.35 | 5.20 | -2.7% |

A separate five-entry process measured the following cumulative values
after each return. Each row is a fresh invocation on the same VM.

| Entry | Guest bytes before | Guest bytes after | i64 entries before | i64 entries after |
|---:|---:|---:|---:|---:|
| 1 | 18,425,485 | 15,001,517 | 2,122,943 | 7 |
| 2 | 36,843,541 | 29,995,605 | 4,245,886 | 7 |
| 3 | 55,261,597 | 44,989,693 | 6,368,829 | 7 |
| 4 | 73,679,653 | 59,983,781 | 8,491,772 | 7 |
| 5 | 92,097,709 | 74,977,869 | 10,614,715 | 7 |

Peak process RSS was 259.34 and 209.80 MiB, one observation each.
The updated i64 table reserved 64 bytes throughout. No table was cleared.
The guest heap still grew by 14,994,088 bytes and 78,922 objects per
additional entry, down from 18,418,056 bytes and 168,421 objects. This
fails the bounded-lifetime criterion. In particular, a caller can retain
both the return register and a moved alias. Releasing returned arrays
requires a proof covering both, including method receivers, handler edges
and exits that occur before initialization. A typed drop alone cannot
supply that proof.

### Returning storage across ordinary calls (T6534, T6369, T6563, T6566)

An allocation that survives a callee can still be private to its caller.
Determine this from both functions and the actual call edge. The executable
image and wire encoding stay unchanged. The following state belongs to
one VM.

* A producer can issue a receipt for a new fixed array and its storage.
  Check both allocation identities, the register generation, the return
  address, the binding and its cleanup. A nested consumer can suspend the
  outer receipt. Limit the simultaneous depths to eight and decline
  further candidates without discarding the parent.
* A record assembled from distinct fresh arrays may lend a field to a
  verified scalar reader. Follow the reader and its forwarded calls.
  Check the actual call sites before publication and before retiring
  children. Validate the entire set before freeing any backing storage.
  An unexpected alias, projection, borrow, handler edge or write outside
  the recognized subset keeps the ordinary lifetime.
* A projected variant can stay materialized across a long continuation.
  Walk the control-flow graph through loops and exception edges to every
  overwrite or exit. Keep the value until actual replacement or return.
  An unresolved direct call revokes the observation before an intercept
  can read hidden operands. A plain method must select a proven numeric
  path. A method name alone cannot establish the argument convention.
* Scalar terminal plans read inputs into lanes before committing the
  destination. Account for virtual frame capacity, slot generations and
  logical steps. Preserve ordinary dispatch at cancellation or deadline
  boundaries that require a poll. Numeric primitive arguments must lie
  inside the declared window and live frame. Comparisons that receive a
  register reference must also validate its lifetime.

Build the measurement example with the optional `heap_census` feature
to group surviving allocations by size, type, source location, producer
and return PC. The observer records ownership reissues separately.
Subtract snapshots from consecutive entries in the same VM. Reject a
partial census for attribution, even if the published byte totals agree.
Use the ordinary build for timing. The observer allocates host memory
and records dispatch locations.

#### Measurement scope

These measurements on macOS arm64 use the same archived M1 and utility
images as the preceding experiment. Baseline source is `857fa3979` and updated source is `0134f556f`.
Both probes use optimized Rust and the same dependencies. Their scope
starts with loading the VBC image. They omit source compilation, CLI
startup and any changes in the current standard library sources. The
checks compare image and payload digests, output bytes, constructors,
logical entry steps and allocation balances. M1 executed 555,047,650
logical steps in each invocation. The VM registered no generation,
epoch or CBGR violations.

The change in live guest storage from the first invocation to the second
isolates the long-lived VM case. Intermediate probes are cumulative.

| Last change included | Additional bytes | Additional objects |
|---|---:|---:|
| Baseline | 14,994,088 | 78,922 |
| Private returned arrays | 12,994,288 | 58,924 |
| Register calls | 12,994,288 | 58,924 |
| Returned records and site collision handling | 1,475,440 | 19,394 |
| Poll checks around the transfer | 718,576 | 16,802 |
| Nested lifetimes and reference validation | 436,096 | 10,916 |
| Independent register receipts | 26,336 | 672 |

The optional census after the poll change accounted for all 718,576
additional bytes. A single variant return site contributed 10,000
objects of 40 bytes each. Another site held 2,940 pairs of array objects
of 48 bytes each. The first ran out of space in the short continuation
proof. The second lost ownership tracking when an outer array was still
live. Testing only the first invocation missed another conflict between
results in different registers after direct call sites warmed up.

| M1 invocation | Baseline bytes | Updated bytes | Updated objects |
|---:|---:|---:|---:|
| 1 | 15,001,517 | 40,437 | 772 |
| 2 | 29,995,605 | 66,773 | 1,444 |
| 3 | 44,989,693 | 93,109 | 2,116 |
| 4 | 59,983,781 | 119,445 | 2,788 |
| 5 | 74,977,869 | 145,781 | 3,460 |

Peak process RSS over the five entries was 215.50 MiB before
and 151.30 MiB after, one observation per version. Live guest
bytes exclude host allocations, page slack and the executable image.
The positive slope still fails the bounded-lifetime criterion.

Each of M1 entries 2–5 added exactly 26,336 bytes in 672 objects.
A separate census reconciled the second entry against the allocator.
Five hundred zero-payload variants accounted for 16,000 bytes. A second
site retained 42 arrays and their backing storage (4,032 bytes). Another
56 variants retained 2,184 bytes. The remaining sites held 4,120 bytes.
These are deltas on the measured image. No instruction address or
benchmark-specific method participates in the runtime rules.

#### Why lower retention did not speed up execution

The following counters include constructors and the first M1 entry.
They count VM objects, including their headers. Host allocation traffic
requires a separate measurement.

| Counter | Baseline | Updated |
|---|---:|---:|
| Logical allocation bytes | 530,499,559 | 530,499,559 |
| Bytes elided before publication | 344,548,928 | 345,271,920 |
| Bytes published to the VM heap | 185,950,631 | 185,227,639 |
| Objects published to the VM heap | 3,312,806 | 3,310,330 |
| Bytes still live at return | 15,001,517 | 40,437 |

Only 722,992 bytes of the 14,961,080 byte reduction in live storage came
from lower publication volume. The other 14,238,088 bytes came from
earlier retirement. The next experiment needs cumulative allocation
counts by producer including objects already freed. A census at return
can miss the busiest temporary allocations entirely.

The other eight workloads had identical first-entry heap counters
at every stage. The large path and document utilities retained
51,795,398 and 33,405,848 bytes respectively. Separately, the large
path utility held 733,602 entries in the indexed integer table. Check
the table lifetime independently of heap ownership.

#### Entry timings

The table gives median entry CPU milliseconds from four fresh processes
per version in ABBA BAAB order. Loading and constructors are outside
the interval. The last four workloads are synthetic controls.

| Workload | Baseline | Updated | Change |
|---|---:|---:|---:|
| M1 | 5,207.25 | 5,220.92 | +0.3% |
| 19,321 paths | 5,790.13 | 5,848.30 | +1.0% |
| 129 documents | 3,249.54 | 3,254.50 | +0.2% |
| 302 paths | 109.19 | 109.80 | +0.6% |
| 22 documents | 133.94 | 134.24 | +0.2% |
| 96 modules | 702.74 | 710.67 | +1.1% |
| Inline equivalent | 756.32 | 765.06 | +1.2% |
| Divisors | 24.64 | 24.68 | +0.2% |
| Oscillator | 5.24 | 5.23 | -0.3% |

M1 CPU times ranged from 5,049 to 5,544 ms before and 5,103 to 5,370 ms
after. The two ranges overlap. Median elapsed times were 5,380 and 5,636 ms
respectively. These observations under shared system load do not establish
an execution speedup. Separate measurements are needed for compiler
throughput, end-to-end startup and performance against other runtimes.

#### Separating image loading from entry execution

A separate instrumented build ran each workload in three fresh processes.
All 27 runs matched the ordinary probes on image, payload, output and
logical steps. This experiment used the first revision of the socket
selector checks, before final write authority checks. Its timings do not
enter the comparison above.

For M1, instrument both table readers, including the worker thread, and
the separate implementation decoder. The input contained 2,269 types
and 11,444 functions. Declaration records accounted for 3,063,652 bytes
across 5,895 records. The 3,259 implementation records added 2,503,471
bytes. Counting only the calling thread or only the declaration codec
misses part of this work.

| M1 phase | Median elapsed ms | Range in ms |
|---|---:|---:|
| Decode the in-memory image | 257.38 | 115.70–344.31 |
| Read both tables within decode | 163.91 | 51.71–262.76 |
| Wait for the function reader within the table phase | 9.12 | 0.03–17.68 |
| Check callable identity within decode | 41.30 | 37.27–48.23 |
| Validate the decoded image afterwards | 34.53 | 33.24–73.65 |

The two readers overlap. Each row reports its own median. Adding the
rows double counts nested phases. Repeating the same image under shared
load produced large variation, so use paired processes to evaluate a
change. Keep declaration authority, identity validation and binding
checks in that comparison. Saving the entire load would still leave
the entry execution interval measured above.

### Register replacement and allocation traffic (T6534, T6369)

The argument range and the callee window are different live ranges.
A direct, indirect or generic call copies the range to a new window.
An instance method or virtual call prefixes it with the selected receiver.
A receiver passed by value can differ from the bits of the source register.
Selection, borrowing and type witnesses remain responsibilities of the
call handler. In a contiguous window with capacity, each argument and
remaining local can be written once. Updating generations can require
a separate pass.
A paged register file, a native scalar cell or a recording tape can
require per-slot handling.

When the ordinary call and method handlers have pushed a provisional
frame, failed register admission pops only that frame. This covers the
physical page budget even when the logical stack depth is small. No
argument, generation or result is written on that refusal (T6592).
Special callbacks with additional state to restore have a separate
audit in T6596.

A tail call keeps its caller's continuation. It can change the width of
its window (T6594). Check the source, the destination and any extra
capacity before committing the change. Transfer arguments toward lower
logical indices, so each source remains readable until consumed. This
also holds for distinct physical pages. Read native cells while live,
move tape bindings before unmapping source pages, expire all generations
of the old invocation and clear new locals. The surviving caller and its
generations are unaffected. Before promoting a reference to a slot in
the departing frame, check the issuing generation using the same policy
as a register read (T6598). An equal payload in a new lifetime does not
authorize a read.

An empty variant can cross an arm containing calls. The VM keeps the
object live through that arm. Release at a successful `TryEnd` requires
a proved arm and suffix, checks on every observed dispatch and a match
on the frame, program counter, slot lifetime and object identity.
Exception handling and unresolved observers revoke permission.

For a fresh private list the first push can establish an invariant
numeric fill. Its first copy has already succeeded. A checked counted
loop can write the remaining identical elements directly into the final
geometric capacity. The last increment and exit remain ordinary VBC.
The proof bounds the fill to 1,024 elements and preserves logical
instructions, generation advances, allocation charges and peak live
bytes for the largest adjacent pair of buffers. A changing source,
a threshold crossing, a partial instruction budget or a required poll
returns control to ordinary pushes. Deadline checks use the same
bounded region policy as other prepared execution. An enabled mutable
cancellation flag precludes skipping any poll boundary.

#### Measuring allocations that are gone by return

Enable `heap_census` only on a separate diagnostic executable. Every
snapshot in the image probe contains `rows` for live groups and
`traffic` for cumulative physical publications and retirements since
the last clear. Each issue carries the index of an append-only producer
record. Retiring an object charges the original producer even after
a change of generation. Keys include the dispatch origin, caller,
type and allocation site. Compare origins only within a fixed image.
Each tracked slot uses 16 bytes for its producer index, generation,
size, epoch and last transfer index. Paged objects carry the records
alongside the occupancy bitmap. Only standalone allocations need a
separate address index. A snapshot walks occupied slots and aggregates
matching groups before allocating the output rows. The observer caps
live records at 3,145,728, producers at 65,536, transfers at 65,534
distinct sites and report groups at 262,144. Page slack, indexes and
the report consume memory in addition to the live records. Hitting a
cap marks the snapshot incomplete and leaves guest execution unchanged.
An incomplete snapshot cannot support conclusions about total traffic.
A complete snapshot must reconcile both publication totals with the
allocator and the difference between issued and retired totals with
the current live count and bytes. Logical elisions never enter this
ledger.

On the baseline M1 image, 293 producer groups accounted for all
185,227,639 bytes from constructors through the first return. Two
variant producers in the iterator accounted for 80,741,736 bytes.
Five list growth sites accounted for 40,800,000 bytes. A record site
issued 490,000 objects totalling 23,520,000 bytes. Every one of those
records had been retired by the first return.

#### Replay with the same verified images

This comparison uses the VBC crate from `19817204b` and `3b6c31c78`
on macOS arm64.
The runs used the optimized VM and probe at level 3, without
`heap_census`. Both consumed identical previously verified images.
They exclude CLI startup and compiling the inputs. Each version matched
the image and payload hashes, output bytes, constructor instruction
count and logical entry steps. No heap generation, epoch or CBGR violations were reported.

| Last change included | M1 published objects | Published bytes | Live bytes on return |
|---|---:|---:|---:|
| Baseline | 3,310,330 | 185,227,639 | 40,437 |
| Method windows | 3,310,330 | 185,227,639 | 40,437 |
| Guarded variant retirement | 3,309,851 | 185,208,487 | 24,469 |
| Counted fills | 3,258,835 | 170,924,007 | 24,469 |
| Generic, virtual and tail transfers | 3,258,835 | 170,924,007 | 24,469 |

The first M1 entry with constructors charged 530,499,559 logical
allocation bytes. Each subsequent entry added 530,497,634 logical
bytes. Each entry executed 555,047,650 logical instructions. The direct fill removed
14,000,000 bytes of intermediate list buffers across five growth sites.
Across all list growth sites the reduction was 14,284,480 bytes.
Variant allocation sites accounted for a further 19,152 bytes. Other
applications reported unchanged first entry heap counters.

| Invocation in a single VM | Live bytes before | Live bytes after | Objects after |
|---|---:|---:|---:|
| 1 | 40,437 | 24,469 | 273 |
| 2 | 66,773 | 34,805 | 445 |
| 3 | 93,109 | 45,141 | 617 |
| 4 | 119,445 | 55,477 | 789 |
| 5 | 145,781 | 65,813 | 961 |

Each subsequent invocation still adds 10,336 bytes in 172 objects.
In the diagnostic run, entry two added 98 objects (4,704 bytes) at
function 11236 and 61 objects (2,360 bytes) at function 2663. Five
list headers and their buffers contributed another 2,920 bytes.
Three objects accounted for the remaining 352 bytes. Function identifiers
are local to this image. Liveness at return alone cannot establish that
an object is safe to retire.

Peak process RSS over those five entries was
152.38 MiB before and 151.36 MiB after.
There is one process per version for RSS. Peak RSS includes the loaded
image, the host runtime and memory outside the VM heap.

Separate timing runs used fresh processes in A B B A and B A A B order. Values are
median entry CPU milliseconds over four samples per version. Shared host
load varied during testing. These samples do not establish a speedup.

| Workload | Before | After | Change |
|---|---:|---:|---:|
| M1 | 5,053.10 | 5,032.62 | -0.4% |
| Paths, 19,321 | 5,807.36 | 5,857.70 | +0.9% |
| Outlines, 129 | 3,223.48 | 3,305.80 | +2.6% |
| Paths, 302 | 110.18 | 108.67 | -1.4% |
| Outlines, 22 | 131.90 | 134.58 | +2.0% |
| 96 modules | 700.67 | 711.58 | +1.6% |
| Inline control | 751.46 | 755.00 | +0.5% |
| Euclid | 24.76 | 25.08 | +1.3% |
| Oscillator | 5.29 | 5.22 | -1.3% |

For the 129-document outline workload we ran all five builds again
in forward and reverse order, with two independent passes. Each cell
below is the mean of two executions. The last column uses the last
available hardware instruction sample for the whole process, including
image load. Sampling was enabled only for the second pass.

| Last change included | CPU ms, pass 1 | CPU ms, pass 2 | Process instructions, billions |
|---|---:|---:|---:|
| Baseline | 3,314.48 | 3,314.55 | 59.06 |
| Method windows | 3,275.56 | 3,360.48 | 58.76 |
| Guarded variant retirement | 3,329.72 | 3,342.56 | 59.38 |
| Counted fills | 3,336.27 | 3,284.19 | 58.74 |
| Generic, virtual and tail transfers | 3,356.48 | 3,421.48 | 59.09 |

Final entry CPU time increased in both passes. The last transfer
stage was slower than the preceding build in both, but the difference
varied from 20 to 137 ms. These builds differ in code layout and share
host resources. The samples cannot isolate the cost of a particular
handler. All stages issued 57,119,266 bytes on this workload.

The large path and outline workloads retained 51,795,398 and 33,405,848
guest bytes. The path workload also kept 733,602 entries in its separate
boxed integer table. These remain independent performance problems.

### Register windows, read-only cycles and final uses (T6534, T6369)

The reader of a byte slice needs two independent bounds. The descriptor
must contain a pointer and a length. The entire range must fit a live
backing allocation. The latter may be the managed U8 buffer used for
short text. An opaque pointer or a truncated allocation takes the
ordinary checked path. No address survives a visit to a cached plan.

The plan follows a forward branch inside a backedge as a guard. It reads
from at most four invariant roots, rejects a root redefinition and keeps
writes to collections out of read paths. Each complete round commits its
register bank and instruction charge. A failed guard, value check or
index check leaves the last committed state at the header. Ordinary
dispatch sees the same first unfinished round and reports any error at
its wire PC. The instruction and cancellation budgets still limit rounds.
The direct call path checks the window before transferring registers.
Retiring a frame also retires references to its old slots, including
when the next invocation occupies the same range.

A returned array and its caller binding can die at different points.
Bounded, frame-scoped receipts distinguish simultaneously live results.
The matching typed drop must retire the binding's generation. Reclaiming
a displaced temporary additionally checks for surviving aliases and
projections and revalidates both allocations. The end of a protected
region by itself conveys no ownership. A later user destructor could
observe a loan hidden inside another object. The terminal cleanup proof
covers both normal and handler paths and refuses such a callback.
An unresolved call or an interrupted observation invalidates the grant.

For the 129-document image the instrumented final build recorded
44,648,224 logical steps in prepared read cycles and 693,608 checked
slice-length projections. These counters include initialization. The
entry alone executed 96,442,058 logical instructions. A separate run
without instrumentation compared optimized VMs against `783691bed` on
macOS arm64. All six stages used the same nine prebuilt inputs. Image,
payload, stdout, constructor and entry instruction counts matched. These
measurements exclude building the inputs and launching the CLI.

| Workload | Baseline CPU ms | Final CPU ms | CPU change | Baseline wall ms | Final wall ms |
|---|---:|---:|---:|---:|---:|
| UHM M1, eight modules | 5,431.611 | 5,448.412 | +0.31% | 6,979.100 | 9,449.777 |
| Routes, 19,321 paths | 6,235.050 | 6,017.071 | -3.50% | 13,420.929 | 7,779.341 |
| Outlines, 129 documents | 3,497.084 | 3,081.834 | -11.87% | 4,720.782 | 4,943.818 |
| Routes, small | 114.144 | 110.718 | -3.00% | 126.163 | 125.002 |
| Outlines, small | 143.767 | 135.556 | -5.71% | 244.583 | 183.056 |
| 96 modules | 761.638 | 809.295 | +6.26% | 887.884 | 1,134.227 |
| Inline arithmetic | 833.342 | 853.191 | +2.38% | 940.361 | 1,163.175 |
| Euclid | 27.157 | 27.392 | +0.87% | 59.041 | 31.962 |
| Oscillator | 5.646 | 5.161 | -8.59% | 5.906 | 6.756 |

Each timing cell is a median of four fresh processes in ABBA and BAAB order.
The CPU improvement for outlines did not translate to a lower median wall
time. M1 still spent most of its steps outside the prepared read cycles.
In that instrumented first run there were 68,322,612 generic dispatches,
351,588 logical steps in prepared cycles and zero in the new read path.
Each timer covers the VM entry. Host load varied. Proof tests and replay
qualification shared the machine during the comparison. The following separate
outline runs used three versions in forward and reverse order. The last
available process instruction sample includes loading the image.

| VM | Both entry CPU times, ms | Mean sampled host instructions, billions |
|---|---:|---:|
| Before the earlier regression | 3,583.3, 3,339.4 | 58.878 |
| Baseline | 3,532.1, 3,521.3 | 58.810 |
| Guarded read cycles | 2,904.7, 2,992.6 | 49.520 |

Five calls to the M1 entry on the same VM produced these live heap sizes
in bytes, including initialization once.

| VM | Live bytes after successive calls | Added per further call | Peak process RSS, MiB |
|---|---|---:|---:|
| Baseline | 24,469 → 34,805 → 45,141 → 55,477 → 65,813 | 10,336 in 172 objects | 151.36 |
| Final | 17,717 → 18,733 → 19,749 → 20,765 → 21,781 | 1,016 in 7 objects | 151.73 |

The slope is still positive. On the second instrumented entry, the
private list at PCs 1563 and 1589 retained 48 + 536 bytes. The return at
1888 retained two objects for 200 bytes. An allocation from the call at
76 retained 152 bytes. The variant paths at 241 and 1545 each retained
40 bytes. These locations belong to this image of the entry function.
They identify provenance only. Unconditionally freeing the buffers
would bypass the proof of transfer and the remaining drop paths.

The earlier 720-byte result relied on an
insufficient cleanup condition and was discarded. The first entry still
published 3,258,784 objects and 170,922,023 bytes, down by just 51 objects
and 1,984 bytes. Fewer survivors do not establish low allocation traffic.
The large route and outline entries retained 51,795,398 and 33,405,848
bytes respectively in both builds. Each peak RSS comes from one process.

## Register representation across a back edge

The loop builder infers an integer layout from definitions and parallel
copies on the back edge. The layout records comparison results and dropped
slots separately so an exit reconstructs Bool and Unit exactly. Reads used
only for truthiness or publication can hold mixed elements and keep the
tagged layout. Each entry checks every input before borrowing storage.

The integer layout uses two untagged banks. One holds the last committed
round while the other evaluates the next round. Guards, checked arithmetic,
element access and the inline integer range must succeed before an append
and bank exchange. On exit only committed rounds are charged and published.
The table resumes at the first uncommitted round, including when there is
no space for the append. This keeps growth, diagnostics and ownership
changes at the same logical instruction as ordinary execution.

## Temporary byte views

The text handler validates its input before publishing a byte descriptor.
Only the new descriptor and an inline string's private backing copy can
belong to the reader frame. The reader never owns a borrowed Text buffer.
Both allocations remain visible to the ordinary heap and its limits.

The ownership analysis tracks descriptor aliases on every branch, including
untaken branches. It bounds the frame at 64 registers, the body at 256
instructions and the dataflow at 2048 visits, with at most 16 tracked slots.
An unknown observer, an ambiguous merge or a possible escape prevents early
release. At return the VM checks the actual exit, generations, drop state,
allocation identities and payloads before clearing any aliases. A suspended
frame cannot reuse facts that a host might have invalidated. An invalid
address reports an operand error before the destination can be reused.

A length projection can cross an unrelated method call when every use of
every descriptor copy has been accounted for. The transfer analysis treats
parameters as opaque. A method receiver must still be an original, unchanged
parameter, and the selected frame must consume exactly the declared inputs.
The generic reader must reduce to the length of the same view. A second
producer can temporarily park the first frame's ownership records. Neither
window may retire the other producer's allocations.

This rule depends on dispatch. A cold direct call revokes the proof before
probing handlers with possible implicit operands. A later invocation can
keep it if the image has a resolved entry for this exact call site, with a
negative intercept verdict. An intrinsic annotation may accompany a real
source body. Such a body must have entered successfully with matching arity,
no captures, no context parameters and no generic or generator state before
its entry can be reused. Reusing a target still transfers the current values
and runs the ordinary frame checks. An instruction budget stop keeps all
copies observable, even after the last statically visible length read.

## How to reject a design

Measure a fresh CLI, a fresh process with an existing cache, one edited
dependency, and repeated invocation in one VM. Record startup until first
output, compiler CPU, bytes read and decoded, time to prepare regions,
VM entry CPU, host instructions, peak RSS and the slope of retained bytes
after warm-up. Test fixed input and fixed output, then increase input size
and number of dormant modules independently. Use at least two architectures
before drawing platform-wide conclusions.

* A candidate that only reduces logical instruction counts fails the
  throughput gate. Count actual host work and time on both calibration
  forms and independent applications.
* A candidate with linearly growing unowned storage fails the lifetime
  gate. Require a bounded plateau for workloads with bounded live state.
  Distinguish intentional caches and retained application state from leaks.
* A change that shifts costs to the first run must justify them with a
  measured break-even point and preserve a cheap one-shot path. Report
  peak compiler memory separately from retained VM memory.
* Always include a cold, polymorphic or guard-missing case, negative
  ownership cases and malformed inputs. A pass requires identical observable
  results across reference, lowered and diagnostic modes. An optimization
  must be removable without changing observable program semantics.
