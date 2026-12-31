# Portable execution of verified VBC loops

The experimental `portable_loops` feature of `verum_vbc` is opt-in.
It lets the Tier 0 table dispatcher run a verified numeric loop in the current
guest frame. It emits no machine code and adds no instructions to serialized VBC.
The ordinary handler for each wire instruction defines the observable behavior.

## Discovery and admission

A taken backedge can trigger discovery when the scalar loop planner first
declines that site. An indexed read sequence can also execute the jump
itself. On the first committed backward jump at that site it asks the same
verifier to discover loops. A failed read leaves the opportunity open for
the next visit. The dispatcher can enter a cached plan later at a comparison
header. A configured baseline JIT excludes portable execution.

`verify_osr_loop_regions` checks the function against its typed facts and
bytecode digest. It resolves branches on decoded instruction boundaries.
The backedge scan visits candidates in increasing source order. A span is
eligible only if it starts after the last forbidden opcode seen through its end.
Filtering precedes the merge of overlapping and nested spans. The verifier
checks single entry, register kinds and liveness, including possible resumes
in the enclosing function. The portable interpreter consumes this same result.

Discovery remembers successes and misses within the admitted image.
The header bitmap can rule out a lookup. A hit requires the exact function
and byte PC, the current image and code slice, checked argument convention,
and the full, directly accessible frame at the top of the register file.
Image admission resets the cache. Its limits on visited functions and retained
steps are separate from verification scratch space and guest instruction fuel.

Stay in ordinary dispatch when tracing, counting, automatic differentiation,
task suspension, pending witnesses, receiver state or ownership observation
could distinguish an intermediate action. Preserve the outer dispatcher's
return boundary. Recheck these conditions at entry even on a cache hit.

## Plan representation

Lowering rejects the whole candidate on an unsupported operation. It also
checks every scalar source and destination against the physical frame and
the set of pinned owners before converting it to a one-byte slot number.
Root owners retain their physical register identity. A projected list handle
can occupy a temporary slot between a field read and an element read. It
retains the exact guest word for publication on partial exits. Scalar moves
forward checked values directly.

Two parallel arrays hold executable operations and resume PCs. There is
one entry per verified instruction in each array, including synthetic exits.
The execution cursor advances by index. The linker checks fallthrough PCs
and checks each jump against both the verified PC and the original relative
offset. A synthetic exit consumes no instruction. The interpreter reads the
resume table once, when it hands control back to ordinary dispatch. The wire
encoding and instruction accounting are unchanged.

The plan owns scalar literals, live input descriptions and view descriptors.
It holds no guest addresses, register borrows or boxed integer handles.
A constant pool load retains its module index and checks the bits of any
cached value when executed. Preserve signed zero. Current operations cover
scalar moves, literal loads, selected arithmetic and integer comparisons,
branches, checked list access, identity copies and trivial typed drops.
Calls, arbitrary cleanup and storage growth remain outside the plan.

## Straight-line blocks

The linker splits a verified loop at branch targets and control transfers.
Every store terminates the preceding read segment. A block covers up to
64 straight-line steps. The linker keeps the indexed operations for short
budgets, partial failures, wide literal indices and blocks that would save
no operations.

Each read names the most recent definition at that point. A compact address
selects an entry slot, a temporary result, a visit-local literal or unit.
The linker forwards moves, shares identical integer computations with the
same ordered inputs and keeps distinct constant-cache checks. Even a dead
computation that can fail has to execute. A typed retirement still counts
when another write replaces its value.

Each action carries its operation and bound operands. A direct array read
retains both the view index and the physical owner slot. A projected read
uses the resolved field handle and index. A repeated field projection or
element read can reuse its result only within the same block and with the
same view and ordered operand versions. Retain the first checked access.
Arithmetic, comparisons, projections and reads use scratch words. Type and literal guards
validate forwarded values without overwriting scratch. The scalar instruction
sequence remains available for partial execution and precise error reporting.

Before committing, check the work budget, all reads, arithmetic and the
total generation change per affected slot. Failure discards scratch and
replays from the block's first step in the indexed interpreter. No store,
PC movement or fuel charge can escape an unsuccessful block. Success
applies the precomputed dirty mask and the sparse retirement list. Write
each final slot once, with readers ordered before destructive writes.
Only cycles need simultaneous copies, and they can reuse result scratch
after all computed outputs have been consumed.

The linker may defer a final write until the register window is published.
Every read of that slot must follow a definition in the same block, every
definition must belong to a linked block, and every path that writes it must
leave the same recoverable source. Only unit, a literal or an entry register
never written by the plan qualifies. A skipped path leaves the dirty bit
untouched. Each retirement still charges its generation at block commit.
Before executing a partial or refused block, restore all dirty deferred
slots and disable deferral for the rest of the visit. A partial block might
otherwise expose an intermediate value different from its final source.
Apply the same restoration on exit, including a rejected store.

## Execution and publication

The dispatcher already charged the header. Bound a visit by available fuel,
the visit limit and the next observable cancellation or deadline poll.
If the first operation cannot run, dispatch it under that same charge.
After any progress, add only the remaining completed steps to the counter.
Resume at the first unexecuted wire PC. Each branch counts once, including
a taken backedge. A later guard failure preserves the completed prefix.

Seed the private register window from checked live scalar inputs.
Mark only executed writes dirty. A skipped definition leaves the original
physical value untouched. Refuse results that would require boxing or
unsupported floating-point handling before writing the destination.

Treat `DropTyped` as a write even when native code treats it as a no-op.
Read the pending value if dirty and the physical slot otherwise. Preserve
the typed work check and count each retirement separately from the final
value. Stop before a generation rollover. Publication applies the exact
retirement count even if a later definition overwrites the retired slot.

Record inputs may be direct owners or a single checked immutable reference
into an older live frame. Reject ambiguous packed generations and epoch
rollover. Validate the record type, layout, field position, element kind
and declared extent against the module and the actual managed list.
Decline a plan combining record views and stores. Require a matching local
`GetF` definition for each projected `GetE`, including in short blocks.
A jump target, block boundary or overwritten handle ends this guarantee.

List views require disjoint managed descriptors and backing allocations.
Pin owner registers against every scalar destination. Check access rights,
the live extent, element kinds and conflicting loans, including interior
addresses. Only the current visit retains owner identity and bounds.
Borrow each touched list for one read segment. End all read borrows before
a store. Take its index and payload from the private window. Recheck owner,
backing, write access, live extent, interior loans and the old element's
kind before writing. Only managed, fixed-extent scalar overwrites qualify.
Advance past the store only on success. A later read must see that store,
and a later failure must never replay it.

Keep scalar writes and pending retirements private across successful stores.
Only the list owner comes from the physical frame, and no scalar operation
can write it. On refusal publish the completed prefix and resume at the
unexecuted store. Ordinary exits, polling and fuel exhaustion use the same
publication boundary.

## Extending the instruction set or porting the interpreter

In a self-hosted port, represent the plan with immutable indexed data and
allocate the register window once per visit. Follow backedges iteratively.
Keep storage decoding, verification and execution separate. For each new
operation define its reads, writes, ownership transitions, observable costs,
possible faults and all resume PCs. Account for implicit destinations too.
Any operation that can replace storage, create a loan, invoke guest code or
suspend requires a new admission proof before it can share the current visit.

Use `portable_plan.rs`, `portable_execute.rs`, `portable_arrays.rs` and
`portable_dispatch.rs` as reference tests. Compare every fuel prefix with
ordinary handlers, including register bits, generations, epochs, stores
and the next PC. Exercise failures before and after a store, unexecuted
writes, foreign code and observer changes after warm-up. Confirm plan entry
separately from result equality. The optional `portable_steps` census counts
completed wire instructions and cannot establish whole-loop completion alone.

With `heap_census`, group `iteration_probes` by function and header. The
following counters describe the same successfully executed prefix.

| Counters | What they count |
| --- | --- |
| `portable_visits` | Dispatches that committed at least one operation |
| `portable_published_slots` | Distinct written scalar slots summed over those visits |
| `portable_move`, `portable_load`, `portable_nop` | Moves, literal loads and explicit no-ops |
| `portable_arithmetic`, `portable_compare`, `portable_branch` | Arithmetic, standalone comparisons and branches, including combined compare-and-branch |
| `portable_get`, `portable_set` | Successful array reads and writes |
| `portable_clone`, `portable_drop` | Scalar copies and individual retirements |
| `portable_blocks`, `portable_block_steps` | Committed blocks and original steps covered by those blocks |
| `portable_actions`, `portable_outputs` | Residual block computations or guards, and window writes including restorations |

When `iteration_losses` is zero, the sum of the ten operation counts must
equal `portable_steps`. Missing operation rows contribute zero. A pending
store that failed a guard contributes no store. A synthetic continuation
is free. Block coverage overlaps those ten counts. Count residual actions
and window writes separately from physical dispatches and frame publication.
The cost of a write, a guard and an arithmetic action can differ substantially.

## Local verification

With a private Cargo target directory, run the focused instruction, array,
retirement and dispatch tests on the same build.

```sh
cargo test --frozen -j 1 -p verum_vbc --features codegen,portable_loops,heap_census --lib 'portable::' -- --test-threads=1
```

Use a separate optimized build without the census for timing. Compare
identical program images and workloads, check outputs on every invocation
and keep first entries separate from repeats. Fewer physical dispatches
alone do not justify enabling this feature by default.

Measure the work inside the dispatcher as well. A physical dispatch can
already execute a scalar run, an indexed region or a whole portable visit.
Compare physical dispatch counts with logical instructions completed by
each executor. Attribute each visit's setup, operations, stores and final
publication to that visit. Include process CPU, elapsed time and allocation
traffic in comparisons. A stable live heap can still have substantial churn.
