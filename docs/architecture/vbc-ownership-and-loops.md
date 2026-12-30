# Ownership and register assignment across loop edges

This design targets T6652 and T6534. The running interpreter still has
paths that retain private allocations and look up the same registers on
every iteration. The experiments below have separate acceptance criteria.
Either change must work with the native tier disabled.

## A measurement that distinguishes two costs

The Density7 fixture in `crates/verum_vbc/tests/for_int_range_lowering.rs`
builds a record with two fixed arrays of 49 floating-point values. The
caller updates its diagonal and makes two read-only calls. Only a number
escapes. This is a small controlled computation. It does not measure
the full UHM application.

On the local arm64 debug harness built from `b5872e6a1` plus the VBC
changes in T6876, seven pairs of fresh VMs alternated the order of
`Disabled` and `AllowNative`. Each VM loaded the same serialized image
and executed 17 entries without resetting its heap. All 238 results
matched the expected floating-point bits. The last native series ended
with 102 additional objects, 27,200 additional requested bytes, 34 native
returns and zero deoptimizations. An earlier trace found the same retained
counts with both policies. It attributed 432 bytes per entry to growth of
the negative-seeded array and 1,168 bytes to two final descriptor and
backing pairs.

The producer now tracks the most recent scalar definition through copies
and unary floating-point instructions (`4f2c5f7f9`). A cached value can
override a constant-pool entry. An intervening integer write can replace
a float. Either case invalidates this proof. The interpreter still executes
the unary operation and checks ownership before retiring replaced storage.
The positive, shadowed, truncated and exposed-storage cases are in
`crates/verum_vbc/tests/array_owner_observations.rs`.

An arm64 debug comparison ran 11 alternating pairs of the same experiment.
Each build returned the expected bits (`4614236885403818574`) on all
2,618 entries. The table shows increases since image instantiation under
both policies. Bytes are the VM heap's allocation counter. Process RSS
also includes the interpreter, code and allocator caches.

| Measurement | Before | With float provenance |
| --- | ---: | ---: |
| Retained objects per entry | 6 | 4 |
| Retained bytes per entry | 1,600 | 1,168 |
| Retained objects after 17 entries | 102 | 68 |
| Retained bytes after 17 entries | 27,200 | 19,856 |

To reproduce the retention check, compile the fixture once and serialize
the interpreter cache. Instantiate a fresh VM for each policy with timeout,
instruction limit and counting disabled. Record `heap.object_count()` and
`heap.allocated()` before the first invocation and after entries 1, 2, 5,
9 and 17. Check the result bits on every invocation. The native-enabled
run on arm64 must record 34 native returns and zero deoptimizations at
entry 17. The final VBC build at `5878d5ac9` reproduced the new counts.

The identical retention on these two paths directs the next experiment
to construction and ownership transfer in the caller. Optimizing the two
callees alone leaves those obligations in place.

## First-call ownership across a return (T6652)

The second Density7 experiment uses
[`float_method_abs_sqrt_direct_lowering_and_jit_record_plan_retention_parity`](../../crates/verum_vbc/tests/jit_baseline_prototype.rs).
Here a function returns a record with two arrays to another frame.
The caller lends it to readers and finally drops it. The single-use proof
previously needed the dispatch history of every caller site. On first
entry the readers had no such history, so the VM retained both array
owners and both backings. A cold branch can leave a site unobserved
indefinitely.

Plan construction now uses the ordinary route selector to establish the
positional argument convention for locally resolved calls. The proof
covers cold branches, handler entries and nested readers. A remapped
target still needs the observed dispatch check. The verifier admits a
dense prefix of a particular image, so the plan keeps the largest required
function ID and a list of unresolved sites. The temporary work list of
loans is discarded. Changes to the active image, pending witnesses and
observed execution can invalidate the plan. Retirement checks the slot,
allocation identities, CBGR metadata, projections and element tags again.
The array checks share one authenticated pair of headers within each
validation, with no intervening guest code.

On macOS arm64 the release comparison used `d24b6d31d` as the control.
Both executables decoded the same source fixture with SHA-256
`64558db9334741f0214f42d1c965daad45531e8dacc92cb0738c051603cb127a`.
Each policy ran batches of 1, 10, 60, 120 and 120 iterations in one VM.
The control retained four objects (1,168 bytes) from the first batch.
With the changed plan every batch ended at zero live objects and the
final allocation and free counters both read 4,043. Eight alternating
pairs agreed on every result bit and recorded no deoptimizations.

| Median process CPU per iteration across the last two batches | Control | Changed plan |
| --- | ---: | ---: |
| Interpreter | 90.50 µs | 91.25 µs |
| Native execution allowed | 6.06 µs | 5.98 µs |

The direction of the timing differences varied between pairs. These
measurements establish retirement on the first invocation. They leave
the allocation count and the cost of interpreting the arithmetic loop
as separate optimization targets. The benchmark excludes CLI startup,
image loading and the full UHM matrix calculation.

## Transfer the obligation with the value

[Rust drop elaboration](https://rustc-dev-guide.rust-lang.org/mir/drop-elaboration.html)
tracks initialization along paths through aggregates.
[MLIR buffer deallocation](https://mlir.llvm.org/docs/OwnershipBasedBufferDeallocation/)
propagates responsibility for storage across block boundaries and
simplifies alias checks before lowering. [Lean](https://lean-lang.org/doc/reference/latest/Run-Time-Code/Reference-Counting/)
and [Perceus](https://www.microsoft.com/en-us/research/publication/perceus-garbage-free-reference-counting-with-reuse/)
exploit exclusive access to reuse storage. Verum can use the same
last-use information while retaining its existing ownership rules.
No tracing, new reference count or scan at a polling point is required.

1. At lowering, associate each fresh allocation with its defining
   instruction and body identity. A list header and its backing have
   distinct lifetimes. Track which backing the header owns after growth.
   A successful replacement retires the old private backing. On failure
   the original owner remains responsible.
2. When an owning store succeeds, move its cleanup obligation to the
   destination field. Keep the physical record arity and field index.
   For a copied field, the destination owns the copy. For a reference
   field, preserve the borrow. A parameter-level ownership fact alone
   cannot establish which of those events occurred.
3. Across a join, retain the facts common to all predecessors. An
   initialized field on only one incoming edge needs an edge-specific
   cleanup or an initialization flag. At a loop backedge carry only
   surviving definitions. Distinguish a fresh definition in a reused
   slot from the value it replaced.
4. At a return, throw or interruption, distinguish a completed transfer
   from a pending write. Preserve source destructor order and observable
   instruction charges. Require a live CBGR identity and valid loan state
   before reusing storage. An interrupted frame can still own that storage.
   Missing evidence keeps the ordinary typed operation.

The decisive mixed-field case borrows the first array and transfers the
second. A compacted list of present owners would renumber field one to
field zero. Reverse the fields, retain an external reference, mutate the
copy, interrupt before and after the store, and check the old reference,
the returned value and exactly one retirement of each private pair.
Also run a variant with two references to the same backing.

## Resolve register locations once per layout

[LuaJIT's loop optimizer](https://github.com/LuaJIT/LuaJIT/blob/v2.1/src/lj_opt_loop.c#L19-L85)
separates invariant computations from loop-carried SSA values.
For Verum, begin with a narrower invariant. Once a projection is linked,
its physical registers already have stable positions in `FrameSlots`.
Wide frames currently probe for those positions again during execution.

Store each bound position with the projection. Share the abstract graph
across layouts and bind each layout separately. Never cache heap addresses,
borrow authorization or branch outcomes in this mapping. In particular,
rebind the same graph on both narrow and wide frames with colliding low
bits and a different order of incoming registers. Compare every written
slot and generation. A refused preview must leave the frame untouched.

Measure linking time, bytes per plan, probes per executed edge, committed
steps, fallback counts, and the cost of the first and repeated entries.
Charge the additional table to cold callers. Require evidence that the
changed path ran before attributing any workload result to this change.
Compare identical application inputs and outputs on UHM, routes and the
129-document workload, including a short script that never enters a loop.
Reject the optimization on any difference in observable state, even when
the numeric return value agrees.
