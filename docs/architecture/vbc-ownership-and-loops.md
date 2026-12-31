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
In Verum the location of a register in a linked projection is invariant
for a given frame layout. The linker records each occurrence once. The
abstract graph can remain shared across layouts. Heap addresses, borrow
authorization and branch outcomes stay local to each execution.

The [wide frame tests](../../crates/verum_vbc/tests/interpreter/indexed_wide.rs)
rebind a graph with colliding register numbers and different input
orders. A refused preview must leave the frame untouched, including
slot generations. The same condition applies when the caller's
destination aliases an argument.

Measure linking time, bytes per plan, probes per executed edge, committed
steps, fallback counts, and the cost of the first and repeated entries.
Charge the additional table to cold callers. Require evidence that the
changed path ran before attributing any workload result to this change.
Compare identical application inputs and outputs on UHM, routes and the
129-document workload, including a short script that never enters a loop.
Reject the optimization on any difference in observable state, even when
the numeric return value agrees.

## Composing nested iterator loops in VBC

### What the linker establishes

In `scalar_run/indexed_reads/graph/closed.rs`, `Projection::link` binds the caller, frame width, iterator result, condition, payload and index to a particular `FrameSlots` layout. It checks register conflicts and protects the roots of indexed reads. Each block consumes its own row in SSA input order, followed by retirements, outputs, the call destination and positional arguments. Narrow frames use register numbers directly. Wide frames retain positions for each occurrence, including repeated arguments. Rebinding replaces the mapping. Failed method validation revokes the old projection.

A linked call fixes operand positions. On the selected path, `Flow::preview_closed` checks the live target and accounts for the callee's actual steps and frame changes. A linear floating-point continuation supplies its own resume PC and retired registers through `Plan::linear_exit`. A prefix ending before the latch can give way to a complete closed graph when `covers_linear_tail` establishes coverage without calls.

### Where the parent stops

In `transient/consumer.rs`, `Body::cycle_bounds` locates the binding and latch. The child's `New` starts a separate owner lifetime. The child's `TryBegin` and inner backedge violate the flat control flow required by `Body::cycle`. Independently, the decoder used by `Flow::link` excludes `New`. A child can therefore execute separately while the parent remains in ordinary dispatch.

The child's normal exit drops its receiver, executes `TryEnd` and jumps over the drop-and-rethrow handler. The jump target is the parent's resume PC. In `owner_store_journal.rs`, the parent needs the updated accumulator, the outer index and the staged list contents there. It must retain its own handler and cursor. The child's receiver and result must be dead. Replacing the parent's layout or access mask when entering the child could redirect a live value to a colliding register.

### Next admission step

Promote the structural checks in `tests/interpreter/step_capture.rs` into a shared boundary check. Require a unique constructor entry, verified cleanup on each exit and no external jump into either lifetime. Bind the parent prefix, child and parent suffix to a common layout. Reject conflicting lifetimes and excess lanes before preview. Keep addresses and target checks local to each preview.

Use a shared shadow and ordered store journal. Require exact instruction charges, cancellation checks, frame capacity, owner allocation order and CBGR generations before publishing. On refusal, preserve prior commits and resume ordinary dispatch at the paid instruction boundary.

Compare against counted dispatch using `nested_cycles_keep_their_own_entry_latch_and_unwind_edges` and `nested_commits_preserve_prior_stores_on_a_late_child_budget_miss`. Add a positive assertion at the parent commit to distinguish composition from a child running alone. Exercise colliding wide registers, an expired generation and a late budget miss.

## Dropping a flat Map in the VM (T6652)

The interpreter selects this path when the declared standard `Map<K, V>`
and a live flat VM header agree. Both header layouts share the length,
capacity and backing fields. Before consuming the source register,
`DropTyped` checks the bucket allocation, counts occupied pairs and rejects
duplicate ownership of the header or buckets within the same traversal.
The work budget covers the map visit, its final release, each occupied key
and value, and their nested cleanup. Even ignored leaves count at preflight.

The VM queues the final header release below the entry work. It revokes
slot projections, marks the backing field with `Unit` and frees the buckets
before calling guest destructors. This distinguishes an in-progress drop
from an empty constructor. After entry cleanup, `PendingDrop` checks the
live address, allocation generation and epoch, header layout and detached
fields again. A changed owner must survive the stale release request.

### Regression contracts

The [typed destruction tests](../../crates/verum_vbc/tests/interpreter/typed_drop_records.rs)
specify the following transitions.

| Test | Initial state and expected outcome |
| --- | --- |
| `flat_map_queues_its_own_header_after_the_last_payload` | An empty or populated map survives insufficient work intact. With enough work the heap returns to baseline and a pending throw survives. |
| `flat_map_repeated_typed_text_copies_release_only_their_own_storage` | Dropping successive copies preserves the original text and its slot projection until the source drops. |
| `flat_map_rejects_a_second_owner_before_detaching_any_bucket` | Tuple fields sharing a header or buckets must fail before either loses storage. |
| `nested_list_map_drop_charges_each_owner_and_payload_before_consuming` | A tuple containing a bridge-backed list of maps requires the full nested budget before any release. |
| `owned_list_may_not_claim_a_map_bucket_array_in_either_field_order` | A list claiming hash buckets as its buffer must fail regardless of field order. |
| `map_payload_destructor_cannot_recursively_consume_its_parent` | A payload destructor trying to drop its parent must raise a panic while outer cleanup still retires the original allocations. |
| `flat_map_detached_for_payload_drop_rejects_reentry_and_a_changed_owner` | A detached map rejects another drop or insertion. Changing its allocation epoch or installing new buckets invalidates the queued release. |

The [method test](../../crates/verum_vbc/tests/unit/map_slot_extent_tests.rs)
`get_or_insert_retires_old_buckets_and_rejects_a_detached_map` requires
projection revocation on hits and misses, length growth only on insertion,
release of replaced buckets and refusal to allocate for a detached map.

### Limits

- Source-layout maps and native code retain their own destruction paths.
- Each traversal has its own budget and ownership set. A guest destructor
  can change a later field after preflight. Cleanup provides no rollback
  across callbacks or general proof that arbitrary aliases cannot escape.
- The list control covers bridge-owned storage. It gives no authority to
  release an arbitrary VM buffer based on its size or absence from roots.
