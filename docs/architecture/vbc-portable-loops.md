# Portable execution of verified VBC loops

The experimental `portable_loops` feature of `verum_vbc` is opt-in.
It lets the Tier 0 table dispatcher run a verified numeric loop in the current
guest frame. It emits no machine code and adds no instructions to serialized VBC.
The ordinary handler for each wire instruction defines the observable behavior.

## Discovery and admission

A taken backedge can trigger discovery when the existing scalar loop planner
first declines that site. The dispatcher can enter a cached plan later at a
comparison header. A configured baseline JIT excludes portable execution.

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

Lowering rejects the whole candidate on an unsupported operation.
Each executable step keeps the wire PC and the sequential successor PC.
Branches use checked indices into the plan. Each target must agree with both
the verified PC and the original relative offset. A synthetic exit carries
the exact continuation PC and consumes no instruction.

The plan owns scalar literals, live input descriptions and view descriptors.
It holds no guest addresses, register borrows or boxed integer handles.
A constant pool load retains its module index and checks the bits of any
cached value when executed. Preserve signed zero. Current operations cover
scalar moves, literal loads, selected arithmetic and integer comparisons,
branches, checked list access, identity copies and trivial typed drops.
Calls, arbitrary cleanup and storage growth remain outside the plan.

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

List views require disjoint managed descriptors and backing allocations.
Pin owner registers against every scalar destination. Check access rights,
the live extent, element kinds and conflicting loans, including interior
addresses. Only the current visit retains owner identity and bounds.
Borrow a touched list for one read segment. End all read borrows before
publishing registers. Recheck the owner and use the ordinary checked
`SetE` operation. Advance past the store only on success. A later read
must see that store, and a later failure must never replay it.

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
