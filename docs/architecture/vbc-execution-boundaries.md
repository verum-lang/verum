# Where a VBC execution plan should start and stop

This is a design and measurement record for T6534, T6369 and T6605.
The [existing lowering](vbc-executable-lowering.md) and the reference
interpreter remain authoritative. The proposed continuations, cross-frame
loans and archive references below are open work.

## Distinguish the three paths

* A fresh process with an empty application cache compiles the application.
  Time archive selection, member decoding, type registration, body
  relocation, checking of application modules, publication and execution
  separately. Parsing time alone misses most of the compiler.
* A new process using a populated cache validates the application image,
  prepares dispatch, installs the VM, runs constructors and enters the
  application. Include process startup, stdout and teardown in user latency.
* Re-entering a live VM isolates execution and incremental retention. Keep
  process peak RSS, registered guest heap bytes, cumulative allocations and
  thread-local scalar slots separate. A registered object may still be live.
  Neither release eligibility nor an RSS reduction follows from its count.

The observations below use macOS arm64, a release CLI at `d95e6bfb3`,
and separate optimized measurement executables. The repeated-entry probe
at `7a0bea865` includes a later ownership fix. Its four-phase loader omitted
the CLI's dispatch preparation. Compare entry counters in that series,
and use the [five-phase measurement](vbc-execution-path.md) for new
admission work. Background compilation and host scheduling affect elapsed
time. Single traces here locate work and do not estimate speedup.

## Admission before execution

On the 302-route input, the compiler started with 47 requested names and
reached 1,357 qualified names. It decoded 43 archive members holding
32,411 functions and kept 19,205. Names, declarations and executable
functions are different populations. A trace charged 3,563 ms to lazy
application, including 1,712 ms of decoding and 818 ms of body merging.
User code generation took 79 ms. In the resulting image the two descriptor
tables took 16,891,125 of 22,372,183 decoded bytes. Sharing only the
instruction stream would still leave these tables on the critical path.

In [archive selection](../../crates/verum_compiler/src/archive_ctx_loader.rs)
separate a candidate's declaration and dispatch surface from its body.
Assign an immutable identity to each qualified provider and its type and
callable signatures. Resolve references in the admitted dependency graph
before interpreting an operand. Keep project-local relocations and
invocation-specific state outside shared bytes. A reached declaration can
need a signature without an executable body. A dynamic receiver can require
bodies not called directly. Neither an equal byte sequence nor a trace of
executed functions establishes reachability.

Compare no imports, a small application, and one edited module in a large
project. Record bytes actually read, decoded and copied. Reject a different
provider with matching numeric IDs, changed signatures, duplicate targets,
invalid offsets and initialization cycles before entry. Pin the reference
image and test offline replay. If admission gets cheaper only by moving
work into constructors or first calls, charge that cost to the new path.

The routes and outline images shared 19,194 function names and 44,024
strings, but only 139 strings kept their local ID. No full function
descriptor matched. In two variants of the 96-module project, 2,305 of
2,401 bodies matched, while only one descriptor did. Put local offsets
and ID translation in a side table, including a versioned description of
the referenced archive. A hash of the serialized descriptor is a poor
reuse key even when a body and signature are unchanged.

For a 96-module calibration project checking took 3,598 ms and code
generation 469 ms in one trace. Instrument checker creation, declarations,
body checking and destruction independently. A prelude cache hit says
nothing about the cost of copying its contents.

### Replaying a provider in the project's local ID space

The decoder records each instruction boundary before remapping. The
[relocation writer](../../crates/verum_vbc/src/bytecode/relocation.rs)
emits non-control operands once and leaves one byte per
displacement. Expanding a site can only increase the magnitude of the
displacements spanning it. After the widths stabilize, the writer moves
the intervening runs backwards within the output buffer. This permits
the linker to append a body without allocating a second output buffer.
A declared nonempty range outside the input fails linking. Empty forward
declarations remain valid.

A separate [replay probe](../../crates/verum_vbc/tests/unit/archive_body_links.rs)
measures the possible saving in a project cache. Use the runtime archive
that supplied the application images. Pass an OS path list of the actual
cache entries, including an application with no mounts. The test accepts
uncompressed VEX1 and length-prefixed LZ4, and independently validates
each image before comparing bodies.

```sh
VERUM_TEST_ARCHIVE="$archive" VERUM_TEST_PROJECT_IMAGES="$images" \
  cargo test --locked -p verum_vbc --no-default-features \
  --features compression,table_dispatch,ffi,codegen,heap_census \
  --lib archive_body_links -- --include-ignored --nocapture
```

First locate a unique provider by versioned definition digest, implementation
scope, owner, spelling and frame shape. These filters only nominate bodies.
Walk corresponding instructions with the linker's visitors for named operands
and typed IDs. Each provider member has distinct string, function, constant,
protocol and type namespaces. Even a numerically unchanged operand constrains
the rest of that member. Reject conflicting proposals without modifying the
accepted map. Accept a candidate for counting only when canonical encoding
under this map exactly reproduces its entire linked byte range, including
branch offsets. Each accepted range is disjoint. This greedy selection runs
in project slot order and makes no assertion of optimality.

For an arm64 macOS run, the archive contained 587 modules and 53,424
nonempty bodies. The application images below came from the release CLI
at `d95e6bfb3`. The fresh archive from `8491c033e` was byte-identical.
Each of the routes and outline scripts mounts the prelude and a file reader.
A larger data file did not change either count.

| Input | Nonempty bodies | Identical | Rebased | Instruction bytes | Model bytes | Saving in decoded image |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| No imports | 1 | 0 | 0 | 11 | 11 | 0% |
| Routes | 19,195 | 1,150 | 17,464 | 3,446,021 | 219,202 | 14.42% |
| Outlines | 19,209 | 1,151 | 17,478 | 3,448,253 | 218,814 | 14.32% |
| UHM, eight modules | 11,486 | 549 | 10,514 | 2,068,456 | 109,763 | 14.43% |
| Calibration, 96 modules with calls | 2,401 | 0 | 0 | 108,859 | 108,859 | 0% |
| Calibration, 96 modules inlined | 2,401 | 0 | 0 | 175,796 | 175,796 | 0% |

Model bytes include all remaining local bodies, a varint triple per reference
(destination slot, provider member and source slot), and changed translations
per member (member, count, then pool tag and two varints per pair). For routes
these parts cost 56,007, 94,109 and 69,086 bytes. The model excludes outer
framing, archive and ABI commitments, compression, and lookup structures.
The application still contains full bodies. The probe infers the mapping
from two validated programs. Production must instead obtain it from the
compiler, check signatures and initialization order, and pin the provider
before admitting a reference. Reusing bodies alone leaves most of the
descriptor decoding cost and the entire no-import path untouched.

## Loop continuation instead of individual calls

On the eight-module UHM workload, the entry retired 555,047,650 logical
instructions. A separate eight-second sample of the main thread yielded
6,476 observations. Counting stacks once gives the following partition.

| Stack category | Samples |
| --- | ---: |
| Iterator without indexed reads | 1,219 |
| Indexed reads within iterator | 743 |
| Indexed reads outside iterator | 300 |
| Bound method outside those paths | 364 |
| Other method calls outside those paths | 314 |
| Dispatch itself and inlined code | 957 |
| Remaining paths | 2,579 |

The sample used the earlier image built at `f633099b6`. Its 2,491 observed
site rows matched the later image byte for byte, including the hit counts.
202 logical steps were outside the instruction hook. Stack counts,
instruction counts and elapsed time have different denominators.

Two read-only loops account for 3,430,000 and 1,960,147 completed rounds.
Their headers bind a method receiver. The current scalar loop builder
cannot include that operation. The existing fast paths for the iterator
and indexed reads can still return to method dispatch once per round.
Within indexed reads, 406 observations included storage resolution and 327
included object lookup, with 295 in both.

Lower a checked control-flow region with a guarded call edge. Select the
actual callee, receiver mode and return convention. Carry the cursor, live
accumulators and storage identities on the back edge. Hoist a storage
check only while all paths preserve its owner, generation, extent and
alias discipline. A write, an unknown observer, a nested call or ambiguous
control flow requires an explicit invalidation or exit.

The two successful round charges were 63 and 38, including 19 for cursor
advance. The empty cursor costs 14. The 255-step poll window admits at
most four and six complete successful rounds when aligned. The observed
trips were seven and 49. Use a resumable continuation, with a map from
each exit to the precise frame, instruction, live values and logical count.
After a cursor store and before constructing the result, resumption must
preserve the advanced cursor without advancing it again. Never extend the
poll interval to make a trip fit.

Start with whole rounds inside the current budget. Execute a straddling
round through ordinary dispatch. The empty branch and final consumer
also need their own charges. Even an elided variant allocation can advance
a heap generation and change allocation counters. A register rollback
alone cannot undo it. Check the commit preconditions before that action
or publish at its exact boundary. For seven 63-step and 49 38-step rounds,
enumerating all 256 starting phases with a poll allowed at the head gives
5–7 and 41–43 complete rounds inside windows, respectively. These are
model bounds, not observations from a new executor.

Differential tests must exercise all 256 initial phases, empty ranges,
both return arms, failed guards, aliasing writes, exceptions and each
partial budget. Compare the first unexecuted PC, cursor, live registers,
trap location, counters and observable writes. A shorter instruction trace
without matching intermediate state is insufficient.

### Carrying values across a projected call (T6534)

The executable graph now links a verified cursor update, a private return,
its caller projection, indexed loads and an optional arithmetic continuation.
The link is specific to the caller's four incoming registers. A different
edge at the same byte offset may use the read plan without inheriting that
link. The serialized VBC and the logical instruction budget stay unchanged.

During one uninterrupted batch, two banks of 64 tagged words alternate.
One bank holds the last complete result while the other evaluates the next
turn. A transfer list maps each carried input to its reaching definition.
An invariant mask permits reuse of scalar inputs, constants and expressions
whose operands are stable. Field and element reads remain dynamic. The
four incoming registers and destinations outside the write mask publish
immediately. A redefined storage root or a loop-carried integer index
prevents this optimization.

| Exit | State visible to the ordinary executor |
| --- | --- |
| Next turn fails before its indexed prefix can commit | Restore the previous bank's delayed destinations. Keep the charged cursor update and projection. |
| Only the arithmetic continuation misses | Restore delayed destinations before overlaying the new prefix. Resume at the first unpaid opcode. |
| Successful batch exit | Publish the final delayed destinations once and discard both validity masks. |
| New storage epoch | Recheck the projection with fresh storage information and end the loan. |

The VM can reuse the allocation on a later entry. No bank contents carry
authority across entries. With `heap_census`, an `IterationRun` records
`carried_turns` only when a new committed image replaces a pending one.
`forwarded_lanes` counts its input transfers and `saved_writes` counts the
frame stores that the replacement avoided. Measure CPU time separately
with these counters disabled. A complete turn at the end of a batch may
still require all its stores.

### Linking the empty successor of a register loop

The first private group still has to pass all the checks above. When the
next comparison takes the other edge, publish the completed turns and
restore the header first. The exit reads the flag from the live receiver.
It uses the producer's existing flag paths and links the selected empty
constructor to its own return, register retirement map and caller's
`IsVar`. An inclusive last value, a second observer or an unavailable
proof leaves execution at the restored header. No completed store is
repeated.

The exit charges the binding, two field reads, comparison, branch, selected
arm through construction, return and tag test. The caller's `JmpIf` is
still unpaid. The exit has a single publication point. It checks fuel
and allocation limits and shares the scalar executor's deadline check
when crossing a poll. An installed cancellation source or an unarmed
configured timeout requires the ordinary poll at that boundary. Tests
cover [all 256 poll phases and the next PC](../../crates/verum_vbc/tests/interpreter/iteration/terminal.rs).

In a heap census, `terminal_committed` is a subset of `producer_branch`.
Count each such return once in addition to projected turns when reconciling
elided method frames. A folded return need not avoid an allocation if the
ordinary path already elides its constructor.

### Ownership across witnessed calls

A materialized iterator result can outlive the projection if its payload
is used by a method. Track the actual selected witness, receiver, arguments,
destination and possible observers through that call. Recheck owner identity,
slot and object generations, epoch and exclusivity before retiring the
wrapper. Preserve the payload and any newer value in the result slot.
An unproved selection or exceptional transfer invalidates the permission.

Ordinary calls and normal typed destructor execution have separate scopes
for this proof. A nested synchronous call can suspend an ancestor's state.
It cannot inherit the destructor's permission. Interrupted entries retain
their exception policy. See the [witnessed return and throw tests](../../crates/verum_vbc/tests/transient_variant/witnessed.rs).

## Lifetime and representation

Two independent bounded caches used to lose a constructor or field plan
when an unrelated site occupied its slot. Keying both by the complete site
reduced growth per repeated UHM entry from 885,776 bytes in 3,037 objects
to 1,016 bytes in seven objects. Eleven increments after the first call
in one VM were identical. The remaining objects accounted for 584 bytes
in the entry, 200 in the sigma computation, 152 in a library array, and
80 in two iterator results. The workload still makes 11,874,479 allocation
requests per entry. Treat lifetime correctness, allocation traffic and
execution throughput as independent gates.

| Second invocation | Registered growth | Byte descriptors and private inline copies | Split arrays |
| --- | ---: | ---: | ---: |
| 19,321 routes | 14,269,828 B | 8,603,675 B | 3,461,240 B |
| 129 documents | 8,687,242 B | 4,290,105 B | 1,048,760 B |

Derive a read-only byte range from the verified text owner. Keep inline
bytes alive across borrowed calls. Preserve bounds, UTF-8 byte offsets,
embedded zeros and the lifetime of every escaping slice. Materialize the
ordinary carrier before an escape or an unknown call. A split using one
byte already avoids building a general search table. Its byte scan alone
accounts for 22,516,494 and 31,567,660 logical steps respectively.
Measure scan cost separately from allocating output slices. Any byte-search
primitive needs a registered operation with both interpreter and direct
native lowering under the [intrinsic contract](intrinsic-dispatch-contract.md).

Routes also appended 77,555 boxed words outside the guest heap. Replaying
the raw and masked hash computations predicts 77,554 publications and
only 191 distinct words. One delta remains unattributed. Deduplication
alone cannot bound an all-distinct stream. Keep wide integers unboxed
through arithmetic and checked call transfers until they escape. Test
signed and unsigned extrema, repeated and distinct words, an over-capacity
cycle, colliding low bits and values retained by older frames. A cleared
table with live handles is a correctness failure.
