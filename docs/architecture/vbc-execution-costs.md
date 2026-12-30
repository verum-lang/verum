# Where VBC execution spends time

T6279 · local release 81 · macOS arm64 · 26 December 2026

For the implementation and the follow-up experiment, see
[VBC register placement, call resolution and scalar execution](vbc-execution-path.md).

The first two candidates for the interpreter are **reuse of protocol lookup
evidence** and **removal of redundant argument and result traffic**. The
former addresses a real scientific workload. The latter survived both a
source-level experiment and a controlled change to the emitted instructions.
They can proceed independently. Neither requires LLVM at script startup.

There is a separate large charge on an empty project cache and after a
one-file edit. Measure it independently of steady execution. See the
[startup investigation](script-startup-analysis.md) and the
[execution design](vbc-execution-and-startup.md). These results concern the
measured binaries. No optimized production interpreter is claimed here.

## Which route did the program take?

The 97-file calibration application has 96 modules, 96 channels, 24 stages
per channel and 16,384 input stamps. Each stage branches on a threshold
then adjusts its input. The workload makes 37,748,736 leaf calls and
1,572,864 calls of the enclosing readings. It deliberately stresses short
calls. A second, independently developed scientific project exercises
iterators, structures and generic dispatch. Its input is private.

Each sample starts a fresh process. A host gets its own home and project.
The OS file cache stays warm. Clean means empty application cache. Repeat
is the median of three launches with the same inputs. Edit changes one
leaf. The last launch reuses the edited files. Order rotates across phases.
Only Verum has an asserted cache route. There is one observation each of
clean, edit and repeat after edit per run. CPU is child user plus system
time, including concurrent runtime work. Elapsed includes launch, setup,
execution, I/O and exit. These metrics answer different questions.

| Host | Clean CPU, ms | Repeat CPU, ms | Edit CPU, ms | Repeat after edit CPU, ms | Repeat elapsed, ms |
|---|---:|---:|---:|---:|---:|
| Verum 0.1.0, interpreter | 33,546 | 8,965 | 31,984 | 8,993 | 11,944 |
| CPython 3.12.8 | 1,964 | 1,868 | 1,838 | 1,914 | 2,168 |
| Node 24.13.0, --jitless | 839 | 865 | 863 | 903 | 1,152 |
| Node 24.13.0, default | 388 | 402 | 372 | 370 | 222 |
| Bun 1.4.4 | 374 | 479 | 394 | 563 | 226 |
| Deno 2.9.8 | 287 | 264 | 270 | 316 | 182 |

All 36 exits and outputs matched, including the change from 332542 to
348926. For each channel the odd multiplier visits all 1,024 residues in
one period. Summing those independently over 16 periods checks the first
answer. The edit increases the sum by 16,384. The Node controls share
executable and source hashes. The [V8 JIT-less
mode](https://v8.dev/blog/jitless) provides an interpreter control. It
changes runtime behavior beyond the optimizing compiler. The ratios of
4.8 to CPython and 10.4 to Node with JIT disabled are whole-process CPU
ratios on this application. They cannot identify the cost of a VBC opcode
or predict results on a server, another architecture or a different mix of
operations. An earlier five-host run passed 30/30 with Verum at 8,348 ms
CPU on repeat. There was appreciable host contention throughout.

Verum reported `ProjectInterpreter` on clean and edit and
`ProjectCachedVbc` on all four reuses. Peak RSS was 1,533 MB clean, about
282 MB on repeat and 1,590 MB on edit (decimal). Editing one file restored
most of the first-run cost. The 24.6 s CPU difference between clean and
repeat includes all route differences. It cannot all be assigned to the
standard library. A baked library and a cached linked application solve
different problems. Attribute invalidations separately for definitions,
exported signatures, optimized callers, relocation and application assembly.

## Two different profiles inside the same VM

On the seven-file scientific application (3,078 lines, 10,000 states),
a clean run used 80.235 s CPU. A separate unprofiled cache hit used
75.632 s CPU, 101.315 s elapsed, 1,052 MB peak RSS. Its first bytes of
output arrived at 3.228 s. Both runs produced the same checked 742 bytes.
A single pair is weak evidence about startup, but the hit still performs
substantial work. Unprofiled repeats of the 97-file project on the same
unstripped image took 8.409 s median CPU.

Separate profiled replays used macOS `sample` every 2 ms. Count only
stacks under the VM dispatcher. One arithmetic window supplied 1,695
stacks. Scientific windows supplied 2, 2,389 and 2,374. The two-stack
window fell below the preselected minimum of 200 and is excluded. The
parser rejects mismatched executable UUIDs, intervals, duplicate reports,
unsymbolized Verum frames and malformed trees. Use separate files for each
workload. A UUID cannot establish that two runs used the same input.

| Stack contains | Scientific, of 4,763 | Arithmetic, of 1,695 |
|---|---:|---:|
| Bound protocol resolution | 2,021 (42.4%) | 0 |
| Owner lookup | 1,267 (26.6%) | 0 |
| Implementation selection | 626 (13.1%) | 0 |
| Generic witness resolution | 437 (9.2%) | 0 |
| Declared value copy | 378 (7.9%) | 0 |
| Typed drop | 372 (7.8%) | 206 (12.2%) |
| Frame parameter convention | 35 (0.7%) | 117 (6.9%) |
| Direct and related call handlers | 115 (2.4%) | 180 (10.6%) |
| Move handler | 62 (1.3%) | 140 (8.3%) |
| Dispatcher as terminal symbol | 255 (5.4%) | 401 (23.7%) |

Rows overlap. Each symbol group counts at most once per stack. Owner
lookup and implementation selection can be inside protocol resolution.
The terminal symbol includes inlined work. The deepest recognized region
in the JSON is a separate partition that also includes unknown callees.
None of these measurements isolates indirect branch cost, hardware cycles,
call frequency or guaranteed savings. Protocol resolution accounted for
1,034/2,389 and 987/2,374 in the two useful scientific windows.

The saved scientific image has 40 iterator binding sites in the sampled
application namespace with an instantiated receiver and a qualified
`Iterator.next` selector. Eight bodies have the name `Range.next`.
Static names alone cannot tell us which of them executed. The current
[bound cache](../../crates/verum_vbc/src/interpreter/bound_cache.rs)
requires a concrete receiver, no explicit protocol and no witnesses.
Applied receivers therefore continue through the full resolver.

## What did the compiler ask the VM to do?

A diagnostic decoder verified the compressed project cache digest and
length, decoded the validated module and traversed function byte ranges.
All 2,304 leaf functions used seven registers and 49 bytes for 15 static
instructions. Each of the 96 reading functions used 76 registers and
414–440 bytes for 105 instructions, including 24 calls, 50 moves and 24
typed drops. In this image, each stage call was immediately preceded by
two moves. Each taken arm of the callee moved the result through two
registers, then through another register at the join before returning.

The control-flow model counts each branch over the 1,024 input residues
and scales by 16. It reconstructs the checked result. For the entry body
and its callees, the model predicts 570,104,846 logical instructions.
195,035,139 moves and 75,513,859 typed drops account for 47.46% by count.
A handler can consume several logical operations. The sum of encoded
widths along the trace (2,047,195,185 bytes) is neither executable size
nor measured memory bandwidth. Constructors and host code are outside
this count. Timing evidence is needed before removing work.

### Change source shape while keeping the computation

The script test uses 16 channels, 8 stages and two sizes, 8,192 and 32,768
stamps. Each of three versions at each size starts with its own empty home.
Six repeat rounds visit the six orders of the variants. All 42 launches
passed independent answer, route and exit checks. Within each round take
large minus small CPU time and divide by the 3,145,728 extra stage
evaluations. Difference these slopes within the same round before taking
the median.

* Inlining the short leaves saved 77.94 ns per extra stage (73.46–82.05,
  positive in 6/6 rounds). A separate pilot gave 77.00 ns.
* Also inlining their callers saved −0.72 ns per stage (−12.57 to +4.96,
  positive in 2/6). The second transformation has no consistent advantage.
* This experiment includes changes in code layout, live values, register
  pressure and preparation. It supports a small-leaf experiment with a
  growth budget. It does not justify unconditional inlining.

### Change VBC shape while keeping the interpreter

The [five forms](../../crates/verum_vbc/benches/dispatch_microbench/branch_program.rs)
start at 123, subtract 7 above 511 and add 5 otherwise. All perform
200,000 steps including a typed drop of the pivot on every step. An
instrumented untimed execution checks 83,301 subtractions through the
instruction total, calls and returns. Each timed execution checks 511,
empty frame stack and correct register top. The runner resets before
starting the clock. Independent short-prefix tests at steps 80, 81, 85
and 86 distinguish neighboring thresholds that produce the same final
answer. Two warmup rounds precede 20 rotated, mirrored elapsed-time
observations of each form using the same optimized release library.

| Form | Change from previous row | Logical instructions | Median ns/step | Repeat ns/step |
|---|---|---:|---:|---:|
| Staged | Two argument and three result moves | 3,483,307 | 198.66 | 208.60 |
| DirectArgument | Pass the existing argument register | 3,083,307 | 184.49 | 190.58 |
| DirectResult | Write the join result directly, keep seven registers | 2,483,307 | 160.64 | 166.19 |
| SmallFrame | Reduce the callee window to four registers | 2,483,307 | 159.85 | 165.09 |
| Inline | Execute the branch in the caller | 2,083,307 | 99.75 | 106.78 |

DirectResult used about 19–20% less elapsed time per step than Staged.
SmallFrame beat DirectResult in only 11/20 and 10/20 pairs. Inline beat
SmallFrame in 20/20 and 19/20 pairs. The first series used a standalone
driver. The repeat used the checked-in test runner with an optimized
driver. These are synthetic programs and observations on a busy machine.
They establish a direction for a compiler experiment. No application
speedup follows directly from this table.

## Design decisions and rejection tests

1. **Index stable method evidence (T6256).** First memoize the positive,
   unambiguous answer of `protocol_member_owner` for the exact nominal
   head at each alias step, the full qualified selector and the static
   mode. Scope it to one immutable linked image. Compare the whole key,
   retain a weak identity and invalidate on reset or replacement. Start
   with 256 lazy slots and measure actual bytes, miss cost and hot-site
   hit rates. Persist sparse ordered candidate lists in a library image
   only if the measured scans justify them. Bind them to the validated
   declaration and relocation tables. An application can contribute new
   implementations, so finalize against the actual linked graph.

   Preserve the [resolver](../../crates/verum_vbc/src/module.rs) order,
   alias and word rules, missing and ambiguous cases, arity, origin,
   application, scope, specialization and actual witness unification.
   The [method handler](../../crates/verum_vbc/src/interpreter/dispatch_table/handlers/method_dispatch.rs)
   must consume pending evidence exactly once and enter with the correct
   borrow. Compare selected arguments, errors and spans as well as the
   function ID. Mutate each element of the evidence after a valid call,
   including a different module reusing the same numerical IDs.

2. **Emit fewer operations (T6283).** Use liveness on each incoming
   control-flow edge. Prefer existing contiguous, legal argument ranges
   and a shared destination at branch joins. Reject overlapping writes
   to live operands, captured or address-taken slots and cases with
   observable copies. Retain separate source locations. Check automatic
   differentiation and debugger behavior. A typed drop of an integer
   still retires a slot, changes its generation and can fail a work
   limit. Keep those semantics. Compare selective small-leaf inlining
   against direct destinations alone, including code growth, call-depth
   faults and backtraces. Test an application with few calls as a control.

3. **Prepare frame facts once (T6284).** Split immutable descriptor and
   call-edge checks out of `validate_frame_parameter_convention` in the
   [dispatch loop](../../crates/verum_vbc/src/interpreter/dispatch_table/mod.rs).
   Retain checks of actual argument values, indexed places, generic
   substitution and reference grants on each invocation. An image can
   describe which slots need a grant. It cannot grant a future reference.
   Preserve admission errors and observable error order. Measure the
   cost of the facts for unused library functions as well.

4. **Specialize repeated execution without rewriting stored bytes.**
   Keep one validated VBC semantics. The archive should carry relocatable
   evidence for cold execution. Keep counters and short, bounded decoded
   plans local to a VM, indexed by image generation, function and PC.
   Build only for repeated sites. Guard at entry and resume at the first
   unexecuted instruction on a miss. Never replay a write or transfer a
   pending exception twice. Keep exact fuel charges, fault PCs, cancellation,
   suspension points and debugger stops. A zero budget must exercise the
   ordinary interpreter. Compare with a build that has no counters.

   [JavaScriptCore](https://webkit.org/blog/9329/a-new-bytecode-format-for-javascriptcore/)
   separates compact instructions from mutable metadata.
   [PEP 659](https://peps.python.org/pep-0659/) describes local specialization
   and deoptimization. [Ignition](https://v8.dev/blog/ignition-interpreter)
   shows how avoiding redundant register traffic can reduce interpreter work.
   The design here also needs Verum's ownership and proof boundaries.

5. **Compare dispatcher designs after reducing the work.** The current
   loop caches a function's bytes and calls handlers through a table.
   Compare it against a match loop and, where supported without stack
   growth, tail-dispatched handlers on the same validated stream.
   [Wasmi's dispatch experiments](https://wasmi-labs.github.io/blog/posts/wasmi-v2.0/)
   motivate measuring code size, branch misses and instruction-cache
   behavior separately on arm64 and x86-64. A different dispatcher cannot
   remove repeated witness search by itself. A baseline native compiler
   also introduces a separate startup and executable-memory policy.

Apply the [measurement and release criteria](vbc-execution-and-startup.md)
before adopting any change. Include first output, CPU, elapsed percentiles,
peak RSS, image bytes, backend size, invalidation work and sustained throughput.
Report miss-heavy, polymorphic, recursive, exception and debugger controls.
The local screening runs above are too small to qualify a release.

## Measuring the coverage of register loops (T6534)

An instruction budget measures logical work. A physical dispatch can retire
many instructions in one register window. Measure elapsed time on the ordinary
release build and collect the following counters on a second build of the
same revision, with the same image, input files, limits and expected output.

Build `measure_project_image` with `table_dispatch,compression,heap_census`
and follow the [replay instructions](../../crates/verum_vbc/examples/measure_project_image.rs).
The JSON records on stderr contain cumulative snapshots. Subtract
`heap_census.after_ctors` for the first invocation and the preceding
`after_entry` for each subsequent invocation. Discard incomplete reports,
including any nonzero `iteration_losses`. Never compare raw function IDs
across different images.

Group `iteration_probes` by caller, function-relative header PC and selected
target. Each row counts a visit to one gate. A visit can reach several gates.

* For a successful run, reconcile `lookup_hit` with `warm_window` +
  `warm_mode` + `batch_warm`. A hit still requires a sufficient poll window
  and valid execution mode.
* A `lookup_conflict_marked` means another caller or header used the same
  producer. The receiver bit is conservative. Before estimating the benefit
  of indexing more edges, intersect those sites with the sites that actually
  installed a hint. Include earlier invocations when looking for installations.
* `batch_warm` and `batch_physical` count attempts. Inspect `batch_*` refusals
  and `first_*` exits for attempts that could not complete a first projection.
  Use `iteration_runs` for accepted batches. Multiply each run's fields by
  its multiplicity before summing. Verify that the sum of projected turns
  plus `iteration_early_exits.terminal_committed` equals `elided_method_frames`.
* Compare physical publications, requested allocations and live bytes across
  entry boundaries separately. A result shell can be short-lived yet require
  work every turn. Keep destructor order, exception outcomes, cancellation,
  exact instruction limits and output checks in the differential tests.

### Reading indexed graph events

Pass `--graph-census` to [the retention checker](../../scripts/ci/mixed_workloads/README.md)
on a separate `heap_census` recording. Each entry includes site counts and
interval totals. The event PC has a different meaning for each operation.

| Event | Location in the caller | What one event establishes |
| --- | --- | --- |
| `graph_store_block` | First instruction in the block | All staged writes were committed in order. One block may contain several stores. |
| `graph_call` | Direct Call opcode | A selected callee completed in the graph and published its result. |
| `graph_method` | CallM opcode | A checked method target completed in the graph. A later method or branch can still take an ordinary exit. |
| `graph_indexed_load` | Len at the loop header | The guarded GetE published its result. Subsequent text operations may still leave the graph. |

A producer can forward a payload before creating a variant if its complete
chain of consumers has been checked. The method targets, live parent owners,
register generations, return addresses and instruction budget are verified
before any values are published. A failed check leaves the normal constructor
in charge. At a required poll, ordinary dispatch observes the exact instruction,
including cancellation or deadline expiry before the next write.

`graph_private_method` counts a subset of `graph_method` at the same
caller, bytecode address and target. The checker records this subset in
`private_count` on the method site. It checks cumulative and per-entry
counts without adding these calls twice. One wrapper can feed several
methods. Measure actual allocations separately from published calls.

For each entry, `graph.closed.total` reports committed scopes (`owner`),
productive backedges (`turns`) and logical instructions (`steps`) from
construction through terminal cleanup. Each scope has one to 64 productive
turns. The checker subtracts constructor work on the first entry and the
preceding snapshot on subsequent entries. It groups events by caller,
header offset and selected target. A rejected preview contributes nothing.

Only a recording with `closed_flow_version = 1` distinguishes the linked
block graph from linear execution. For that recording `graph.closed.flow`
counts the linked subset. Without the marker this value is `null`, even if
the recording contains nested calls. The checker reconciles the subset
and the linear remainder at each site before summing. Divide committed
steps by `entry_instructions` to obtain instruction coverage. Estimating
CPU share requires a separate profile. Adding charges for nested calls
or stores to the scope total counts work twice.

A direct call may keep the same record in the same register and still need
a physical frame. A suspended list reader can require notification on entry
even if none of its storage belongs to the current depth. A missed call
can retain a complete backing buffer after the reader returns. Exercise at
least three entries with the same VM when testing that transition. The
first two may execute before the callee is cached.

A block can belong to a private batch. A call can follow a store on the same
turn. Count complete turns from `full_turns` and keep these events separate.
The caller and target are identical for local operations. A zero call count
cannot distinguish an ordinary frame from a scalar return through the handler.
To establish whole-loop coverage, independently recover the number of entries
and iterations, including zero-trip and early exits, from the workload.

On ARM64, inspect the emitted call site when changing handler results. A small
Rust enum can still be returned indirectly. Check the instructions immediately
before and after the indirect call and verify where the caller loads the tag.
Static symbol size includes exceptional paths and gives no execution frequency.

## Reproduction

Packaged release 81 used 148,079,424 bytes, SHA-256
`bcadfe2f778ce3bf05f8e28f01be579bf5536f583316fdcd6afdbc6d3f31491a`.
Profiles used the corresponding unstripped binary, SHA-256
`c22d2973a8bfbb24139ef21b0ff1a7691902469c279f5e149c28913af521cf78`,
Mach-O UUID `5721149E-DE0C-3C56-9888-BA7059DBE566`. Supply a verified
release as BIN, a scratch directory as OUT and a private CARGO_TARGET_DIR.

```sh
python3 -B scripts/ci/compare_project_hosts.py --verum "$BIN" --work-dir "$OUT" \
  --node "$(command -v node)" --bun "$(command -v bun)" --deno "$(command -v deno)" \
  --python "$(python3 -c 'import sys; print(sys.executable)')" --include-node-jitless \
  --channels 96 --modules 96 --stages 24 --samples 16384 --repeats 3 --timeout 600 \
  > "$OUT/hosts.json"
python3 -B scripts/ci/measure_vbc_calls.py --verum "$BIN" --output "$OUT/calls.json"
cargo test --locked --release -p verum_vbc --test branch_call_shapes
cargo test --locked --release -p verum_vbc --test branch_call_shapes \
  paired_branch_measurement -- --ignored --nocapture
cargo bench --locked -p verum_vbc --bench dispatch_microbench -- branch_calls
```

Criterion measures the same forms with its own sampling schedule. For
profiling, launch a verified cache hit with matching symbols, sample that
process, and retain the exit status, input digest, route and output digest.
Repeat with separate filenames. Use one invocation per workload.

```sh
/usr/bin/sample "$PID" 6 2 -file "$OUT/window1.sample"
python3 -B scripts/ci/analyze_vbc_samples.py "$OUT"/window*.sample
```

Only correctness assertions belong in shared CI. The prior benchmark
audit found a loop that could time instruction exhaustion, plus a boxed
integer workload that retained storage between iterations. Regression
tests now check the work count, completion, result and storage lifecycle.
Timing failed or incomplete work invalidates the comparison.

## Separating frame, allocation and decoder costs (T6753, T6534, T6369, T6652)

The 2.160 comparison used separate release executors with the same Cargo
profile, a fresh process per entry and one pinned LZ4 image per application.
Inputs, payload digests, entry points, instruction counts and output matched
within each pair. The executors read the same re-encoded program bodies.
We alternated launch order on a shared macOS arm64 host and left the
system file cache intact. No timing includes heap census instrumentation.

### Image loading

The LZ4 regression appeared across builds with unchanged codec sources.
In the arm64 binaries inspected here, the literal copy changed from one
16-byte load and store to two calls copying eight bytes each. Isolating
the bounded decoder in `6f056f372` restored the vector copy in the test
executor. Digest checks precede allocation. Length checks cover the
declared output, the compressed section and the actual bytes written.
A truncated header cannot consume the next section.

Four pairs per application differed only in the decoder source. These are
medians of paired changes in milliseconds. The last column uses elapsed
time for the whole process. All other columns use CPU time. Loading
includes verification through VM preparation. Independent medians need
not sum to the totals.

| Workload | Verify | LZ4 | Decode + validate | Dispatch | VM | Load | Execute | Process wall |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| UHM8 | −0.356 | −3.388 | −4.972 | +0.375 | −0.055 | −7.510 | −1.851 | −399.345 |
| Routes | −0.242 | −6.793 | −5.562 | +0.910 | +0.206 | −12.445 | −163.322 | −271.976 |
| Outlines | −0.137 | −4.773 | +6.351 | +1.627 | +0.144 | −0.958 | −30.803 | −135.173 |

Decompression CPU fell in all 12 pairs. Elapsed decompression time fell
in 10 and total process time fell in 8. The corresponding median CPU
reductions for LZ4 alone were 30.05%, 32.77% and 24.58%. Dispatch
preparation CPU increased in 10 pairs. Changes outside the measured
decoder interval cannot be attributed to the new copy sequence.

A second comparison using `scripts/ci/compare_vm_load.py` recorded two
opposite-order pairs per case. Major page faults were zero. Median
changes in minor faults were +2.5, −52 and −101. Decompression saved
3.09, 4.93 and 3.80 ms of CPU, respectively. Total load CPU changed by
−4.75, −4.46 and **+12.17 ms**. Outlines spent 15.16 ms more decoding
and validating the image. This is a separate cost from decompression.

### Execution and ownership

Six further pairs per case compared the initial executor with the combined
2.160 changes, including checked method calls, caller ownership transfer
and projection. Each percentage is the median of the six paired changes.
The last column counts strict CPU improvements.

| Application | Execution CPU | Execution elapsed | Process elapsed | Peak RSS | CPU wins |
|---|---:|---:|---:|---:|---:|
| UHM M1 | −8.76% | −7.16% | −5.47% | +0.33% | 6/6 |
| Routes | +1.88% | −0.13% | −0.42% | −0.07% | 1/6 |
| Outlines | +3.46% | +6.95% | +2.83% | −0.21% | 2/6 |

The text applications did not use the measured method projections. Their
CPU regressions remain open. Binary layout and inlining also changed.
These timings do not isolate a single responsible function.

In a separate diagnostic run, UHM executed 554,018,650 logical instructions
per entry. The second entry used 1,399,995 checked method projections.
Three method sites accounted for about 8.58% of logical instructions.
This fraction measures coverage and says nothing about the share of CPU
time. On the second entry the number of physical `Maybe` objects fell
from 1,151,380 to 661,380. That saved 19,600,000 allocated bytes. The
live VM heap after each entry was 16,853 bytes. Physical `Range` objects
remained at 1,029,000 per entry.

An intermediate change retained a buffer when a surviving reader could
observe it. Accounting for observers before handing off ownership removed
the measured growth. The fix also guards method frames with numeric
parameters in the 2.161 tree. The latter change was checked separately
and is outside the 2.160 package.

### Guarded method edge in main, measured separately

The next change, `96447574a`, stores the original source of each copy
before a comparison. At execution it reads those sources afresh. When a
branch selects the method, the existing checked graph stages its writes
and completes the exact call before publishing any change. A missed guard
resumes ordinary execution. This handles both branch directions and keeps
the previous contents of overwritten inputs available to the comparison.

On diagnostic 2.161 images with the same instruction bodies, the second
UHM entry created **246,274** physical `Maybe` objects, down from 661,380.
It avoided another 16,604,240 bytes of traffic. The number of method
projections stayed at 1,399,995, of which 1,395,106 now ran without
publishing the intermediate object. On the previous build, the largest
remaining site had 415,111 method edges and 5,981 poll boundaries.
The new path still published 5,986 objects there.

A separate six-pair experiment applied just the same execution changes
to the final 2.160 executor. Median CPU changed by +0.90% on UHM (one
win), −0.48% on routes (four wins) and −1.44% on outlines (four wins).
This establishes an allocation benefit. It does not establish a CPU or RSS
benefit for UHM. The production CLI below predates this additional change.

In a diagnostic experiment before `New`, the interpreter recognized
480,000 complete computation paths out of 490,000 candidates at the
largest range construction site on each entry. All 490,000 still
allocated. The 475-step path crosses one or two dispatch polls. Removing
the allocation requires the surviving register values, exact generation
increments, frame maps at observable exits, and reservation of all required
slots before any write. A mask of modified registers cannot provide this.

### Packaged release check

The production 2.160 snapshot used `64e1999c2`, the 11 files selected
from `fcffb1335` and an audited overlay for byte-intrinsic purity,
owner checks and projections. The main branch advanced to 2.161 while the
2.160 qualification was in progress. The SHA-256 of the overlay is
`0235aa0b26967dcabbc17beed0dde60a530015db01dd0ee334f16f5f9bb90c40`.
The original bake rejected two pure text methods. A fresh bake with
the corrected declarations and purity evidence produced 587 modules
and 53,880 functions. The producer and independent archive checks found
zero unavailable-operation markers and zero generated panic stubs.
Typed capability refusals remain separate, including SQLite's unsupported
scrypt selection and descriptor passing outside supported targets.

The packaged macOS arm64 executable was 348,694,960 bytes. Its SHA-256
is `a618808aaf6148af51c147fed3e09e8039c61ddf4feaeec1a48a696b409b3b17`.
The vector copy was present in the matching unstripped executable.
The 2.160 archive was 27,868,003 bytes. Its SHA-256 is
`8e066b55d3527661c9767ba37bee5581f5d1f650db35143b1c3d37b7950976fb`.

Each M1 implementation ran in a fresh process six times, once with a
clean application cache and five times with reuse. Every result matched
its pinned output. The shared machine had other work in flight.

| Verum, interpreter | CPython 3.14 | Node 24, JIT disabled | Node 24 | Deno 2.9 | Bun 1.5 |
|---:|---:|---:|---:|---:|---:|
| 2,771.6 ms | 1,009.4 ms | 621.2 ms | 56.0 ms | 37.5 ms | 32.9 ms |

This comparison uses the nine-file M1 workload. It does not measure the
entire scientific codebase or establish a general language ranking.

The previous packaged CLI (SHA-256 prefix `781dfc7da143`) ran the same
six inputs as this package. The first process on each side filled a
separate empty application cache. Six more fresh processes per side
reused that cache in balanced order. The last two columns report the
paired median and the number of lower elapsed times, respectively.

| Workload | Previous median ms | Build 132 median ms | Paired change | Wins |
|---|---:|---:|---:|---:|
| UHM8 | 3,154.46 | 2,745.66 | −13.03% | 6/6 |
| Routes, large | 2,897.82 | 2,833.99 | −3.03% | 5/6 |
| Outlines, large | 1,611.63 | 1,452.12 | −9.90% | 6/6 |
| Routes, small | 287.05 | 291.68 | +0.82% | 1/6 |
| Outlines, small | 295.56 | 295.34 | +0.06% | 3/6 |
| Hello | 23.90 | 23.91 | −0.38% | 4/6 |

The package comparison includes compiler, library and execution changes.
It cannot isolate decoder costs. The short cases remain mixed (T6370).

### Why freshly compiled images matter (T6760)

Re-encoding old bodies preserved their old instructions. Fresh compilation
against the new library introduced `BytesCmp` and `BytesFindByte`. A
conservative ownership analysis rejected the unfamiliar instructions and
kept temporary byte views and split builders alive. Every additional entry
retained 10,788,212 bytes on routes and 16,464,777 bytes on outlines.

Change `2fcb7d9a0` checks the complete read set, including the final
range bound. A builder alias in any source operand blocks reclamation.
The dynamic access checks still run. Replaying the exact same three
fresh images through an optimized executor with this fix produced the
following live VM heap sizes after all eight entries in each process.

| Application | Original entry 1 | Original entry 8 | Fixed entries 1 through 8 |
|---|---:|---:|---:|
| Routes, 19,321 paths | 10,839,497 | 86,356,981 | 51,285 |
| Outlines, 129 documents | 16,515,912 | 131,769,351 | 51,135 |
| UHM8 | 16,853 | 16,853 | 16,853 |

Output, instruction counts and cumulative allocation traffic matched.
This fix changes reclamation. The application still allocates each view.
Separate single-entry process pairs showed lower peak RSS for both text
applications in all six pairs (−8.38% and −9.15% respectively). Outlines
used more execution CPU in all six pairs, with a median increase of 3.68%.
These observations do not measure the RSS slope of a long-running service.

### Full release with both changes (build 133)

This macOS arm64 build added the guarded branch and the byte lifetime
fix to build 132. The six-file delta has SHA-256
`2825350303c64bde9cb2930c28b3f4cceb65337ad7d422f9f8033af535a54389`.
The two-thread build used LLVM 23.1.8 and the normal hosted configuration
of VBC 2.160. The embedded and no-runtime targets have separate profiles.
The fresh library matched the byte digest above. All 587 modules decoded.
The separate runtime gap and panic stub scans found zero sites. The
staged CLI was 348,694,976 bytes with SHA-256
`beba05bc3a229b019ea0c952689188bc023b32760a1705b43369e8c92abed239`.

The three applications compiled from source to the same VBC image digests
as build 132. The release measurement executor replayed eight entries per
image, reproduced all outputs and matched the live heap sizes in the
previous table. An independent build with just the second method branch
accounted for all 3,320,648 fewer published allocations across the eight
UHM entries (132,825,920 bytes). The logical allocation counts were
unchanged. Both text programs matched the original allocation counts.

The following comparisons use the **packaged CLIs**. The clean column
is one start with an empty application cache for build 133. All other
columns use six warm pairs per workload, in new processes, with equal
numbers of starts in both orders. Percentages are medians of the ratios
within pairs. The last column is the number of elapsed time wins.

| Workload | Clean 133 ms | Warm 132 ms | Warm 133 ms | Elapsed | CPU | Peak RSS | Wins |
|---|---:|---:|---:|---:|---:|---:|---:|
| UHM8 | 5,245 | 2,894.57 | 2,752.07 | −1.62% | −1.77% | +0.19% | 4/6 |
| Routes, large | 5,970 | 2,765.30 | 2,715.95 | −1.68% | −1.20% | −6.89% | 5/6 |
| Outlines, large | 4,687 | 1,409.80 | 1,415.96 | +0.75% | +1.17% | −10.76% | 2/6 |
| Routes, small | 3,380 | 282.87 | 278.74 | −1.22% | −0.41% | +0.16% | 4/6 |
| Outlines, small | 3,503 | 289.79 | 288.42 | −0.70% | −1.30% | −0.37% | 5/6 |
| Hello | 403 | 23.62 | 23.87 | +0.60% | −2.34% | −0.11% | 2/6 |

Both large text cases reduced peak RSS in six of six pairs. Outlines used
more CPU in all six. The short-script gate returned mixed results. Cold
RSS for large outlines remained 1,801 MiB. Reclaiming VM descriptors
does not address the compiler's peak memory use.

In the independent six-engine UHM M1 replay, each implementation passed
its own output oracle on the first run and five repeats. Warm process
medians were 2,692.1 ms for Verum, 1,013.1 ms for CPython, 617.9 ms for
Node without JIT, 54.5 ms for Node, 38.1 ms for Deno and 32.4 ms for Bun.
On two 96-module controls, executors A (132) and B (133) ran in ABBA
order with two entries per process. Both produced 332542 and zero
published objects per entry. Median execution CPU changed from 749.7
to 751.7 ms with calls and 751.0 to 749.3 ms with inline arithmetic.
These small differences on a shared host do not establish a speedup.

### Which execution paths deserve attention?

A separate macOS sampling experiment captured two windows per executor
and input, at 0.45 and 1.60 seconds from launch. Each process executed
the verified program three times. We collected 17,863 main-thread stack
samples in twelve two-second windows. The following disjoint counts
classify each sample by the first frame under the dispatch wrappers.
They include work in descendants. Inlining can change this attribution.
Timings above exclude profiling.

| Input | First handler | Executor 132 | Executor 133 |
|---|---|---:|---:|
| UHM8 | iteration cycle | 34.1% | 37.7% |
| UHM8 | bound method | 18.9% | 20.9% |
| Routes | typed drop | 20.6% | 20.7% |
| Routes | method call | 17.1% | 16.7% |
| Outlines | extended instruction envelope | 24.5% | 25.5% |
| Outlines | method call | 17.0% | 16.2% |

A second view counts a family anywhere on the stack. These counts
**overlap**. UHM had iteration frames in 1,635 of 2,970 samples and
indexed reads in 1,000 of those 2,970 samples. The next experiment must
carry values and generation deltas through the entire loop and reproduce
observable exits. Reducing the number of method result boxes leaves most
of that work in place.

On outlines the fraction of stacks containing byte-view code rose from
85/2,972 to 208/2,995. Three separate experiments tried resolving the
return row once, reusing an exact heap lookup and scanning the contiguous
register prefix. Their median paired execution CPU changes on outlines
were +1.66%, +1.82% and +0.77%. None shipped. T6761 tracks eliminating
the temporary descriptor when the backing storage and every observer
are accounted for. A possible escape or interruption still needs the
original materialization and validation semantics.

## Whole-loop execution and ownership on VBC 2.161 (T6534, T6516, T6652, T6369)

The register graph can now account for the lifetime of the cursor as
well as the projected step. Starting at construction, a closed plan
covers the by-value receiver, loop body, backedge, empty case and final
cleanup. An indexed read still needs a checked owner. Flow admits a
bounded branch graph with versioned scalar values and numeric drops.
Generation advances and the caller-visible result are committed after
validation. A refusal keeps the original entry and its exact diagnostics.

Nested calls have a separate contract. A checked numeric method can
consume the first receiver grant on the selected path. Counting it as
a closed loop as well would double-count work. An arbitrary body with
calls, stores or externally observable exits remains outside this
closed projection. Only M1 exercised this whole-loop path in the three
large applications below.

### Paired release measurements

All four macOS arm64 releases used LLVM 23.1.8 and a fresh default host
archive. The bake covered 587 modules and 53,881 functions. The producer
reported zero unavailable operation sites. The archive scan found no
compiler panic stubs. Five implementation notices remain for manual
review. The host excludes the embedded and no-runtime inputs. These
gates do not check every proof obligation in the library.

A row compares the release CLI with build 133 (VBC 2.160). The programs
use their own cached images. Exclude the initial cold pair.
Use the median of six warm paired ratios. Negative time deltas mean
faster execution.
Separate engine runs keep the image fixed and permute all six orderings
of the baseline engine, the previous stage and the current stage. The
execution CPU column isolates that last transition. Baseline engines
and release executables have distinct builds. Do not chain the percentages.

| Build | Runtime commit | Workload | CLI wall | CLI CPU | Peak RSS | Engine CPU vs prior stage |
|---|---|---|---:|---:|---:|---:|
| 134 | `1ee85045a` | M1 | -0.67% | -0.59% | -0.04% | -0.96% |
| 134 | `1ee85045a` | Routes | +2.93% | +2.62% | -0.42% | +0.11% |
| 134 | `1ee85045a` | 129 documents | -1.87% | -1.97% | +0.12% | -6.36% |
| 134 | `1ee85045a` | Small routes | -0.73% | +0.24% | +0.07% | — |
| 134 | `1ee85045a` | Small outline | +1.37% | +0.34% | +0.04% | — |
| 134 | `1ee85045a` | Hello | -1.90% | -0.96% | +0.16% | — |
| 135 | `04765685c` | M1 | -9.13% | -9.35% | -0.12% | -9.60% |
| 135 | `04765685c` | Routes | +3.07% | +3.22% | +0.33% | -1.09% |
| 135 | `04765685c` | 129 documents | -0.61% | -1.64% | +0.20% | -1.27% |
| 135 | `04765685c` | Small routes | +3.35% | +1.45% | -0.13% | — |
| 135 | `04765685c` | Small outline | -1.35% | +0.61% | -0.12% | — |
| 135 | `04765685c` | Hello | +1.88% | +0.33% | +0.28% | — |
| 136 | `1263acdeb` | M1 | -9.15% | -9.60% | +0.26% | +0.11% |
| 136 | `1263acdeb` | Routes | +3.15% | +2.84% | +0.21% | +1.86% |
| 136 | `1263acdeb` | 129 documents | -2.40% | -2.81% | +0.09% | +1.29% |
| 136 | `1263acdeb` | Small routes | +0.58% | +0.68% | -0.15% | — |
| 136 | `1263acdeb` | Small outline | +0.70% | +0.21% | +0.14% | — |
| 136 | `1263acdeb` | Hello | -0.30% | +0.85% | +0.02% | — |
| 137 | `f6cb98651` | M1 | -8.72% | -9.20% | -0.13% | +0.03% |
| 137 | `f6cb98651` | Routes | +3.86% | +3.52% | -0.19% | +0.59% |
| 137 | `f6cb98651` | 129 documents | -3.90% | -3.42% | -0.25% | +0.34% |
| 137 | `f6cb98651` | Small routes | +2.01% | +1.53% | +0.03% | — |
| 137 | `f6cb98651` | Small outline | +0.31% | -0.92% | -0.12% | — |
| 137 | `f6cb98651` | Hello | +4.02% | +5.92% | +0.05% | — |

The previous engine for 134 is the intermediate closed-loop change
`eeeab9226`. For 135 through 137 the previous engine is the preceding
release's source. The common baseline is `a9194bed9`. On the same
build 137 images, median paired execution CPU changed by −11.95% on
M1, −0.25% on routes and −9.04% on outlines against that baseline.
The UHM workload is one M1 tariff project. It does not represent the entire corpus.

For the separate cross-runtime M1 comparison, use five warm processes
per runtime after a cold run. Validate all 31 fields, including exact
aggregate values, and require a maximum normalized error below 1e-13.
The Python and JavaScript ports reproduce the same computations. These
process timings include startup. They cannot isolate VM execution or
predict how the runtimes compare on another project.

| M1, build 137 | Warm process median, ms |
|---|---:|
| Verum | 2,344.00 |
| CPython | 992.51 |
| Node without JIT | 607.85 |
| Node | 51.54 |
| Deno | 33.94 |
| Bun | 29.76 |

In a separate diagnostic series, four release CLIs ran the large routes
application in eight balanced orders with `VERUM_TRACE_PHASES=startup`.
Build 137 took longer than 133 on all eight warm pairs, with a median
paired increase of 2.96%. The mean process difference was 77.53 ms.
Lookup through preparation added 1.15 ms, the entry call including
argument setup added 75.72 ms and other work added 0.66 ms. Releases
133 and 137 produced distinct images. The observation localizes the
regression to a phase. It cannot identify a single instruction or
separate the release executable's layout from changes in the image.

The median paired delay of Hello was 0.82 ms in this series. Across the
six pairs 5.51 of 6.04 ms additional wall time fell outside CachedVbc.
Ordering mattered. The median delay was 1.63 ms with 133 first and
0.26 ms with 137 first. Do not infer a dispatch cost from this test.

The publication columns compare the baseline engine and the final
engine on the same build 137 image. Count new managed heap objects
published during entry two by subtracting the counters after entry one.
The live columns show totals at the second return in the final engine.

| Build 137, second entry | Published objects before | Published objects after | Live bytes | Live objects |
|---|---:|---:|---:|---:|
| M1 | 1,465,001 | 831,461 | 16,853 | 115 |
| Routes | 1,411,177 | 1,372,697 | 51,285 | 897 |
| 129 documents | 796,318 | 549,776 | 51,135 | 895 |

Each application retained the same managed object count and bytes after
each of eight entries with constructors run once. The four zero-growth
budgets for live bytes, object count, thread-local table entries and
capacity all passed relative to the first return. This checks neither
an unbounded duration nor all process allocations. On M1 the second
diagnostic entry attributed 349,196,832 of 554,018,650 logical
instructions (63.03%) to closed regions. Another
28,316,012 ran in complete batches with physical owners. The graph
avoided 633,540 Range allocations, leaving 395,460.
A physical allocation that is later retired still costs work.

Two inner loops in `Density7.integration_l1` and `Density7.is_hermitian`
account for 140,000 physical Range owners. They already use 1,400,000
graph method calls, including 1,395,111 private results. The second
entry also records 111,800 direct graph calls. A method call in a loop
does not establish execution of the entire loop in the graph. Extending
these regions requires preserving the outer deferred result, checking
every intervening read and write, and committing neither register
updates nor generation advances until the whole turn is admissible.

### What still escapes (T6761)

The byte-view graph can keep a nonescaping descriptor in a verified
scalar program. It tracks its original owner and checks epochs, bounds,
and possible observations. On a separate all-slices search over a
20-byte text with embedded NULs, all 924 answers match for each entry.
Nevertheless the application retains 1,398 objects and 79,424 bytes
per additional entry. The two-entry allocation trace on build 134
attributes 36,960 bytes to 924 byte views from find and rfind, 31,680
to 200 table backings, and 10,784 to 274 Range.next results. The search
methods' own return values do retire. This is a balance of allocations
and retirements, without a claim that every object is reachable.

On build 137 all 236,544 answers matched over 256 entries. Each of
255 transitions retained the same extra bytes and objects, a total
of 20,253,120 bytes. The thread tables did not grow. The default
managed heap peaked at 20,336,887 bytes. Repeating on the same image
with the former experimental sweep threshold of 1,024 gave a peak of 59,511
bytes across 381 collections. The highest return still exceeded the
first by 26,848 bytes. Both runs exceeded the zero-growth budget.

The tag and payload slots can carry a receiver loan from an earlier use.
A Unit write leaves that loan's generation valid. Moving only the step
result to a fresh slot does not establish a private three-slot window.
The empty edge must preserve cursor cleanup. Regression tests cover both
conditions. T6761 stays open. Reproduce with the [single-VM range
check](../../scripts/ci/mixed_workloads/README.md#check-text-search-and-nested-range-iteration).

### Managed roots and polling (T6762, T6763, T6764)

Value arrays and raw buffers can both carry UNIT. Array producers must
mark the slot layout, preserve it on growth, clear a popped private slot
and consume the layout marker on transfer to LIST. A stale marker in an
intermediate build prevented the retirement of 21,004 record/backing
pairs on M1, an exact excess of 12,266,336 bytes. After reallocation,
Clone copies the slot layout of an untyped backing without inheriting
loan flags. Tests audit the children before and after explicit releases.
Pointers encoded in a raw byte buffer do not establish ownership.

### Read-only lifetime diagnostics (T6876)

The VM retires objects through ownership operations and heap teardown.
The optional shadow report classifies addresses without changing VM state.
A host may still own an allocation outside the guest root set. Never free
an object on the strength of this report. Compare live counts, requested
bytes, physical allocations, releases, generation failures and the set of
unreachable objects at the same return boundary. Include a deliberately
overwritten owner in a test to show that missing cleanup remains visible.

The historical sweep experiment on engines `1263acdeb` and `6283a2d2e`
also affected execution. Eight M1 entries showed 402,250 boxed words
versus six when numeric regions were permitted to span inactive polls.
The ordinary path already retained six. Those measurements with forced
collection do not demonstrate an improvement in ordinary execution.
The dispatcher now polls for cancellation and deadlines independently
of memory ownership.

Build with `cargo build --release --locked -p verum_cli --bin verum`.
Use `measure_project_image` with compression, table dispatch, FFI and
codegen for timing. Enable heap census and dispatch samples only in the
separate diagnostic probe. The execution protocol above requires matching
image digest and decoded size, entry point and output for every repetition.
Run `cargo test -p verum_vbc --lib word_poll_` for the five poll controls
and `cargo test -p verum_vbc --test vm_exact_roots --test vm_safepoint_crossing`
for root classification, allocation accounting and cancellation controls.

## Full archive and repeated calls on VBC 2.162

### Separating the register layout from method lookup (T6652, T6767)

A private iterator result can require fresh registers. Reserving the
whole free list whenever a method had used any free slot in the function
also changed the layout of **later, unrelated loops**. M1 exposed the
problem only after a fresh compile. Comparing builds 137 and 138 on the
same inputs, only two application bodies changed, `Density7.from_cholesky`
and `tariff.main`. An additional 5,570,065 logical instructions per
invocation matched the new Unit writes counted over the loop trips.
One indexed loop lost coverage of 3,360,000 turns. Per additional entry,
30,012 pairs of array headers and storage, plus one variant, remained
in the VM. This accounts for the full increase of 60,025 objects and
17,527,040 bytes. The extra 490,000 Range publications on the second
entry all retired. Counting publications alone blamed the wrong sites.

The register allocator now bounds this *layout heuristic* at the
preceding unconditional transfer or end of a protected region. The
whole-path checks still apply to ownership. For a record returned to
the root, the VM queries the actual receiving slot's loan history.
The ordinary collision mask remains conservative where exact information
is unavailable. The tests exercise two distinct slots sharing a bit
and a real loan of the destination, in linked and wire execution.

A second experiment fixed the image and measured **declared instance**
cache misses on large routes. `Text.split` and `Maybe.unwrap_or` mapped
to one primary position. Paired slots in the same capacity reduced
38,678 misses to 37 for 1,808,735 queries and 37 keys on build 137's
image. Both runs executed 59,031,764 logical instructions and produced
identical output. A separate six-pair comparison with the same build
138 image and just the cache change gave a median CPU change of
−0.54% with three wins. The miss count is reproducible. These timings
do not establish a throughput gain or explain the full CLI regression.

In build 139 (`098ec41e3`), M1 again executed 349,193,557 of
554,018,650 logical instructions in closed loops on entry one.
Nested observer returns could also rejoin a producer on a backedge.
Counting 909,997 such transitions as additional instructions would
double-count work. Two of the loops with calls still accounted for
980,000 turns outside the closed-loop path. Keeping their existing
checked projection alive across another call was tested on the same
images in separate processes. Across six pairs per application, the
experimental change increased median paired execution CPU by 0.64%
for M1, 0.40% for routes and 1.40% for outlines. It was discarded.
A new plan must amortize validation across turns, carry versions and
ownership through the call, and preserve the precise exit and poll
position. More backedges alone are insufficient evidence.

### Detecting a leak outside the object heap (T6780)

There are two distinct budgets. The VM object heap includes headers and
storage. Per-thread value tables can acquire entries even when every
managed object allocated by a call has already retired. Both the used
entry count and reserved bytes matter. Neither budget is process RSS.

In build 139 routes retained the same objects after every call, but the
wide-integer table grew from 38,700 entries to 308,249 in eight calls.
Each extra call added 38,507 entries. On this input there are 19,321
records and 135 groups. A group of size *n* accounts for *2n − 1*
successful probes. The old index calculation added the distance to the
**full** hash before masking, and even adding zero could allocate an
integer outside the inline range. A distance of one at the maximum
signed integer also risked overflowing before applying the mask.

Build 140 (`71628895b`) passes the full hash unchanged to the probe.
Only the address calculation uses `((hash & mask) + hit) & mask`.
The bucket and successful distance are bounded by the power-of-two
capacity. The key equality check still distinguishes full collisions.
The regression constructs the table before freezing both integer
budgets, then performs 64 rounds for each of two wide hashes, including
the signed maximum. It checks wraparound, a missing key and the same
low bits with a different full hash in source and decoded execution.
Restoring the old expression fails on an additional eight-byte request.


### Memory versus throughput (T6369, T6516, T6534, T6761, T6767)

Build 140 used the default macOS arm64 release profile, a fresh 587-module
archive, 53,881 functions, and VBC 2.162. The packaged CLI was 348,901,792
bytes. The following numbers are from the execution probe on the verified
CLI-produced images, after returning from each of eight calls in a single
VM. The four counters stayed at the first return's values. The process
benchmarks used the packaged CLI with no census logging.

| Workload | Live objects | Heap bytes | Wide integers | Reserved integer bytes |
|---|---:|---:|---:|---:|
| Eight-file UHM M1 | 115 | 16,853 | 6 | 64 |
| Large routes | 897 | 51,285 | 193 | 2,048 |
| 129 documents | 895 | 51,135 | 1 | 32 |

The separate all-slices and KMP controls now return 236,544 and 7,680
correct answers respectively across 256 calls each without growth. The
broader memory goal remains open. A protocol workload retains two
40-byte `Some` objects per call from `Range.next` in `Map.drop` (16
published, 14 retired). A separate search retains 37 objects and 2,674
bytes per call, with another CBGR record each time. Both balances repeat
on builds 139 and 140. A positive result on the all-slices test does
not generalize to the second search workload.

The paired CLI series alternated the two builds in six warm pairs per
input, each in a new process. The median of pairwise changes can differ
from the change between the two medians. The machine also ran tests
during the series. Keep the two orderings visible.

| 139 to 140 | Wall time | CPU time | Wall wins | Median AB | Median BA |
|---|---:|---:|---:|---:|---:|
| UHM M1 | −2.02% | −1.12% | 4/6 | +1.37% | −2.64% |
| Large routes | +1.81% | +0.58% | 2/6 | +2.97% | −3.63% |
| 129 documents | −1.71% | −0.92% | 4/6 | −2.68% | +4.23% |

The sign of the wall-time comparison depends on execution order for
all three. The shortest script regressed in both orders (+5.92% and
+5.81%). These timings do not justify a speedup claim. A separate UHM
M1 comparison used five warm process launches per runtime with matching
outputs. Median wall times were 2,447.21 ms for Verum, 1,095.04 ms for
CPython, 628.30 ms for Node.js with JIT disabled, 55.79 ms for Node.js,
39.77 ms for Deno, and 34.25 ms for Bun. This comparison includes
loading, execution and shutdown. It cannot isolate dispatch cost.

On the two UHM loops above, 420,000 calls to `sqrt` and 980,000
calls to `abs` already have private numeric results. Neither loop runs
a complete turn on the closed graph. The missing fact is whether the
caller can retain its live cursor and outstanding loans across all
calls and all exits of a turn, including the branch that skips a call.
The step count alone gives no wall-time estimate for such a change.

### Publication traffic at constant live size (T6369)

The second entry in each of three archived build 140 census runs ended
with exactly the same live object count and bytes as the first. Even the
individual producer balances were flat. Subtracting the two cumulative
traffic ledgers shows how much the VM still published and retired.

| Input | Objects published | Bytes published | Bytes retired |
| --- | ---: | ---: | ---: |
| Eight-file UHM M1 | 826,572 | 68,749,122 | 68,749,122 |
| Large routes | 1,372,753 | 62,951,455 | 62,951,455 |
| 129 documents | 549,776 | 27,141,358 | 27,141,358 |

In the M1 image with payload BLAKE3
`74add2052a9fd724af99fae0b7cb0616d79671fa22fbefde8a6a5a21b2c3a11c`,
five arrays of 49 floats account for **36,800,000 bytes** of this traffic
(53.5%). Function 11261, `Density7.from_cholesky`, constructs four at
PCs 3, 51, 490 and 535. Function 11288 constructs one at PC 1542.
Each executes 10,000 times. Each publishes a 48-byte descriptor, a
152-byte initial backing and a 536-byte backing at the corresponding
`ListPush` (PCs 29, 77, 516, 561 and 1568). The 32-slot intermediate
backing is already elided. The initial backing alone costs 7,600,000
published bytes per entry. A direct fill into final storage must preserve
the logical budget, intermediate states at observable stops, generation
changes and ownership transfer on return. Merely increasing the capacity
hint can bypass the very growth path that establishes those facts.

The routes image has a different pattern. `try_alloc` and
`Text.try_with_capacity` each publish 122,458 objects of 48 bytes at
their largest sites. The largest single producer on the document input
is one 2,873,085-byte result from `read_to_string`. Ranking producers by
both frequency and bytes separates repeated work from reading the input.
These are VM header and payload charges. Allocator reuse, time per site,
RSS and the lifetime of aliases require separate measurements.

Use the [retention checker](../../scripts/ci/mixed_workloads/README.md)
with `--graph-census` and at least two entries to reproduce the
accounting on a fresh image. Use that image's own dispatch offsets.
For this retrospective check, the obsolete heap field `collections` was
verified as zero and removed in memory before validation. The current
checker still rejects obsolete fields.
