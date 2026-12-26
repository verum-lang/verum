# What scales with a VBC program?

T6372 · macOS arm64 · measurements on 26 December 2026

**A one-character change selected 9,804 additional functions.** On the
measured release, replacing the digit inside `{6}` with the name in `{n}`
increased time to first output on a verified cache hit from 12.5 to 313.4 ms.
Both source files contain the same binding and print the same line.

```verum
#!/usr/bin/env verum
let n = 6;
println(f"hello, script {n}");
```

## How to reproduce it

Run the [example driver](../../scripts/ci/measure_interpreter_examples.py)
against a trusted release with an installed standard library. Supply an
existing scratch directory. Retain the JSON, including the binary and input
digests. The default suite still exercises three repository applications.

```sh
RAYON_NUM_THREADS=1 TOKIO_WORKER_THREADS=1 \
python3 -B scripts/ci/measure_interpreter_examples.py \
  --verum "$VERUM" --work-dir "$SCRATCH" --repeats 8 --format-boundary
```

Each case has its own empty home, one source run and eight new processes
that must report `CachedVbc`. All 45 processes returned exactly
`hello, script 6` followed by LF. The driver checks the observed route,
output, input identity and size of the sole cached payload. Size equality
alone cannot establish identity. A separate direct invocation also checked
the payload digest and modification time. The OS page cache was left alone.

### Release CLI, including process startup

Local release 84, 148,376,432 bytes, SHA-256
`f2573bfc3887ab5b2db0fc674cce8aeb87a1b3c9bed56786f21d23cc3402cdd7`.
The cold column is one observation per case. The rest are medians on hits.
Wall time includes process exit. CPU includes user and kernel time.
First output is measured by the parent reading the pipe.

| Expression | Cold CPU ms | Hit CPU ms | Hit wall ms | First output ms | Peak RSS MiB |
|---|---:|---:|---:|---:|---:|
| Integer literal in interpolation | 445.9 | 10.6 | 13.5 | 12.5 | 22.9 |
| Inferred integer variable | 2737.9 | 307.6 | 348.7 | 313.4 | 248.9 |
| Explicit integer variable | 2629.9 | 303.1 | 312.4 | 284.3 | 249.0 |
| Explicit text variable in interpolation | 2556.8 | 285.3 | 293.3 | 267.7 | 248.7 |
| Direct output of a text variable | 2735.1 | 308.2 | 327.7 | 291.8 | 248.7 |

The direct launch of the same pair had 9.8 and 295.3 ms median CPU
respectively. The larger entry uses **59** bytes of instructions, down
from **66**. Both bodies use the built-in integer conversion, concatenation
and debug print. Neither has a call to a display implementation. The two
decoded images are 982 and 45,609,575 bytes. A separate control with two
local variables and literal output stayed at one function and 979 bytes.

### Why this happens

1. [Archive selection](../../crates/verum_compiler/src/archive_ctx_loader.rs)
   visits format positions before emission. A path referring to a local
   variable sets the nonliteral flag even if no callable names were
   harvested. `seed_targeted_fmt_methods` introduces seven default roots.
2. A separate traced invocation of the integer case started with zero
   explicit names, reached 56 symbols in eight groups and ended with 9,804
   functions from 11 archive entries. Of these, 4,908 came from base and
   3,696 from collections. Owner expansion, method availability and
   initialization can all affect retention. The reachability walk took
   0.2 ms. Entry decoding, additional owners and merging took 823, 306
   and 382 ms within the 1,825 ms application phase. Trace runs are
   excluded from latency statistics.
3. [Expression lowering](../../crates/verum_vbc/src/codegen/expressions.rs)
   can use the text register or the integer conversion directly. By this
   point the bodies, layout and declaration data have entered the image.
   The variable case also registers 16 TLS initializers. Deleting all
   functions unreferenced by the main body's explicit calls would change
   startup behavior.

T6373 should share the resolved formatting operation for **each expression**
between lowering and root selection. A known built-in conversion should add
no formatting dependency of its own. Continue walking nested expressions.
Retain explicit mounts, independently required initializers, cleanup,
user-defined formatting, overloads and unresolved receivers. Never decide
by a variable's spelling. Check local shadowing, generic results, debug and
format specifications, argument evaluation order, failures, and
cold and cached runs. Compare both compiler tiers against the
[archive dispatch contract](archive-dispatch-coverage.md).

### What explicit imports add

A second comparison held the output and argument constant and varied
how the two values were obtained. All four cases used interpolation.
For each input, invoke the executable directly with the script path and
one argument, `"hello, script"`. The two-import input was

```verum
#!/usr/bin/env verum
mount core.math.integers.{gcd};
mount core.shell.script.{args};
let words = args();
let n = gcd(54, 24);
println(f"{words[0]} {n}");
```

For the integer control, omit its mount and use `let n = 6;`. For the
text control, omit its mount, bind `let word = "hello, script";` and
interpolate `word`. The four cases ran in separate homes, with one cold
process followed by eight fresh processes per case. The same payload
remained on disk across those eight repeats. The route-checked comparison
above uses a different command and records the CLI's own route markers.

| Sources of values | Functions | Raw bytes | Cold CPU ms | Repeat CPU ms | Repeat RSS MiB |
|---|---:|---:|---:|---:|---:|
| Local values | 9,805 | 45,609,625 | 2,501 | 319 | 248.8 |
| Integer from gcd | 10,559 | 53,626,981 | 3,004 | 368 | 297.7 |
| Text from args | 12,569 | 61,219,353 | 4,908 | 413 | 335.6 |
| Both | 13,293 | 69,134,081 | 5,576 | 493 | 378.4 |

This establishes a large baseline before either mount. Changing the
source of a value also changes calls, indexing and cleanup. The deltas
cannot be attributed solely to loading the two named functions.
Recheck all four cases after narrowing formatting dependencies.

## What the loader pays for

These are independent measurements of optimized VBC at `390ab35e1` using
release 84 images. They exclude rebuilding sources and host CLI preparation.
Do not subtract them from CLI times. Inputs used the same strict
[image admission](../../crates/verum_vbc/src/interpreter/image.rs) as the
interpreter. No unchecked module was executed.

A 154-byte script importing `gcd` and `args` gave 11,532,776 compressed bytes,
69,134,081 raw bytes, 13,293 functions and 2,639 types. The wire section
boundaries add up to the full raw size. The instruction stream is 2,495,853
bytes (3.61%). JSON fields account for 60,840,080 bytes (88.00%), including
30,019,680 in signatures and 25,455,031 in implementation records.
These are uncompressed byte counts. Compression and CPU have different
distributions.

Twelve fresh processes per condition rotated between three measurements.
Structural decoding alone took 271.7 ms CPU. Including the fingerprints
took 304.8 ms. These controls dropped the module without executing it.
The full path took 334.4 ms for strict decoding and validation, 12.3 ms
to prepare and instantiate, 3.0 ms in constructors, 0.23 ms in the entry
and 30.7 ms afterwards. LZ4 decompression took 22.3 ms separately.
Differences between medians estimate costs, with no assumption of additivity.

A separate sample of repeated strict loads had 3,765 observations inside
image admission. The first branch below each frame partitions the samples.

| Region | Samples |
|---|---:|
| Descriptor and section reader | 2,599 |
| Callable identity checks | 546 |
| Other structural work | 52 |
| Fingerprint branch | 309 |
| Final module validation | 259 |

Within the reader, implementation and protocol rows took 683 and 680
samples respectively. The existing bounded signature index would reuse
7,659 of 7,667 repeated signature records in wire order. Expanding the
index alone would add eight hits. T5789 should compare compact typed
records and shared immutable nodes against the current nested
[implementation encoding](../../crates/verum_ast/src/source_implementation.rs).
T6245 should measure sharing the resolved nominal shapes within one
validation, preserving scope, owner, role, order and resource charges.
Keep all corruption checks, including unused functions.

### Independent cost of dormant code

Append uniquely named functions to a four-step output image, reserialize,
then admit and run it in a fresh process. Each extra body consists of the
specified number of one-byte no-ops and a void return. The same 11 entry
bytes print `hello` plus LF. There are no constructors. Nine processes per
cell, rotated and reversed, with raw bytes in memory before timing admission.
Peak RSS covers the entire child. A corrupt register in unused function
8,192 was rejected before any entry instruction.

| Added functions | No-ops per body | Raw bytes | Admission CPU ms | Entry CPU ms | Peak RSS MiB |
|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 891 | 0.180 | 0.050 | 13.9 |
| 1,024 | 0 | 69,499 | 0.897 | 0.052 | 16.9 |
| 8,192 | 0 | 549,755 | 7.477 | 0.064 | 36.9 |
| 32,768 | 0 | 2,196,347 | 35.317 | 0.071 | 105.5 |
| 1,024 | 1,024 | 1,118,075 | 15.358 | 0.057 | 18.9 |
| 1,024 | 4,096 | 4,263,803 | 55.678 | 0.063 | 25.0 |

Track descriptor count separately from code volume. A larger byte stream
can cost more time and less memory. Select dependencies before linking.
For retained records separate a compact executable view from rich
source projections for tooling. Both need the same versioned references,
target, limits and identity. Untrusted caches still require full admission.
An in-process reuse experiment must give each instance fresh globals,
permissions, heap, arguments and caches of live values.

## What changes once execution dominates?

The [fixed-image procedure](vbc-execution-path.md) separates load and
entry CPU. Against `28a7431d3`, the optimized VM at `390ab35e1` gave the
following process medians. The number of instructions, constructors and
output stayed identical in each pair. Four pairs are a small sample.

| Program | Pairs | Process CPU before → after | Final strict decode | Final entry |
|---|---:|---:|---:|---:|
| VCS 290, interpreter written in Verum | 12 | 354 → 308 ms | 241 ms | 7 ms |
| 96-module calibration | 4 | 5.291 → 5.307 s | 235 ms | 4.995 s |
| UHM tariff application | 4 | 20.942 → 19.236 s | 328 ms | 18.697 s |

UHM executes 678,985,737 entry instructions. Peak RSS fell from 976.9 to
474.8 MiB. A second entry in the same VM still added 245,728,112 bytes
and 4,565,779 objects to heap accounting. These counts cannot distinguish
reachable objects from delayed cleanup. T6369 needs an allocation and
retirement ledger by producer, owner, generation, epoch and escape reason,
including replaced list storage. Reconcile counts after constructors and
each entry. Preserve reference validity and observable destruction order.

A separate Darwin `sample` capture during execution attributed each sample
to the first child of the outer dispatch loop, or to the loop itself
when no child was visible. Of 6,276 UHM samples, 897 went to field reads,
393 to indexed reads, 407 to method calls, 338 to typed drops and 319 to
typed copies. The loop itself had 1,186 samples. On calibration the loop
itself had 1,247 of 2,432 samples, direct calls 194 and `do_return` 202.
The loop includes inlined work. No sample count isolates branch prediction
or the cost of one opcode. These profiles were excluded from timed pairs.

### Changing only the targets of ordinary calls

A strict image of 615,288 bytes holds 4,096 call sites. Each nullary
callee loads 42 and returns it. Each process executes 256 entries of the
caller after admission. Every entry must return 42 with the exact step
count. There are 1,048,576 calls in each call case. Fourteen processes per
case, rotating and reversing the order. Only entry CPU is timed here.

| Target sequence or control | Logical steps | Median ms |
|---|---:|---:|
| Same target | 3,145,984 | 50.46 |
| 16 cyclic | 3,145,984 | 50.08 |
| 256 cyclic | 3,145,984 | 50.39 |
| 4,096 sequential | 3,145,984 | 55.72 |
| 4,096 permuted by stride 2,077 | 3,145,984 | 56.46 |
| No calls, two no-ops and one load per site | 3,145,984 | 16.15 |
| Only loads | 1,048,832 | 7.18 |

The same-target case exceeded the equal-step control in all 14 pairs by
a median 34.32 ms. The controls have different instruction mixes and wire
sizes. The gap includes call setup, return, PC and operand work. It cannot
be assigned entirely to frames. Changing target order exercises the code
and metadata working sets together.

## Decisions and rejection tests

* **First reduce unnecessary work.** T6373 needs one typed formatting
  decision before archive selection. Measure module and body counts, raw
  bytes, hit latency, cache misses, first output and RSS. Keep explicit and
  implicit dependencies observable. Do not special-case these five scripts.
* **Make the linked representation cheap to admit.** T5789 and T6245 should
  share immutable declaration records, with checked indices and separate
  mutable per-instance facts. [JavaScriptCore's bytecode design](https://webkit.org/blog/9329/)
  separates instruction storage and writable metadata. Verify every index,
  owner and target, reject malformed dormant bodies and compare results
  across current, mutated, stale and edited images.
* **Optimize the particular work being repeated.** For UHM, first measure
  guarded field layouts, receiver checks, copies and live storage.
  [CPython's adaptive specialization](https://peps.python.org/pep-0659/)
  suggests small guarded sites that cheaply abandon a bad assumption.
  Never cache a pointer into a movable register window. A failed guard must
  resume before the first unexecuted operation without repeating work.
* **For short callees, compare three paths.** T6374 should compare current
  scalar runs, an equivalent window ending at a branch, and a bounded lazy
  plan for those same bodies. Keep the existing frame contract, as
  [Sparkplug does for V8](https://v8.dev/blog/sparkplug). This experiment
  requires no native code. Derive PC boundaries from the original bytes.
  Preserve typed retirement, generation updates, exact fuel, exceptions,
  debugger and poll points at 255, 256 and 257. Check altered images,
  wide operands, single-use bodies and mixed workloads. Reject added plan
  complexity unless it improves on the simpler window in paired runs.
* **Keep full-process qualification separate.** T6370 still needs a new
  linked release compared with the previous release on identical programs.
  Repeat both orderings, include a one-file edit, verify the cache route
  and record dispersion. A faster isolated VM alone cannot qualify a CLI.
