# Where a script spends its time

The cost of running a short program depends on three distinct operations.
The installer or release builder prepares the standard library. The first
process checks a particular program and links its bytecode. Every process
must admit the selected program and create the mutable state it will use.
A precompiled library saves the first operation. It cannot by itself make
the other two cheap.

The [qualification log](runtime-qualification.md) identifies the measured
binaries and the [execution design](vbc-execution-and-startup.md) defines
the invariants. Here a cache miss means a new application home. OS caches,
the physical volume and concurrent work on the machine are separate
variables. A repeat starts a fresh OS process.

## One long run

The longest of five fresh launches of build 64g took 56.67 s. There was no
phase trace on that particular launch. A separate instrumented launch of
build 65 on the same busy Mac ran the same input, `hello.vr`, via
`verum run --interp --timings hello.vr`. Its stdout was exactly
`hello` followed by a newline.

| Interval observed by the parent | Duration | What the observation includes |
|---|---:|---|
| Start to first CLI status | 18.92 s | Process launch, CLI and file preparation, lookup of an empty cache |
| Status to last reported validation phase | 6.56 s | Source, parsing, library metadata, safety, type checking, verification, CBGR and other checks |
| Construction of VBC | 27.92 s | Archive selection, resolution, layout and code generation |
| End of VBC construction to output | 0.16 s | Setup of the VM, entry and delivery to the output pipe |
| Output to exit | 4.30 s | Return from execution, cache preparation and publication, destruction and exit |

Total wall time was 57.86 s. Child user and kernel time summed to 3.52 s.
The difference cannot be assigned to any individual OS resource without
additional tracing. In particular, the 27.92 s interval is elapsed time
inside a phase, not CPU time spent emitting instructions. Repeated fresh
launches took 10.77, 8.07 and 7.04 s, each using 3.24–3.29 s of CPU.
The first output arrived after 2.90–3.26 s in those three runs. The
post-output delay matters to scripts in a pipeline even if the user
already sees output. A CLI timer stopped at VM return misses that delay.

## Why a precompiled library was still expensive

1. The source path builds a declaration environment. A trace on build 65
   scoped 159 modules and built 137 registry entries. This is a different
   graph from the set of executable bodies needed at run time.
2. The archive loader harvested the bare name `print` before code generation
   would select the built-in output instruction. One name reached nine
   qualified candidates in six modules. Following owners led to eleven
   decoded members. Of 18,511 functions under consideration, 7,180 survived
   selection, including 3,642 in collections and 2,309 in base. In another
   fresh trace, library application took 1.40 s, compared with about 11 ms
   generating the user body. The release already contained the library.
3. Each imported body can add constants, layouts, remapped IDs and evidence
   needed to check calls. A larger linked image increases the work of
   serialization, compression, publication, subsequent decoding, validation
   and teardown. The cost can therefore persist on a hit. On a traced hit
   the first CLI status took 340 ms and output followed about 8 ms later.
   The status line on this path comes **after** cache validation.
4. A cold source compile in a build with AOT support also obtains target
   layout. Initializing unrelated LLVM targets here brings additional code
   pages into a short-lived process. A VM trace reporting no target request
   only describes the VM. It cannot prove the compiler avoided LLVM.

These observations set the order of work. Correct the dependency graph
before tuning the codec. Select a built-in only when name resolution
permits it. Keep argument, formatting, local binding, alias, wildcard,
qualified import and sibling requirements intact. A type-only dependency
need not automatically bring all of its executable bodies into a script.
Keep static archive bytes borrowed and decode a shared page once per
archive instance. Share only successful decodes. Check each member and
the caller's authority independently.

## What to measure after reducing the graph

| Observation | Next experiment | Required controls |
|---|---|---|
| A fresh no-import program still builds much of the registry | Resolve names against a precomputed export and implementation index, then open only the required declaration shards | Ambiguity, shadows, protocol implementations, negative lookups, diagnostics and source ranges |
| A small import brings in thousands of unrelated functions | Store per-symbol references, relocations and evidence in the baked image. Bind only reachable segments in the program | Closures, constructors, dispatch witnesses, generic instances, cycles and an invalid owner |
| A small VBC hit still performs target discovery | Collect machine requirements during instruction validation for the complete final image, including synthesized wrappers | Explicit targets, constructors, a query in an unused body and operands resembling instruction headers |
| A hit scales with project size | Reuse one manifest snapshot per invocation. Derive project policy and hashes from those same bytes | Symlinks, a new sibling, deleted inputs, changed permissions, policy changes without a source edit |
| Delay after output grows with cache entries | Separate encode, publish, pruning and teardown. Measure a fresh cache and a near-full cache with concurrent writers | Crash-safe publication, stale writers, space bounds, read-only homes and no replay after execution |
| Studio repeats work on identical inputs | Share immutable validated images by content and policy generation within a process | Fresh globals, constructors, permissions and heap on every invocation. No transient grants carried over |

The target for the standalone runtime is a small host with VBC, a
version-matched library index and independently addressable library data.
Source navigation, Studio and native compilation can use additional
components. Normal interpreted execution should work offline once the
runtime profile is installed. Native cross-compilation must retain a
separate target-specific layout and backend admission path. Deferring a
backend constructor in a monolithic binary does not split the package.

## Execution after startup

In build 65 the 10-million-iteration recurrence returned 114978 both with
an explicit `step` call and with its arithmetic in the loop. Two unprofiled
warm trials took 424.48 and 425.96 ns per iteration with the call, versus
306.91 and 358.30 ns inline. The difference includes all changes to the
emitted loop, including register lifetimes. It is not an isolated call cost.
Separate sampling showed work in typed destruction, allocation of work
queues and register access. The first optimization is to recognize types
with a proven trivial destruction plan. Retirement, generation changes,
exception ownership and budget exhaustion remain observable.

The `script_loop` cases in `dispatch_microbench` isolate the ordinary
fixed-arity call path and retirement of a single integer. A checked run
first confirms the dynamic instruction count, call count, result and empty
stack. Each timed invocation starts with a fresh execution budget on the
same validated module. Reset and checking the result are outside the
timed interval. Use the same feature set on both sides.

```sh
cargo bench --locked --profile release -p verum_vbc --no-default-features \
  --features compression,table_dispatch --bench dispatch_microbench -- script_loop
```

An Apple Silicon comparison used the same benchmark source and isolated
release builds before and after changing only the direct-call and trivial
retirement handlers. The temporary benchmark manifest omitted the unused
`verum_types` dev dependency. The module executes 200,000 iterations,
returns 534766 and never targets a native backend.

| VBC program | Instructions | Calls | Before, ms | After, ms |
|---|---:|---:|---:|---:|
| Inline arithmetic | 1,800,006 | 0 | 17.41 | 17.41 |
| Inline with integer retirement | 2,000,006 | 0 | 56.07 | 40.56 |
| Direct call | 2,200,006 | 200,000 | 33.43 | 50.21 |
| Direct call with integer retirement | 2,400,006 | 200,000 | 72.86 | 41.49 |

The first direct-call result had high variance under concurrent compilation.
Reversing run order gave 31.68 ms for the changed code and 33.26 ms for
the baseline. The inline controls took 18.18 ms and 18.80 ms respectively.
Twenty interleaved process pairs in Criterion test mode gave median CPU
times of 76.90 → 72.33 ms for direct calls and 153.10 → 80.37 ms for
calls with retirement. Process time includes validation and the untimed
control run. Only the reduction for integer retirement was large and
consistent. Retain the cross-checks on mixed workloads and ordinary release
builds before drawing conclusions about call throughput.
