# Measuring the cost of an interpreted application

An invocation has several costs that scale independently. Measure time to
first stdout, total process time, CPU, resident peak and the observed execution
route. A program can print promptly and still spend seconds serializing a
library closure before the process exits. A fast VM loop can coexist with a
slow first call.

## Repeatable experiment

Use a trusted release binary and an existing private scratch directory. The
driver starts a fresh process each time. It isolates the Verum home and leaves
the OS page cache intact. It records the executable digest and the input file
digests. On POSIX, CPU and peak RSS come from the individual child's wait
status. RSS includes shared pages. The first byte is observed through a pipe
and includes the application's output buffering.

```sh
python3 -B scripts/ci/measure_interpreter_workloads.py \
  --work-dir "$work" --verum "$exe" --project-cache \
  --channels 32 --stages 12 --samples 1024 --repeats 3
python3 -B scripts/ci/measure_interpreter_workloads.py \
  --work-dir "$work" --verum "$exe" --project-cache \
  --channels 96 --stages 24 --samples 1024 --repeats 3
python3 -B scripts/ci/measure_interpreter_examples.py \
  --work-dir "$work" --verum "$exe" --repeats 3
```

The calibration program computes a sequence of piecewise transforms on each
sensor stream and reduces the readings to one checksum. An independent Python
calculation supplies the expected bytes. Both layouts run the same arithmetic.
One layout uses a single source file. The other gives each channel a sibling
module. Increasing the channel count increases the number of modules and
declarations. Increasing the sample count changes runtime work while keeping
the number of functions fixed.

To isolate per-module work, hold the program constant and vary the number
of siblings. The generator groups adjacent channels, retains one import per
channel and edits the same function in each layout.

```sh
for modules in 1 8 32 96
do
  python3 -B scripts/ci/measure_interpreter_workloads.py \
    --work-dir "$work" --verum "$exe" --project-cache \
    --channels 96 --modules "$modules" --stages 24 --samples 1024 \
    --repeats 1 > "$work/partition-$modules.json"
done
```

Each layout gets a clean run, unchanged repeats, one modification to the last
stage of the last channel and one repeat of that edit. A hit is counted only
when the timed route confirms it. Remove `--project-cache` to measure older
builds or projects that require full admission every time. The driver then
requires `ProjectInterpreter` even for repeats. Mismatched stdout, timeout,
nonzero exit or an unexpected route fail the report.

The second driver checks a DEFLATE decoder, a bytecode interpreter written
in Verum and a terminal layout example. To add a separately maintained case,
pass `--input PATH --stdout EXPECTED_FILE` to the first driver. It copies a
self-contained script or a project manifest and its `src` tree. The reference
output must come from an independent check. Review programs before running
them. An isolated working directory still permits host calls.

## Cross-runtime control

Run the same integer operations in a new process per sample. Supply direct
executable paths. The shorter script comparison also accepts `--deno`.

```sh
python3 -B scripts/ci/compare_project_hosts.py \
  --work-dir "$work" --verum "$exe" --python "$python" \
  --node "$node" --bun "$bun" --deno "$deno" \
  --channels 96 --modules 96 --stages 24 --samples 1024 --repeats 3
```

The shared coefficients produce 96 independent transfer curves with 24
stages each. Every run makes 98,304 calls to the reading functions and
2,359,296 calls to the individual stages at source level. Integer intermediate
values fit exactly in JS numbers. Node, Deno and Bun run identical ES modules.
CPython can write its usual import cache. All five use separate application
trees and homes on the same filesystem. The order rotates after each phase.
The change touches only the final leaf module and advances its timestamp
even on a filesystem with one-second resolution. The driver checks the
complete output and process status on every invocation. Verum must additionally
confirm the expected cold or cached route.

The first run and the first run after editing each contribute one observation.
The unchanged result is the median of three fresh processes. The measurements
include preparation and execution. Each language retains its normal semantics
and validation obligations. This comparison does not measure a standalone
JIT, or the VM in isolation.

On one busy macOS arm64 machine, the 97-source-file workload produced
`395785` and, after editing, `396809` on all five hosts. The Verum runtime
had embedded library data and no bundled LLVM or Studio (build 80, executable
digest prefix `0ea1100a`). The outputs below are child CPU milliseconds and
resident high-water marks in decimal MB. Shared pages count toward RSS.

| Host | First CPU ms | Repeat CPU ms | Edited CPU ms | First peak MB | Repeat peak MB |
| --- | ---: | ---: | ---: | ---: | ---: |
| Verum 0.1.0 | 27,059 | 993 | 27,322 | 1,481 | 281 |
| CPython 3.12.8 | 239 | 154 | 163 | 17 | 16 |
| Node 24.13.0 | 263 | 284 | 288 | 333 | 340 |
| Bun 1.4.4 | 215 | 199 | 238 | 50 | 44 |
| Deno 2.9.8 | 248 | 196 | 185 | 229 | 198 |

The first Verum process took 82.97 seconds of elapsed time under contention.
These observations identify the scale of the gap for this particular program.
Use repeated paired trials on an idle host for release decisions. In particular,
a language can spend more CPU than elapsed time by using multiple cores.

## Baseline on macOS arm64

One run of the 32-channel case on the 150,569,664-byte embedded runtime
(SHA-256 `4a6c5ff2f8d794fef65e55cec0651290f040207458d169c7f4c9dd1f162a0666`)
used 2,120 lines of Verum in either layout. Wall times below are individual
observations in milliseconds on a loaded machine.

| Layout | First start | Unchanged | One edit | After edit, unchanged |
| --- | ---: | ---: | ---: | ---: |
| Single file | 2,762 | 409 | 2,268 | 533 |
| Project with 33 files | 11,859 | 10,158 | 9,868 | 10,244 |

The unchanged project spent 10,000 ms of CPU and invoked the compiler again.
In a separate profiled run, type checking took 8,148 ms out of 10,514 ms.
The sibling loop creates a checker per module. A shared metadata archive
still leaves per-checker registration of imported declarations and protocol
implementations. The cost of that loop remains relevant on a clean start and
on edits even when whole-program bytecode can be reused.

An intermediate build with project replay (build 78, 148,058,608 bytes)
ran the partition experiment on the same architecture. Each layout had
12,104 lines, 96 imports and identical output digests before and after the
same leaf edit across layouts. The table uses child CPU seconds from the
first invocation of each phase. Other builds were running on the machine.

| Siblings besides main | First start | First unchanged repeat | One edit |
| ---: | ---: | ---: | ---: |
| 1 | 4.32 | 0.84 | 4.46 |
| 8 | 5.77 | 0.85 | 5.60 |
| 32 | 10.98 | 0.94 | 10.65 |
| 96 | 22.60 | 0.82 | 23.75 |

With 96 siblings, the first unchanged process took 846 ms of wall time and
peaked at 282 MB. Build 77, which recompiled on every project invocation,
took 23,544 ms and peaked at 1,484 MB for that repeat. The 78 experiment
also uncovered invalidation gaps involving redirected mounts and empty
directories. Include those controls when qualifying subsequent builds.

Keep compilation failures separate from performance results. Preserve the
failing source identity, diagnostic codes and exit status. Use the same
inputs again once the underlying failure has a regression test.

## Counting repeated work on a release host

The following diagnostic run separates per-file work from executable size.
It uses the same generator as the timing experiment. Run the timing
experiment separately with `--project-cache`. Enabling trace environment
variables makes a project ineligible for replay.

```sh
for n in 1 8 32 96
do
  python3 -B scripts/ci/measure_interpreter_workloads.py \
    --verum "$exe" --work-dir "$work" --trace-stdlib-work \
    --channels 96 --modules "$n" --stages 24 --samples 1024 \
    --timeout 600 > "$work/stdlib-work-$n.json" || exit 1
done
```

The `verum.stdlib-work/1` report requires successful interpreter routes and
the exact expected output. It uses a fresh home for both the original and
the edited program. It omits timings because printing every registration
changes the cost of the run. Match the executable and input digests against
the regular run. The generated sources declare no protocol implementations.

On build 80, each layout had 12,104 lines. The following counts were identical
before and after a single function edit. Every one of the 25 call sites
scaled in proportion to the number of source files.

| Layout | Source files | Registration events | From `register_source_impl` | Functions retained in primary maps |
| --- | ---: | ---: | ---: | ---: |
| Script | 1 | 720 | 642 | 9,801 |
| Project, 1 sibling | 2 | 1,440 | 1,284 | 9,801 |
| Project, 8 siblings | 9 | 6,480 | 5,778 | 9,801 |
| Project, 32 siblings | 33 | 23,760 | 21,186 | 9,801 |
| Project, 96 siblings | 97 | 69,840 | 62,274 | 9,801 |

The registration trace records calls that reach the indexing step in
[`register_impl`](../../crates/verum_types/src/protocol.rs), after coherence
checks and before final deduplication. The source column selects its caller
in `register_source_impl` (line 5864 in this build). Inspect the matching
source revision when interpreting caller locations. Multiple events may
refer to the same declaration. The trace does not quantify the number of
unique declarations, work rejected earlier or the time spent in each call.

All cases had seven graph seeds and reached 56 qualified names in eight
modules. The primary closure took two passes and retained 9,801 of 18,511
function mappings from 11 archive entries. The pass count includes only
the primary keep-set loop. The report records additional first-group
mappings selected by the second pass separately. It does not count complete
second-pass module merges, later supplemental lookups or instructions run.

This separates two optimization targets. Reducing the number of linked
bodies can reduce the cost common to both layouts. To eliminate the
per-file slope, check the library's own contracts once and measure how
much work remains for bindings specific to each consumer. Track both
counts along with ordered diagnostics and program results. Fewer trace
events alone cannot establish correctness or a speedup.

## Project admission and replay

The unit of reuse is a previously checked executable VBC image. The runtime
selects the entry and resolves installed sources before looking up the image.
It isolates project invocation from explicit file execution. The project key
includes the logical and physical entry identities, entry bytes, actual
manifest bytes, ordered source membership, tool and standard library identity,
effective features, optimization settings and verification policy. Command-line
arguments belong to the current execution and can change between hits.

Source hashes alone cannot decide whether a previous compilation still applies.
For example, a mount that found `sensor/mod.vr` previously tested `sensor.vr`
first. Adding a symlink at the first path can change the binding while every
old source still has the same bytes. An empty directory can also cause a
warning for an inline module. The compiler records the observations made by
the real lookup and header validation loops, including negative probes. An
unknown result, redirected import, incomplete source discovery or a compiler
diagnostic prevents publication. A mismatched observation rejects a hit before
the payload is admitted. The descriptor and payload checks detect accidental
corruption. They provide no authentication against a malicious cache writer.

If an import search fails partway through, the checker may continue with
declarations already in its registry. That invocation cannot populate the
cache. The same rule applies when a compile-time builtin observes a capability
outside the recorded inputs, such as environment variables, version stamps
or build assets. The evaluator marks its originating session ineligible even
when the query happens inside a nested call. No environment values are saved.

The runtime checks the decoded image, selects the project entry from the
current source snapshot and passes current arguments through the normal VM.
It restores the source directory from the current input before constructors
run so relative FFI library references have the same search order on a hit.
A failure after starting execution is final. Retrying the compiler at that
point could duplicate writes or other user-visible actions. The route timer
ends at VM completion. External process timing also includes cache publication.

## Boundaries for sharing library state

Project checking first registers declarations from each sibling, then processes
its ordered mounts. Each file owns its constraints, overloads and diagnostics.
Inherent methods are shared across siblings and can change during this pass.
Reusing a completed type checker by module name alone could replay another
owner's visibility, evidence or substitutions. A reusable library interface
must separate immutable inputs from checker-local state.

* Query the versioned archive's public name directory by owner. An absent
  qualified name can still have a valid spelling without the root prefix.
  Resolve candidates by the same ordered rules as a source import.
* Bind a checked implementation header to the declaring source and lexical
  environment, the active target and features, and the exact metadata
  generation. Keep generic binders, receiver and protocol arguments, bounds,
  associated families, visibility, method contracts and spans.
* Instantiate fresh local variables. Repeat coherence checks and produce
  diagnostics in source order. Compare accepted and rejected cases against
  ordinary checking, including shadowing and changed method sets.

The first rule is implemented by the archive directory. The following
semantic representation remains a design for the next stage.

### Where to put checked headers

A 404-sample main-thread profile of the 33-file project on build 76
contained 337 stacks in import processing. Of those, 247 reached
`register_stdlib_impls_for_target`, 225 reached `register_impl_block_expected`
and only four included `implementations_for_owner`. These counts overlap.
Caching a list of candidate addresses alone leaves method elaboration,
associated bounds and declaring-scope type resolution on the hot path.

| Data | Lifetime | Identity and invalidation |
| --- | --- | --- |
| Owner directory | One immutable metadata generation | Canonical declaring key to an ordered slice of implementation IDs. Keep distinct raw evidence even when registration coalesces equal declarations. |
| Checked header | One validated declaration and lexical environment | Store source position, declaration identity, target, protocol arguments, binder slots, obligations, associated assignments and member signatures. Bind to source digests, imported interfaces, target and feature settings. |
| Instantiation | One checker | Resolve binder slots to fresh variables. Check visibility, coherence, substitutions and deferred obligations under the importing scope. A failed or cancelled registration publishes no local receipt. |
| Execution body | One linked program | Select from the validated archive using the chosen declaration and its call dependencies. Keep runtime dispatch, constructors and implicit calls in the closure. |

An offset into a checked header can replace repeated syntax traversal only
when the archive validates that offset and its owner. Preserve the original
source spans and the order in which obligations become visible. A source
edit must invalidate dependents when its public contract or available
implementations change, including a newly ambiguous resolution. A body-only
edit still invalidates the affected executable closure.

Measure each compiler against the same clean and edited partition series.
Count shard reads, header instantiations, source-body decodes, obligation
checks and VBC bodies retained. Compare selected declaration identities,
diagnostics in order and executable output against full source checking.
Corrupt, incomplete, stale and cross-target records must be rejected before
any receipt becomes visible. This work and incremental checking after a
leaf edit remain open. The [VBC dispatch analysis](archive-dispatch-coverage.md)
describes the separate cost of retaining executable bodies after type checking.
