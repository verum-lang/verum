# Runtime qualification

## How to measure a stage

Use a private Cargo target and retain each exact release executable. Run
the [process benchmark](../../scripts/ci/measure_script_runtime.py) on
the same host and volume with a separate writable scratch directory.
For example, on a Mac with a matching local linker-signed build and
the DWARF file inside its dSYM, run

```sh
python3 -B scripts/ci/qualify_macos_runtime.py \
    --binary "$original" --dwarf "$dwarf" --destination "$work/staged" \
    > "$work/qualification.json"
python3 -B scripts/ci/check_host_tls_dependencies.py --binary "$work/staged/verum"
python3 -B scripts/ci/measure_script_runtime.py --work-dir "$work" \
    --verum "$original" --verum "$work/staged/verum" \
    --cold 3 --warm 30 --loops 15 --timeout 600 > "$work/samples.json"
```

The benchmark alternates the order of executables and starts a new process
for each sample. Cold means an empty script cache in an isolated home. The
file cache of the operating system stays warm. Both executables are hashed
before and after the run. Warm measurements require the cached VBC route.
Launch time includes process exit. The loop measures 200,000 iterations
inside the interpreter with `Time.monotonic()`, including integer arithmetic
and a function call. The result must be 534766. Each JSON report retains
the sources and individual observations. These are workload measurements,
not dispatch latency or a general language throughput score.

Pass `--trace-startup` to record an additional pair of fresh and cached
processes in a separate home after sampling. The parent observes first
stderr, first stdout and exit. The report includes the child's CPU time
where supported, the sizes of stored VBC payloads and the diagnostic stream
with phase timings. The uninstrumented startup distributions include
paired CPU samples where child resource usage is available. Pipe readers
can be scheduled late. A gap between wall and CPU time alone cannot
distinguish a disk stall from memory pressure or scheduling.

To compare launch and arithmetic with installed runtimes, supply the actual
executables, including the Python interpreter behind any version manager.

```sh
python3 -B scripts/ci/compare_script_hosts.py --work-dir "$work" \
    --verum "$original" --python "$python" --node "$node" --bun "$bun" \
    --cold 5 --warm 100 --loops 15 --timeout 600 > "$work/hosts.json"
```

The four scripts share a scratch volume. Their executables can live on
different devices. Check both device IDs and the reported command lines.
Each loop starts in a fresh process. Node and Bun can optimize it while it
runs. Compare end-to-end time separately from the time inside that loop.

## Apple Silicon distribution copy

2026-12-25, macOS 27.2.1 arm64, LLVM 23.1.8, workspace release profile.
The reference executable was linked from the local build 63, with source
inputs checked at `85758ae59` before the next stage. Other edits landed
while Cargo was collecting debug symbols. The captured and final executable
hashes match. This identifies an artifact without claiming a reproducible
build of the current branch.

| Artifact | Bytes | SHA-256 |
|---|---:|---|
| Release executable | 428,357,624 | `4420277c86d4fa0f18b929f338b6968017ab9fa022109ba1b7df192896493e03` |
| Compact copy | 352,320,624 | `1a81fc2763e3f0c09eabf6263134f05a97e8f4ff4f9929e0d8203924905eae5f` |
| Retained DWARF | 816,538,024 | `995e151bbcd082f5804a4aef9b4be37b43bbb354e60c115192af41c8851e0999` |

Removing local symbols and applying an ad hoc signature saved 76,037,000
bytes (17.75%). The 184,420,028 bytes of executable text, text address,
imports, exports and linked libraries matched. The same arm64 UUID
`DDF1A2A3-CEAC-3660-B9C8-EAF4BD9F6043` identified both images and their
DWARF. The external symbols resolved VM address `0x1002f0120` to
`run_stdin_at` in `file.rs:303`. The host dependency check passed.

| Interleaved samples | Empty cache, median ms | Warm median / p95 ms | Loop median / p95 ns per step |
|---|---:|---:|---:|
| Original | 13,841 | 309.05 / 358.25 | 420.76 / 442.72 |
| Compact | 11,629 | 309.13 / 335.86 | 428.91 / 445.08 |

The shared external disk was busy. One first launch took 59.6 seconds.
The earlier original-only run measured medians of 3,843 ms with an empty
cache, 320.25 ms warm (100 launches), and 452.57 ns per loop step. These
data establish the size saving. They do not establish a speedup.

The packaging probe operates only on a new local copy. Keep the original
and archive its symbols by architecture, UUID and digest. Distribution
signing, notarization, clean-machine startup and other hosts require their
own qualification. The default Cargo profile and release workflow retain
their diagnostic symbols.

## Execution and cache baseline

Build 64g used LLVM 23.1.8 on the same host, a frozen source tree based on
`7d05f9633`, and the first cache-policy and route-reporting changes. The
4,174 tracked build inputs in the measurement manifest matched after Cargo
completed. The binary captured after link matched the final release artifact,
428,737,144 bytes, SHA-256
`3e329fa5da22ed20dbd915ef0720936bb1e65f5848621b29bf31534fa57f5c5c`.
The 379,520-byte increase over build 63 includes other compiler and library
changes between revisions. Both measurements use unstripped executables.

| Pair and order | Empty cache, median ms | Warm median / p95 ms | Loop median / p95 ns per step |
|---|---:|---:|---:|
| During debug symbol generation, 63 | 9,556 | 341.88 / 389.65 | 430.65 / 747.88 |
| During debug symbol generation, 64g | 40,367 | 338.81 / 415.49 | 426.29 / 460.70 |
| After Cargo finished, 64g | 13,717 | 328.21 / 384.98 | 421.28 / 467.14 |
| After Cargo finished, 63 | 19,877 | 327.37 / 392.12 | 425.73 / 1,125.85 |

Each row contains 30 warm launches and 15 timed loops. The first pair used
three empty homes per executable and the second used five, reversing the
starting order. The cold ranking changed and the slowest empty-cache run
lasted 50.34 seconds. The shared volume remained busy. Repeat on an idle
host with filesystem latency recorded before using these data for a speed
claim or a regression threshold.

The default host archive contained 587 modules and 53,181 functions in
30,359,076 bytes. The producer reported zero unavailable operations. Both
the panic-stub scan and the explicit unavailability marker scan passed.
The default bake excludes two runtime-gated inputs. These checks do not
establish completeness of library implementations or validity of proofs.
For example, the archive retains diagnostics for unsupported BLAKE3 XOF
and SQLite scrypt paths.

This stage exposed two failures for a standalone file named `main.vr`
and a third failure for inconsistent parse-error exits in the 60-test CLI
and VM run. Its measurements are a baseline for the next stage.

## Shared interpreter entry

Build 65 used the same source base as 64g, with the shared VM entry,
session-scoped machine facts, one source snapshot per invocation and
descriptor-first VBC lookup. Both bakes produced the same archive, BLAKE3
`ede428221b7556c5bfd452e2aee96649003e71bc85282149bc61cc7f41fa9bc9`.
The unstripped executable grew by 45,888 bytes to 428,783,032 bytes,
SHA-256 `dd918661c38f6ccc667517aeff6d03f8ebb7cd5ae98a3f5d59b336ab5dec1ece`.

| Build | Empty cache, median ms | Warm median / p95 ms | Loop median / p95 ns per step |
|---|---:|---:|---:|
| 64g | 9,940 | 324.30 / 490.93 | 423.94 / 552.79 |
| 65 | 13,713 | 326.21 / 497.26 | 426.75 / 457.94 |

Each executable ran in five new homes, 30 warm processes and 15 timed
loops while the host was generating debug symbols. The longest fresh
launch took 56.67 seconds. There is no demonstrated startup or interpreter
speedup. A standalone VBC hit did avoid the Git process probe.

The combined test harness linked the release libraries and used the real
CLI for child processes. All three earlier failures passed. Of 87 checks,
86 passed and one expected a report when cancellation preceded the first
instruction. The VM records a report only after dispatch. A separate
two-entry directory with a `mod.vr` and no manifest ran the selected file
once but rejected it on a cache hit as ambiguous.

### Cost before reducing the library closure

All 4,175 inputs in the build 65 manifest matched at completion. The
producer reported zero unavailable operations, the stub scan found none
and the explicit runtime-unavailable scan decoded 587 of 587 members with
no matches. The same six other implementation notices remained.

The [startup investigation](script-startup-analysis.md) separates the
57.86 s instrumented observation from the earlier 56.67 s sample.
A separate process comparison on the same Mac, during symbol generation,
used one new home per host and workload, five warm launches and three
timed loops. Verum used the external development volume. The other three
executables were on a different device. All four ran their inputs on
the development volume.

| Runtime | Hello in a new home, ms | Warm median wall / CPU, ms | Warm loop median, ns per step |
|---|---:|---:|---:|
| Verum 65 | 14,269.56 | 329.44 / 319.10 | 419.15 |
| Python 3.12.8 | 16.88 | 15.86 / 13.17 | 81.79 |
| Node 24.13.0 | 30.24 | 27.97 / 26.71 | 5.53 |
| Bun 1.4.4 | 36.34 | 10.68 / 7.38 | 16.92 |

This small sample motivates the investigation. It cannot establish
portable speed ratios. In particular the costs of populating an empty
home include any local compilation and publication performed by the host.

## Isolating the script closure on one SSD

Both executables, all four language runtimes and the test homes were on
the same internal APFS volume on the Apple Silicon Mac. Build 65 is the
original executable above. The candidate reused the release dependencies
from the 65b build, with its CLI compiled and linked separately by rustc
on the SSD. Its 4,175 source and build input checksums matched the frozen
inputs. Its SHA-256 is
`c89453db975bd5bc9fb5ca20219024627e76712f361894270f258d5cf6791b85`.
This measurement predates the direct-call operand, manifest snapshot and
deferred CLI parsing experiments. It does not qualify a distribution.

The comparison ran `scripts/ci/measure_script_runtime.py` with two
`--verum` arguments, `--cold 5 --warm 30 --loops 15 --trace-startup`.
The two traced processes per executable are separate from the timing
samples. The cache column counts bytes in the VBC payload only. Every
process printed the expected result. The loop returned 534766 after
200,000 steps.

| Executable | File bytes | Hello VBC bytes | Miss wall / CPU, ms | Hit wall / CPU, ms | Loop ns/step |
|---|---:|---:|---:|---:|---:|
| 65 | 428,783,032 | 5,713,380 | 6,640.96 / 3,329.84 | 494.73 / 362.03 | 532.90 |
| 65b SSD | 428,780,264 | 603 | 1,858.80 / 795.97 | 33.22 / 23.32 | 330.04 |

These are medians under concurrent build load. The trials include all
changes between the binaries. The CPU measurements and the exact payload
size distinguish the change in work from variability in elapsed time.
The run does not isolate the contribution of a single optimization.

A second run used `scripts/ci/compare_script_hosts.py` with
`--cold 5 --warm 100 --loops 15`. Each launch starts a new process.
The loop timing comes from inside the guest. It excludes process startup.

| Runtime | Miss wall / CPU, ms | Hit wall / CPU, ms | Hit wall p95, ms | Loop ns/step |
|---|---:|---:|---:|---:|
| Verum 65b SSD | 1,028.06 / 748.61 | 30.45 / 21.39 | 56.70 | 343.74 |
| Python 3.12.8 | 27.94 / 16.51 | 26.90 / 15.69 | 50.46 | 99.40 |
| Node 24.13.0 | 50.44 / 32.65 | 45.62 / 31.20 | 91.27 | 12.68 |
| Bun 1.4.4 | 21.82 / 9.65 | 17.90 / 8.89 | 47.75 | 14.01 |

The comparison supports continuing work on source checking, process
startup and VM execution separately. No threshold is waived on the basis
of a faster cache hit. The 22 ms warm-launch target remains open.

The phase trace for the SSD candidate shows zero requested names for
the built-in output call. No execution target was requested on either
path. One traced miss still used 582.65 ms for type checking inside a
691.13 ms interpreter pipeline, including 345.6 ms missing from the
fine-grained type checker counters. That pipeline timing excludes both
launch and teardown. The declaration registry still covered 159 modules
and built 137 entries. A small executable closure does not imply a small
declaration environment.

The release archive was 30,359,076 bytes. All 587 members decoded. The
archive scanners found zero lenient panic stubs and zero explicit
runtime-unavailable markers. Six strings require interpretation, including
messages about SQLite scrypt, BLAKE3 extended output and file descriptor
passing. A successful archive scan does not establish support for these
operations or prove the standard library.

### Packaging and command construction

Running `scripts/ci/qualify_macos_runtime.py` on the SSD candidate reduced
the executable to 352,692,464 bytes, saving 76,087,800 bytes. The separate
818,825,660-byte dSYM resolved a local frame in `run_prepared` to
`file.rs:534` with UUID `7B2E3722-ABB9-3A86-B706-449DE1204287`.
This is local ad-hoc signing for an experiment. The release service must
retain the matching symbol file for each distributed build.

Deferring argument construction until a command is selected initially
changed the help headings for 11 commands. After removing the accidental
descriptions from flattened argument groups, all 132 checked help pages
matched the original output. Forty alternating launches per executable
on the same SSD measured median wall times of 29.81 → 29.18 ms for
`--version`, 32.48 → 32.74 ms for `run --interp hello.vr` and
33.32 → 32.55 ms for `run hello.vr`. The two script commands used
verified VBC hits. These small differences do not establish a meaningful
end-to-end latency win from argument handling.

### Cost paid before a cached script runs

On the Apple Silicon host, the unstripped release executable measured in
stage 66 occupied 428,815,448 bytes. Its SHA-256 was
`64b42a078e398349b2bcf2235ace7e1cf6cda39007db7613927a027aee43a394`.
Ten alternating pairs of fresh processes used an isolated home with a
verified script-cache hit. Median child CPU time was 19.419 ms for
`--version` and 20.562 ms for a cached hello. The median of the paired
differences was 0.994 ms. Both commands pay for the loader, global
initializers and common CLI setup. This comparison cannot isolate the
cost of parsing CLI arguments or executing bytecode.

Two separate launches with `DYLD_PRINT_INITIALIZERS=1` visited the same
11,972 initializer addresses in the executable, in the same order after
adjusting for the image slide. To reproduce the attribution, keep the
unstripped host, its matching archives and the linker's debug map.
Correlate the addresses with Mach-O function and object records
(`N_FUN` and `N_OSO`). Of these slots, 11,238 mapped to Z3 objects
selected through the SDK by `verum_mlir_sys`. The identified wrappers
include 11,035 guard checks for 262 distinct registration symbols.
The guards can suppress duplicate registrations. Counting slots alone
does not measure CPU time. Another 731 slots had no object attribution.
The workspace solver archive had the same ordered initializer list.
Replacing one archive with the other would still leave these guards.

A separate small Rust host compared the same entry point with and without
the static solver linked. The linked variant passed satisfiable and
unsatisfiable controls before timing. Across 80 alternating pairs after
five warmups, median wall time moved from 5.67 to 7.84 ms, child CPU
from 2.63 to 4.51 ms and size from 465,176 to 30,907,464 bytes.
This experiment gives no size or latency guarantee for the full CLI.
A component split must preserve verification, include the solver in the
appropriate component and check the final runtime's actual link map.

## Archive admission and script execution on the internal SSD

These stage numbers identify local arm64 builds with LLVM 23.1.8. Each
row compares two executables in the same run. The process benchmark
alternated their order for 10 empty-home launches, 100 verified hits and
20 timed loops per executable. The table gives medians. Compilation and
symbol generation overlapped some measurements. In particular, the same
stage 67 took 625 and 877 ms in two runs. Compare within a row.

| Builds | Empty cache, ms | Child CPU on miss, ms | Cache hit, ms | Loop, ns/step |
|---|---:|---:|---:|---:|
| 66 → 67 | 725.00 → 624.69 | 697.42 → 591.80 | 30.84 → 30.02 | 256.89 → 266.43 |
| 67 → 68 | 877.13 → 670.53 | 640.83 → 548.78 | 34.88 → 33.69 | 257.34 → 218.47 |
| 68 → 69 | 577.00 → 533.66 | 546.93 → 513.38 | 29.14 → 29.88 | 214.59 → 213.27 |
| 69 → 70 | 495.06 → 455.23 | 485.37 → 438.88 | 26.31 → 26.39 | 209.24 → 207.68 |
| 70 → 71 | 458.54 → 441.00 | 437.09 → 427.87 | 25.89 → 26.41 | 210.60 → 209.92 |

| Build | Executable bytes | SHA-256 |
|---|---:|---|
| 66 | 428,815,448 | `64b42a078e398349b2bcf2235ace7e1cf6cda39007db7613927a027aee43a394` |
| 67 | 428,804,648 | `7bc42942ffeb908e9a7de5df5972ab96e74b9153ee6ba79553237fb384a13a04` |
| 68 | 428,872,072 | `d55d504fe9fc322f6ba310e5c441301cfe29f94664f758b503aff6f3b5918e8b` |
| 69 | 428,856,184 | `99993f33c973b02eccc2db6c25a9489a0d2b6fb4649002b799a47c5ddea6dfa7` |
| 70 | 428,852,232 | `2f5db27afcb27909f0445168f5bf9c13121a50eadd47836b8483705b25e8d228` |
| 71 | 428,859,848 | `61de0c07f55e76b1084146f4053badcea3746b2178240a12a58da07c1925972c` |

The traced hello program produced a 603-byte cached VBC payload in every
pair. Two separate fresh traces of stage 70 spent 277 and 312 ms preparing
imports. The second trace took 488 ms from spawn through exit, including
0.67 ms to prepare, publish and prune the script cache after execution.
This points to the cost of checking declarations on a miss. A fresh
process with a cache hit already skips that work.

Archive names, declarations and checker admissions have different
lifetimes. Stage 70 shares decoded function descriptors between aliases
within one immutable index. A scan of 2,049 shards found 75,168 function
keys for 48,630 distinct slots. A checker's decision to admit a declaration
still depends on its owner, imports and lexical scope. In particular,
declaration lookup must preserve the difference between an unmounted
context (`E605`) and a mounted context without a provider (`E613`).
The release checks use the actual archive for both cases. A compiler
built with automatic precompilation disabled and no matching SDK cannot
qualify archive-dependent project and import tests.

Stage 71 uses the same layout for type aliases. On this archive, 20,136
type keys select 7,459 slots. Re-encoding all 2,049 decoded shards produced
the same 81,767,892 uncompressed bytes as the previous reader. The wire
format was already deduplicated. The change saves allocations when opening
shards. It cannot reduce the size of the embedded archive. The count over
all shards is an upper bound on the opportunities in a single process.

The stage 71 inputs were checked against `8eaf11bc4`. For a focused
regression check use the full release CLI and a fresh home. Compare
`run --interp` on the same source twice, checking the first execution,
the cached route, stdout and diagnostics. These cases distinguish the
source and execution constraints.

| Input change | Required result |
|---|---|
| Use `Config.has("key")` with no import of the standard context | Reject during type checking with `E605` |
| Mount `core.context.standard.{Config}` without a provider | Reject the method call with `E613` |
| Keep the mount, add `using [Config as settings]` and call `settings.has("key")` | Keep the declared context owner through lowering and avoid a spurious unused-context warning |
| Use a real filename shaped like a virtual input label | Enforce normal path and policy checks |
| Run anonymous stdin with dangling symlinks named after the virtual labels | Produce the program output without a filesystem warning |

See the [archive closure tests](../../crates/verum_compiler/tests/archive_closure_budget.rs)
for checks on the emitted context operands and the [manifest snapshot
tests](../../crates/verum_cli/tests/script_manifest_snapshot.rs) for
filesystem and unsaved-buffer cases. A successful compilation of an
uncalled function alone gives no evidence that a provider ran.
The [CLI dispatch test](../../crates/verum_cli/tests/archived_context_execution.rs)
installs a provider, replaces it in a nested scope and reads it again
after that scope ends. All three spellings must print `true`, `false`,
`true` on separate lines on both routes. An invalid edit to that same
file must fail before printing anything.

### Matched comparison after the builds finished

The process benchmark accepts repeated `--verum` arguments. Supply the stage
66 executable, the stage 71 executable and its compact copy together with
`--cold 16 --warm 100 --loops 30 --trace-startup`. The results below
show median and p95 on macOS arm64. With just 16 misses, the upper
percentile is sensitive to a single observation.

| Image | Empty cache, ms | Cache hit, ms | Loop, ns/step |
|---|---:|---:|---:|
| 66 | 648.04 / 702.33 | 24.45 / 26.41 | 254.48 / 262.73 |
| 71 | 424.20 / 450.84 | 24.13 / 26.17 | 209.22 / 217.81 |
| 71 compact | 424.23 / 433.10 | 23.54 / 26.09 | 209.30 / 215.45 |

The full executables differ by 44,400 bytes. The reduction in median
elapsed time on a miss was 34.5%, with child CPU time falling from 632.66
to 412.35 ms. The loop cost dropped 17.8%. A cache hit changed by 0.33 ms,
small relative to the sample spread. The separate stage 71 trace spent
264.5 ms preparing imports on a miss. On a hit the measured interval from
script preparation through VM return was 0.847 ms in a 24.09 ms process.
Measure the work before that interval and the time to exit separately.

The 352,747,664-byte compact copy has SHA-256
`173133aacc928ddf0088495f1dd20049581c55ce64f3cca91531289c9f880b46`.
The matching UUID `8629B717-E319-3C76-B1AF-5300FF2EAE03` resolved a
frame in `run_prepared` to `file.rs:595`. Both executables still contain
the native backend, Studio and the standard library. The 30,370,712-byte
VBC archive has SHA-256
`6b7830769333d10004539637314033504f49196e745a3588f57dec1a5b7b850f`.
The producer and runtime marker checks reported zero unavailable
operations. Six other strings remain for manual review, including notices
for scrypt, BLAKE3 extended output and file descriptor passing. Archive
coverage alone cannot certify the behavior of every operation.

An independent run of the host comparison used the compact image with
`--cold 10 --warm 100 --loops 20`. The four executables and their script
homes were on one volume. Each column gives the median for the same
workload. A fresh home exercises each host's normal first invocation.
The JavaScript engines can optimize the loop during execution.

| Host | Fresh hello, ms | Repeated hello, ms | Loop, ns/step |
|---|---:|---:|---:|
| Verum 0.1.0, stage 71 | 429.35 | 23.65 | 207.53 |
| Python 3.12.8 | 15.13 | 14.04 | 81.96 |
| Node 24.13.0 | 27.59 | 26.57 | 5.43 |
| Bun 1.4.4 | 10.38 | 9.83 | 6.60 |
