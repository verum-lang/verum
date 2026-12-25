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
