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
