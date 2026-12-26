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

Keep compilation failures separate from performance results. Preserve the
failing source identity, diagnostic codes and exit status. Use the same
inputs again once the underlying failure has a regression test.
