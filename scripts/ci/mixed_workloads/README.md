# Mixed interpreter workloads

Use the same versioned inputs and an independent result check on each host.
The runner emits JSON Lines and returns a failure if a result is wrong, a
route is unexpected, or an invocation times out. Run from the Verum checkout
with a release executable and Python 3.11 or later. Pass direct executable
paths for the other runtimes. Choose a scratch directory on the same volume
for all six runs.

```sh
work="$(mktemp -d)"
revision="$(git rev-parse HEAD)"
python3 -B scripts/ci/mixed_workloads/prepare.py --repo . --rev "$revision" --output "$work/inputs"
python3 -B scripts/ci/mixed_workloads/check.py --output "$work/inputs"
python3 -B scripts/ci/compare_mixed_hosts.py --inputs "$work/inputs" --work-dir "$work" \
  --verum "$(command -v verum)" --python "$(command -v python3)" \
  --node "$(command -v node)" --deno "$(command -v deno)" --bun "$(command -v bun)" \
  --repeats 5 > "$work/observations.jsonl"
python3 -B scripts/ci/tests/test_compare_mixed_hosts.py
```

## What each scenario counts

| Case | Work and oracle |
| --- | --- |
| hello | A single line of output to measure process and script startup. |
| oscillator | 100,000 ordered binary64 Euler–Cromer steps. Check the accumulated squared displacement against the rounded recurrence and cross-check that reference with the closed form. |
| divisors | Sum 50,000 greatest common divisors with nested Euclidean remainder loops. Check the sum with Python's library GCD. |
| calibration | A generated 96-module project with 16,384 samples, 96 channels and 24 piecewise transformations per channel. A separate array evaluation supplies the checksum. |
| routes-small, routes-large | Read, split and classify paths from the selected Git tree. Group in order of first occurrence. The smaller input takes every 64th path. The oracle uses regular expressions. |
| outline-small, outline-large | Read the examples or all tracked Markdown under docs. Extract level 1–3 ATX headings outside simple backtick and tilde fences. Compare all document markers, line numbers and titles. This intentionally covers a subset of Markdown. |

The two file tasks include input and output. Their fixtures are derived from a
real checkout, while the utilities are benchmark programs. Versions, source
hashes, input hashes and expected output hashes accompany the observations.
Keep the prepared manifest and the Git revisions of the runner and corpus.
Run only trusted source and trusted tools. Regenerate the fixtures from Git to
validate provenance when receiving results from another machine.

## Reading the results

Each case starts with an isolated empty application home per engine. Subsequent
processes reuse that home. The operating system's page cache is left alone.
Verum must report the expected interpreter route on first execution and a VBC
cache hit on each repeat. Node also runs separately with `--jitless`. Node,
Deno and Bun otherwise keep their default execution strategies. The order
rotates across repetitions. Script and module preparation and JIT work within
a process count towards elapsed time.

Report the first process separately and retain each repeat. Use the median
of successful repeats per case only after validating the complete set. A
missing or failed measurement has no duration. A timeout also suppresses later
measurements that would reuse an uncertain cache. On systems with wait4,
`cpu_ms` is user plus system time and `peak_rss_bytes` is peak resident memory
for that process. CPU can exceed elapsed time on a multithreaded runtime.
Peak RSS includes the host and mapped files. Measuring retained VM objects
requires multiple invocations within one interpreter.

Keep projects and synthetic controls separate. A broad ranking would depend
on a chosen mix of applications. For a real project, use
`scripts/ci/measure_interpreter_workloads.py` with that project's source and
expected output, and validate any equivalent implementation independently.

## Compare load phases on one pinned image

Use two trusted release builds of [measure_project_image](../../../crates/verum_vbc/examples/measure_project_image.rs).
Record their toolchain, target, features, build profile and SHA-256 digests.
Keep the probe source, build settings and application inputs identical.
Use an independently trusted JSON manifest for one compressed cache image.
It contains `payload_blake3`, `vbc_len`, `decoded_len` and `entry` from the
cache metadata, `image_sha256` for the stored bytes, `result` for the
SHA-256 of the reference stdout and `inputs` mapping relative input paths
to SHA-256 digests. Use lowercase hex and `@script` or the qualified main
name. Pin the manifest SHA-256 independently of the artifacts under test.

```sh
python3 -B scripts/ci/compare_vm_load.py \
  --base "$base" "$base_sha256" --candidate "$candidate" "$candidate_sha256" \
  --manifest "$manifest" "$manifest_sha256" --app "$app" \
  --image "$image" --expected "$expected" --rounds 4 > load.json
```

Each pair runs one entry per build in alternating order. Each process gets
a fresh home and a copy of only the listed inputs. The OS page cache stays
intact. Only run trusted fixtures. Each run checks exact stdout, step counts,
heap consistency and phase totals. JSON includes the raw pairs and medians.
`delta` is the median candidate minus baseline difference per pair. `ratio`
is the median paired candidate/baseline ratio and is null for any zero
denominator. A missing clock leaves its comparison null. `decompress_cpu_ns`
covers bounded LZ4 expansion including output allocation. CPU and elapsed
nanoseconds are separate for each phase. Process times are milliseconds.
Where wait4 is available, RSS and fault counts cover the whole process.
Exit 0 means comparable runs, including slowdowns. Invalid evidence exits 2.
Measure the packaged CLI and short scripts separately.

Run `python3 -B scripts/ci/tests/test_compare_vm_load.py` without a Rust build.

## Retained memory across invocations in one VM

Use a deterministic entry and a trusted byte-for-byte reference for **one**
invocation. Take the compressed payload BLAKE3, both lengths and entry from the
trusted image manifest. Keep the exit status of the measuring process and both
streams from that same run. Capture and validate the measurement with an
existing `measure_project_image` executable.

```sh
"$measure" --entries 12 "$image" "$payload_blake3" "$vbc_len" "$decoded_len" "$entry" \
  >run.stdout 2>run.stderr &&
python3 -B scripts/ci/check_vm_retention.py \
  --stderr run.stderr --stdout run.stdout --expected one.stdout \
  --payload-blake3 "$payload_blake3" --entry "$entry" --entries 12
```

The checker runs offline. It requires 2–256 ordered JSON lines on stderr
(default 12), with the same image, constructor snapshots, load metadata and
entry instruction count. Use the standard build without `heap_census` or site
profiling. The checker validates each cumulative instruction limit, logical
and published allocation balances, CBGR error counters and thread table
capacities. Stdout must equal the concatenated reference bytes exactly.
The files alone cannot establish process identity or a successful process exit.

JSON `samples` report live VM heap bytes and object counts at each return.
The first delta starts at the end of the constructors. Subsequent deltas start
at the preceding return. `growth` compares the last return with the first.
`max_growth` takes the largest increase from that same baseline at any return.
Use `--max-growth-bytes N` and/or `--max-growth-objects N` for inclusive limits
on `max_growth`. Both are optional. Zero enforces no increase at any return.
Exit 0 indicates valid data within the supplied limits. Exit 1 includes the
report with exceeded limits. Exit 2 indicates invalid input and emits no report.

The heap peak includes temporary charges during execution. Thread-local value
tables have separate counts and capacity bytes. Neither enters the retained
heap budgets. Use `--max-growth-table-entries` and
`--max-growth-table-capacity-bytes` to limit their aggregate growth relative
to the first return. A zero limit on both catches retained handles and
capacity increases even when the VM object count stays flat.
Heap growth alone cannot identify an owner or prove a leak.
Keep the capture and the workload inputs for follow-up analysis.

### Check text search and nested range iteration

Use a release CLI and a `measure_project_image` build from the same
revision, with heap census disabled. Pass a new directory for the cache
and evidence. The directory's parent must already exist.

```sh
python3 -B scripts/ci/check_byte_ranges.py "$verum" "$measure" "$work/ranges"
python3 -B scripts/ci/check_byte_ranges.py "$verum" "$measure" "$work/kmp" --case kmp
```

The [fixture](ranges.vr) visits every half-open slice of a 20-byte text
containing embedded NULs. An independent byte oracle checks prefix, suffix,
first match and last match for all 231 slices. The driver checks output once
through the interpreter CLI and then over eight entries in a single VM using
the image from that invocation. Use `--entries N` for 2 to 256 entries.

The [periodic search fixture](kmp.vr) checks `find`, `rfind` and the sign
of `cmp` on ten pairs. It exercises a match after seven false anchors, the
transition to KMP after eight, a miss, overlapping matches, embedded NULs
and UTF-8 byte offsets. Both workloads use the same retention budgets.

Exit 0 means that live heap bytes, object count, thread table entries and
table capacity stayed at or below their first return values. Exit 1 means
correct output with at least one exceeded budget. Both write `report.json`
with per-entry counts and SHA-256 identities. Exit 2 indicates invalid input,
execution failure, incorrect output or inconsistent evidence. This standalone
diagnostic exposes the remaining growth tracked in T6761.

### Vary the input without replacing the VM

For a synchronous entry that reads relative paths, place each fixture in a
separate absolute directory. Start in the directory intended for constructors.
The probe changes the process working directory before each entry, outside
the execution timer. This mode requires exclusive use of the process working
directory. Avoid it for workloads with background I/O. Check the input file
digests before and after the run.

Collect trusted stdout and exact entry instruction counts independently on
the same image with one fresh process per fixture. Pass one reference for
each scheduled entry. The slot is the zero-based index of the first use of
that directory argument. In this example A and B are absolute paths to
different fixtures and the third invocation repeats A.

```sh
"$measure" --entry-dirs "$A" "$B" "$A" \
  "$image" "$payload_blake3" "$vbc_len" "$decoded_len" "$entry" \
  >vary.stdout 2>vary.stderr &&
python3 -B scripts/ci/check_vm_retention.py \
  --stderr vary.stderr --stdout vary.stdout --entries 3 \
  --payload-blake3 "$payload_blake3" --entry "$entry" \
  --fixture 0 "$steps_a" a.stdout --fixture 1 "$steps_b" b.stdout \
  --fixture 0 "$steps_a" a.stdout \
  --max-growth-bytes 0 --max-growth-objects 0 \
  --max-growth-table-entries 0 --max-growth-table-capacity-bytes 0
```

Use a single expected output for fixed-input runs and a schedule for changing
inputs. A schedule binds exact output boundaries and instruction counts.
Its slots identify repeated arguments, so matching slots alone cannot
establish file identity. The first input sets the baseline for all budgets.
Choose the largest workload first to test whether repeated changes retain
extra storage once that workload has run.

For a separate diagnostic run, enable the `heap_census` Cargo feature and add
`--graph-census` to the same checker command. Record one JSON object per entry
without dispatch sampling or extra stderr output. The diagnostic mode permits
up to 16 MiB per entry. It checks allocation shapes, bridge accounting, batch
and frame totals, early exits and cumulative counters before reporting the
changes since the previous return. The first interval excludes constructors.
See [graph events](../../../docs/architecture/vbc-execution-costs.md#reading-indexed-graph-events)
for the units of each counter. Validate any required coverage against known
workload counts separately. Timing runs retain the 64 KiB line limit and reject
diagnostic fields.

Read `samples[i].producers` for allocation traffic per entry. The checker
matches the complete live distribution by current type and payload size to
`registered_shapes`. It also checks publication and retirement counts and
bytes at each original allocation site. A private list transfer can reissue
the descriptor and backing with fresh generations and change the backing
from UNIT to LIST. The original producer keeps the retirement charge.

* `top_published` ranks gross bytes published to the VM object heap.
  This includes short-lived storage and excludes elided operations.
* `top_growth` and `top_release` rank positive and negative net changes
  separately. `growth_bytes - release_bytes` equals the sample's
  `delta_bytes`. Equal growth and release at different sites can hide
  a change in the outstanding ownership obligations.
* Each ranking contains at most five sites. The totals cover every site.
  Identify a site within its image by file, line, dispatch origin and
  publication type. The origin includes the enclosing function and return
  PC when available. Host paths can share a basename and are grouped by
  their visible identity. The counters cannot establish alias freedom,
  residence in physical memory or time spent at a site.

Run `python3 -B scripts/ci/tests/test_check_vm_retention.py` to exercise the
checker without running the VM.
