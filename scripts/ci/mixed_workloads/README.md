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
