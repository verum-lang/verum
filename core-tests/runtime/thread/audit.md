# `runtime/thread` audit

The public thread module provides native macOS spawn and join, current-thread
operations, and stack capture. The VBC tests cover explicit interpreter
refusals for foreign thread creation. The native test runs a worker on an OS
thread and observes the lifetime of its result.

## 1. Cross-stdlib usage

| consumer | how |
|---|---|
| `core.async.runtime.spawn` | wraps `Thread.spawn` for the async runtime; the executor uses native OS threads. |
| `core.runtime.pool.ThreadPool` | C-runtime worker threads OUTSIDE this surface (separate intrinsic backing). |
| `core.diagnostics.PanicReport` | captures a `StackTrace` via `StackTrace.capture()` at panic time. |
| `core.runtime.supervisor.Supervisor` | spawns supervised children via `Thread.spawn`. |

## 2. Crate-side hardcodes

| Site | What it pins | Risk |
|---|---|---|
| `crates/verum_codegen/src/llvm/thread.rs` (per-arch thread spawn lowering) | `clone(2)` flags on Linux; `pthread_create_minimal` shim on Darwin (libSystem.B.dylib); `CreateThread` on Windows | HOST gating instead of TARGET miscompiles cross builds. |
| `sched_yield` syscall numbers (`thread.vr:321-322`) | x86_64=24, aarch64=124 | Per-arch number table — drift silently calls the wrong syscall. |
| `PARK_FLAG` thread-local (`thread.vr:384`) | shared park/unpark cell | Park lifecycle hazard if PARK_FLAG isn't actually thread-local under interp. |
| `ThreadJoinHandle.id()` | The child publishes its OS identifier before invoking the callback. | A read before startup can still return zero. |

## 3. Language-implementation gaps

### §A — `ThreadId.current()` requires `sys.get_thread_id()` binding

The user-side `ThreadId.current()` calls `sys.get_thread_id()`.  If
that intrinsic isn't bound under --interp, the call panics or returns
a constant.  Not tested live in this folder.

### Public thread creation

`ThreadBuilder.spawn` returns a startup error to its caller. `Thread.spawn`
panics if startup fails. On native macOS, joining transfers the worker's
result to the caller. Dropping the handle detaches the worker and relinquishes
the result. The two entry points accept synchronous, environment-free
callbacks whose result satisfies `Send`.

### §C — `Thread.park` / `Thread.unpark` use a process-global PARK_FLAG

The `PARK_FLAG` static at `thread.vr:384` is `@thread_local` — each
thread sees its own.  Pinned for soundness.  HOWEVER the `unpark`
flow on Linux calls `futex_wake(&PARK_FLAG, 1)` against the unparker's
view of the flag, not the parked thread's.  This is broken — a
proper park/unpark needs to address the TARGET thread's PARK_FLAG.
Audit recommendation: refactor `Thread.unpark(thread_id)` to address
the target's TLS slot, not the caller's.  Live test gated on §A.

### §D — `Thread.yield_now` uses raw `@syscall` for x86_64+aarch64 only

The intrinsic dispatch at `thread.vr:316-323` is gated on
`target_os = "linux"` and only emits for x86_64 / aarch64.  ARM 32-bit /
PowerPC / RISC-V Linux targets fall through with no yield.  Same
applies to other syscalls in this file.  Audit recommendation:
fall back to `sched_yield@plt` (via libSystem on Darwin equivalent)
when the arch-specific number isn't known.

### Capturing an active stack

`StackTrace.capture()` records up to 64 active frames, innermost first. VBC
frames carry function names and available source locations. The native macOS
implementation obtains return addresses through the system backtrace ABI.
`test_stack_trace_records_active_calls` reads the first frame of a capture
taken three calls deep.

## Action items landed in this branch

* `core-tests/runtime/thread/unit_test.vr` — tests covering
  ThreadId / ThreadError / ThreadStackFrame / StackTrace / ThreadBuilder.
* `core-tests/runtime/thread/property_test.vr` — 6 law tests, **all GREEN
  2026-06-01**: ThreadId Eq reflexive/symmetric/distinguishing + Copy-value
  semantics; ThreadError 4-variant exhaustiveness; ThreadError Debug strings
  (Debug dispatches fine for nullary variants — unlike the §H Display gap).
* `core-tests/runtime/thread/audit.md` — this file.

## Action items deferred

| Item | Scope | Estimated effort |
|---|---|---|
| §C Refactor `Thread.unpark` to target the correct TLS slot | `core/runtime/thread.vr` | 1 day |
| §D Fall back to libc-style `sched_yield` on unsupported arches | `core/runtime/thread.vr` + sys/ | 1 day (multi-arch) |
| Display/Debug rendering tests for ThreadError | this folder | gated on Display protocol surface stability |

## Execution coverage

The interpreter refuses foreign `pthread_create`, `pthread_join` and
`pthread_detach` explicitly. It validates a captured callback and an invalid
stack size before requesting a native thread. The VM suite exercises both
source-compiled and serialized, validated images.

On native macOS the same public fixture calls `Thread.spawn` and
`Thread.builder().spawn`. It checks an actual join result, child identity,
a thrown value, OS rejection of a stack size, and single disposal of an
owned result after join or detach. It also checks cleanup after a real,
failed join on a worker that already detached itself.

* `crates/verum_vbc/tests/darwin_pthread.rs`
* `crates/verum_codegen/tests/darwin_pthread.rs`
* `crates/verum_vbc/tests/fixtures/runtime_thread.vr`
