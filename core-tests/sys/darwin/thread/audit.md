# `core.sys.darwin.thread` — implementation audit

## Status — partial

* The module tests cover construction and equality of representative thread errors.
* ONCE_INIT / ONCE_RUNNING / ONCE_COMPLETE lifecycle constants pinned.
* On macOS, a named worker receives an opaque argument, reads its own kernel thread
  ID from TLS and returns the argument through `pthread_join`. A second join
  reports `AlreadyJoined`. A captured callback reports `CapturedCallback` before
  creation. [Native pthread tests](../../../../crates/verum_codegen/tests/darwin_pthread.rs)
* The source and restored VBC exercise separate mutexes, a condition timeout and once
  initialization after an unwind. They also check that the interpreter reports its
  isolated-thread boundary for an eligible worker. [Interpreter tests](../../../../crates/verum_vbc/tests/darwin_pthread.rs)

## Action items landed

1. `unit_test.vr` — 14 `@test`s: ONCE_INIT/RUNNING/COMPLETE values +
   pairwise distinctness; DarwinThreadError variant construction over
   5 payload + 3 unit variants; Eq reflexivity / payload sensitivity /
   variant disjointness.
2. `property_test.vr` — 5 laws: ONCE_* form partition of {0,1,2};
   ONCE_* pairwise distinct; Eq reflexive over unit + payload variants;
   payload-code sensitivity sweep; variant-disjoint Eq with symmetry pin.
3. `regression_test.vr` — 3 `@test`s: ONCE_INIT=0 zero-fill contract;
   monotone-increasing lifecycle; Eq payload-sensitive defect-class pin.

## Deferred

| # | Defect / gap | Notes |
|---|---|---|
| 1 | Concurrent lock and condition wakeup | Needs two native threads that contend on the same live object. |
| 2 | DarwinSpinLock contention | Needs a native concurrent caller. |
| 3 | __ulock_wait / __ulock_wake (Darwin futex equivalent) | Requires controlled wakeup test harness. |
