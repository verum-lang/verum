# `core.sys.darwin.io` — implementation audit

## Status

The Darwin readiness driver registers descriptors and timers with kqueue. The
ordinary CLI regression `scripts/e2e/kqueue_readiness.py` supplies a real pipe,
checks delivery of an opaque 64-bit token, checks both bounded and indefinite
waits and verifies that a failed registration preserves the remaining changes.
The generic completion interface also exposes operations that require actual
I/O on readiness. A readiness notification alone cannot complete those operations.

## Action items landed

1. `unit_test.vr` — 30 `@test`s: 2 constants; 9-variant DarwinIoOpKind
   construction; DarwinIoDriverError 9 unit + 3 payload variants;
   from_errno mapping over 4 representative codes (EAGAIN=35,
   EINTR=4, ECONNREFUSED=61, unknown=9999); is_retryable classifier
   over WouldBlock/Interrupted/4 non-retryable; DarwinIoToken
   newtype round-trip + DarwinIoOp + DarwinIoCqe record construction.
2. `property_test.vr` — 5 algebraic laws: 9-variant count exhaustive +
   dispatch-tag pairwise distinct; retryable partition over
   ({WouldBlock, Interrupted} ⊥ 8 non-retryable); Eq reflexive over
   10 unit-variant set; MAX_EVENTS power-of-two.
3. `regression_test.vr` — 4 `@test`s: from_errno EAGAIN-to-WouldBlock
   (defect class pin); EINTR-to-Interrupted; MAX_EVENTS matches the
   array literal in KqueueDriver layout; WouldBlock retryable.

## Deferred

| # | Defect / gap | Notes |
|---|---|---|
| 3 | Wake-event (EVFILT_USER with WAKE_IDENT=0x56524D57) round-trip | Needs cross-thread wake test. |
