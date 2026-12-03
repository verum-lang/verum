# `core.sys.darwin.tls` — implementation audit

## Status — partial

* This module ships the macOS TLS bootstrap + V-LLSI context system
  implementation, including the per-thread TCB allocator.
* Conformance suite covers: the four TLS constants, the native guard-page size and the eight
  variants of SysTlsError. A program calling guard_page_size() on arm64
  macOS returned the page size reported by libSystem.
* On macOS, `create_thread_tls` publishes the calling pthread's mapping. The
  source and restored VBC and the native executable check its address, the cached
  kernel thread ID, duplicate initialization, and two successive cleanups.
  [Interpreter test](../../../../crates/verum_vbc/tests/darwin_tls_id.rs) and
  [native test](../../../../crates/verum_codegen/tests/darwin_tls_id.rs).

## Action items landed

1. `unit_test.vr` — 17 `@test`s: 4 constant pins and the native page size (including the exact
   TCB_MAGIC ASCII pattern); 8 SysTlsError variant constructions (3
   unit + 5 payload); Eq reflexivity + payload sensitivity + variant
   disjointness; is_retryable always-false over the 6 representative
   error samples.
2. `property_test.vr` — 7 algebraic laws: MAX_CONTEXT_SLOTS +
   CONTEXT_STACK_DEPTH and guard_page_size() are powers of two;
   DEFAULT_STACK_SIZE page-aligned + ≥ 64 KiB; Eq reflexive over unit
   + payload variants; Eq payload-sensitive; cross-variant disjointness
   even with identical payload codes.
3. `regression_test.vr` — 4 `@test`s: TCB_MAGIC exact value (defect-
   class pin); MAX_CONTEXT_SLOTS cross-platform consistency;
   CONTEXT_STACK_DEPTH matches the array-literal layout in
   DarwinContextEntry; TLS errors never retryable.

## Deferred

| # | Defect / gap | Notes |
|---|---|---|
| 1 | Runtime startup through `init_main_thread_tls` | Exercise creation and cleanup through the runtime bootstrap entry. |
| 2 | `ctx_push` / `ctx_pop` stack overflow + underflow | Needs controlled context-stack fixture. |
| 3 | Automatic pthread exit cleanup | Exercise a pthread exiting with a live TCB after registering the Verum destructor. |
| 4 | TCB invariant scanning | Needs initialized thread + corruption injection. |
