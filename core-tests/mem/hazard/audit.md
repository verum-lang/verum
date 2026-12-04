# Hazard pointer coverage

The process-wide domain publishes up to eight addresses per registered thread. Each affine guard owns a particular slot in stable mapped memory. Releasing any guard makes its slot available, including an older guard released before a newer one. A detached row stays available to scanners until its last guard drops.

The retirement queue owns blocks from the CBGR allocator. The owner removes the address from shared publication before retirement. The reader publishes its address, rechecks its source and keeps the guard live while accessing the block. Each scan detaches one queue batch, returns protected blocks to the queue and releases the others through the matching CBGR allocator.

## Executable cases

- `guard_lifetime_test.vr` checks eight occupied slots, out-of-order reuse, duplicate publications of one live address, explicit and automatic drop, thread cleanup, epoch updates and the final byte of a protected allocation.
- `vcs/specs/core/mem/hazard_remote_retirement.vr` retires the allocation on another OS thread. Both threads check their registrations, the final reader confirms the data remains intact, and the final scan drains the queue.
- `vcs/specs/core/mem/hazard_test.vr` type-checks external users of the public guard, statistics and domain.

## Integration boundary

`ThinRef.try_deref()` acquires a local guard for its validation. Its returned borrow can outlive that guard. Concurrent use requires separate ownership or a guard covering the access and a writer using the retirement protocol.

## Historical implementation investigations

## 6. Investigation 2026-05-23 — `__tls_init_*` path traced

Read `crates/verum_vbc/src/codegen/mod.rs:6395-6435` and
`interpreter/mod.rs:399-424`.  Findings:

1. **Static-mut record initializers ARE queued** — `is_thread_local
   || static_decl.is_mut` (line 6402-6403) routes EVERY `static mut`
   (including non-thread-local) through `pending_tls_inits`, which
   `compile_pending_tls_inits` (line 10941) lowers to a
   `__tls_init_<NAME>` synthetic function that compiles the init
   expression and `TlsSet`s the result.

2. **Interpreter runs them** — `run_global_ctors` (line 399)
   executes any ctor whose name starts with `__tls_init_*`, regardless
   of the underlying static being thread-local or process-wide.

3. **The bug must be downstream** — either:
   - (a) the init expression `HazardDomain { ... }` doesn't compile
     into a real record Value (some sub-expression like the
     `0 as &unsafe ThreadRecord` cast fails silently);
   - (b) `TlsGet` returns the record Value but the method-receiver
     materialisation produces a null `&self` because the Value is
     by-value and the codegen for `&self.field` (GetF) expects a
     stable memory address that an in-register Value doesn't have.

4. **Cell allocator is NOT in the path** — `static_mut_cell_addr`
   (state.rs:2864) is invoked only by `StaticMutAddr` (0x52), which is
   emitted only for `&IDENT as *T` casts (codegen
   `try_compile_static_mut_addr`).  Method calls on a static mut
   record go through `TlsGet` + method dispatch, not through the
   cell allocator.  So the cell allocator's 8-byte limit is NOT the
   bottleneck for `hazard_stats()` — the bottleneck is the
   `&self.field` lowering on a by-value record self-receiver.

**Proper fix candidates:**

- **Path 1 (interpreter-side):** when `TlsGet` returns a record Value
  for static mut, materialise the record into a process-lifetime
  heap-stable allocation (similar to the task #18 escape-cell
  pattern), and have method-receiver materialisation produce a real
  `ThinRef`/`FatRef` to that allocation.  `&self.field` then resolves
  to a real field address.
- **Path 2 (codegen-side):** when the method receiver is a static
  mut Path, lower the method call to (a) `StaticMutAddr` to get the
  cell base, (b) cast to `&RecordType`, (c) pass as `&self`.  This
  requires the cell allocator to size cells by record layout.

Path 1 is structurally simpler — it piggybacks on the existing
escape-cell infrastructure landed for task #18.  Path 2 is more
efficient but requires record-aware cell allocation.

Tracked as task #10/§3.3.  Investigation logged in
[[task_static_mut_record_typed_backing_2026-05-22]].

## 7. Investigation 2026-05-23 — minimal-repro analysis

Wrote a minimal repro (`/tmp/static_mut_hazard_shape.vr`) that
mirrors HazardDomain's exact shape (`head: &unsafe Marker, counter:
Int, epoch: Int` + `&self` method calling `atomic_load_int(&self.counter,
ORDERING_RELAXED)` + static-mut record initializer).  **Works
correctly under `verum run`** — prints `counter=0`.

Then ran `hazard_stats()` directly from user code
(`/tmp/test_hazard_stats_direct.vr`).  Got the canonical
`NullPointerAt op=opcode 0x62 site=core.mem.hazard.hazard_stats
pc=30`.  Tried `GLOBAL_HAZARD_DOMAIN.current_epoch()` — got
`Stack overflow depth 16384` (recursive dispatch).

**Findings:**

1. The defect is NOT in the static_mut backing mechanism itself —
   user-code static_mut records with the same shape work fine.

2. The defect IS in precompile-stdlib compilation specifically.
   `hazard.vr` was compiled at build time (Rust `cargo build`)
   through the stdlib precompile path, which has different
   function-resolution semantics than user-code compilation:
   - Method-name collisions resolve to wrong target
     (`current_epoch` resolves to the free function in
     `core.mem.epoch` instead of the `HazardDomain.current_epoch`
     method → infinite-recursion stack overflow).
   - Field access `&self.thread_count` materialises as null in
     some downstream lowering pass.

3. **Real root:** task #17/#39 mount-scope-aware `lookup_function`.
   The precompile-stdlib `lookup_function(name)` doesn't filter by
   mount scope, so cross-module name collisions resolve
   first-suffix-wins, often to wrong targets.

The `.aot-blockers.md` cascade (Class B — bare-name signature
collision) is the AOT-side manifestation of the same defect.
Closing #17/#39 simultaneously closes:
  * AOT cascade Class B (`cursor_new`, `translate`, …)
  * hazard_stats() null-deref + current_epoch() stack overflow
  * diagnostics' MemHeaderView.can_read 5-way collision
  * many other "X resolves to wrong sibling" defects across stdlib

Estimate: multi-day VBC codegen refactor (refactor every
`lookup_function` call site to honour mount scope).  Out of scope
for this session — pinned for future work.

## 8. Session 2026-07-05 — whole-module SIGSEGV closed; hazard 47/47 GREEN

The module had REGRESSED from 40/7 to a whole-module SIGSEGV that
killed every parallel `verum test --interp` invocation (the in-process
crash tears down the shared runner).  Root-caused to a THREE-layer
stack, all closed in commit `799cff9b2`:

1. **TYPE-NAME-INFERENCE-1** — inside `ThreadHazardRecord.reclaim`,
   `let protected = GLOBAL_HAZARD_DOMAIN.scan_hazards()` typed
   `protected` as literal `"GLOBAL_HAZARD_DOMAIN"` (SCREAMING_CASE
   receivers hit the is-uppercase TYPE-namespace heuristic whose
   miss-fallback returns the receiver name), and
   `self.retired.drain(0, …)` resolved NO type at all (instance-method
   return-type resolution only handled Path receivers).  The for-in
   over the `Drain<T>` result therefore lowered to native
   IterNew/IterNext.

2. **PROTOCOL-ITER-1** — native `IterNew` mapped every non-builtin
   `type_id` to ITER_TYPE_LIST and `IterNext` read the `Drain` record
   as a List header: value-dependent SIGSEGV (fault at `0 + 0x18`, the
   List LEN slot behind a NULL mis-read).  The interpreter now
   resolves `<Type>.next` for unknown records and iterates through the
   Iterator protocol (`call_function_sync` + Maybe unpack) — the
   native lowering and the protocol-loop lowering are now
   semantically identical.

3. **CALLSYNC-R0-CLOBBER-1** — the protocol dispatch surfaced a latent
   kernel bug: `call_function_sync` pushed frames with
   `return_reg=Reg(0)`, so `do_return` wrote the callee's result into
   the CALLER's r0 — `self` in any method frame.  `reclaim`'s `self`
   became the returned `Maybe` and `self.retired = still_retired`
   panicked "field write out of bounds … type='Maybe'".  Fixed by
   save/restore of caller r0 around the nested dispatch (fixes every
   `call_function_sync` consumer, not just iteration).

Also landed: the §3.3 record-static-mut surface now passes
(`hazard_stats` / `force_reclaim_all` / `cleanup_thread_hazards` all
green); `GLOBAL_HAZARD_DOMAIN.binary_search` mis-qualification is gone
(the emitted CallM now reads `List.binary_search`).

Suite: **47/47 GREEN under `--interp --test-threads 1` and inside the
858/858 parallel run.**  The parallel-runner crash (§ task #5) is
closed by the same fix.

## 9. Session 2026-07-06 — AOT 46/47 after SIGNATURE-PREPASS-1

The stage-1 method stubs now carry declared return types, so
`self.retired.drain(…)` classifies as a protocol iterator during the
stdlib precompile and `reclaim` compiles to the Iterator-protocol loop
(`CALL_M next` + `IS_VAR` + `GET_VDATA`) in the shared archive —
IDENTICAL lowering on both tiers (verified by `--emit-vbc` dump).
AOT went 44/3 → 46/1; the interp `ITER_TYPE_PROTOCOL` runtime path
remains as the safety net for future classification misses.
