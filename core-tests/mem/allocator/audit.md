# Tests for `core.mem.allocator`

The unit and property suites cover alignment arithmetic, `Layout`, the size-class table and allocation error values. The integration suite exercises publicly constructed `Heap` and `Shared` values.

| Fixture | Observable behavior |
|---|---|
| `fresh_storage_test.vr` | Two direct CBGR allocations have distinct generations and writable storage. A zeroed allocation reads as zero at both ends. |
| `concrete_allocator_test.vr` | `SimpleAllocator` counts its live blocks. `MemStackAllocator` honors its capacity, records its peak and reuses space after a reset. |
| `context_allocator_test.vr` | A nested `AllocationContext` selects a bounded stack provider, preserves a byte across growth and restores the outer global provider. |
| `slab_owner_test.vr` | A small allocation respects its requested alignment. The owning heap reuses a remotely returned slot from an older page and releases empty mappings while preserving a live page. A direct large mapping preserves its first and last bytes. |
| `page_metadata_test.vr` | The slot metadata accessors borrow bytes stored after the physical page header. |
| `vcs/specs/core/mem/allocator_test.vr` | The public API type-checks in an external module. Header layout assertions address the mapped C-layout fields at their defined byte offsets. |
| `vcs/specs/core/mem/allocator_context_required.vr` | An external caller must provide or declare the allocation context. |

The slab fixture uses two explicit heaps on one thread to exercise publication and collection of remote returns. A simultaneous multi-thread run and execution on each native target are separate coverage requirements.

## Session 2026-07-05 — wrapper-method surface closed; 63/63 GREEN

The 2 residual failures closed in `799cff9b2` (HEAP-INTORAW-1 /
SHARED-STRONGCOUNT-1): the Tier-0 runtime representations of the
allocating wrappers (`Heap<T>` = CBGR data pointer; `Shared<T>` =
`[ObjectHeader][refcount][value]`) do not match the source-level
records in `core/base/memory.vr`, so the COMPILED
`into_raw`/`from_raw`/`strong_count` bodies misread memory
(`self.ptr` on a Heap surfaced the stored payload as a bogus
type_id).  Shape-guarded Rust intercepts now cover BOTH dispatch
paths (`wrapper_runtime.rs` for statically-resolved `Call`,
`method_dispatch.rs` arms for `CallM`): `into_raw`/`from_raw` are
identity on the CBGR data pointer (forget-semantics), `strong_count`
/`weak_count`/`is_unique` read the refcount slot, `clone` bumps it on
all three clone dispatch arms, binding-drop (`DropRef`) decrements
it, and `*shared` derefs to the inner value.  §4 round-trip and §5
clone-count tests both green; suite **63/63** (was 61/2).
