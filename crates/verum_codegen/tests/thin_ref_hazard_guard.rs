//! Checked ThinRef access retains its hazard publication across all reads and
//! coordinates with Heap<T>.drop and cbgr_dealloc in both Tier 0 and Tier 1 (T4534).
#![cfg(target_os = "macos")]

#[allow(dead_code)]
#[path = "../../verum_vbc/tests/fixtures/joined_task.rs"]
mod joined_task;
#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

const HAZARD_THIN_REF_MANIFEST: &str = concat!(
    "base/protocols.vr Drop Deref DerefMut Copy Clone Send Sync PartialEq Eq\n",
    "base/iterator.vr range Range Iterator Iterator#next IntoIterator IntoIterator#into_iter Iterator@Range<Int>.next IntoIterator@Range<Int>.into_iter\n",
    "base/result.vr Result Result<T,E>.is_ok Result<T,E>.is_err Result<T,E>.unwrap Result<T,E>.unwrap_err\n",
    "base/maybe.vr Maybe Maybe<T>.is_some Maybe<T>.is_none Maybe<T>.unwrap\n",
    "base/mod.vr Maybe Result\n",
    "base/memory.vr Heap Heap<T>.new Heap<T>.try_new Heap<T>.as_ref Heap<T>.as_mut Heap<T>.into_raw Heap<T>.from_raw Heap<T>.into_inner Heap<T>.generation Heap<T>.epoch Heap<T>.capabilities Heap<T>.allocation_address Heap<T>.validate_cbgr Drop@Heap<T>.drop Deref@Heap<T>.deref DerefMut@Heap<T>.deref_mut ALLOC_HEADER_SIZE GEN_OFFSET EPOCH_CAPS_OFFSET alloc is_null null_ptr null_ptr_mut replace drop\n",
    "base/primitives.vr Int.checked_mul PartialEq@Int.eq\n",
    "collections/list.vr List List<T>.new List<T>.push List<T>.len List<T>.contains List<T>.clear List<T>.truncate List<T>.free_buffer List<T>.next_cap List<T>.grow List<T>.resize_buffer List<T>.append_within_capacity list_max_len Drop@List<T>.drop\n",
    "collections/mod.vr List mount:List\n",
    "intrinsics/arithmetic.vr checked_mul\n",
    "intrinsics/atomic.vr ORDERING_RELAXED ORDERING_ACQUIRE ORDERING_RELEASE ORDERING_ACQ_REL ORDERING_SEQ_CST atomic_load_u64 atomic_store_u64 atomic_cas_u64 atomic_exchange_u64 atomic_fetch_add_u64 atomic_fetch_sub_u64 atomic_fetch_and_u64 atomic_fetch_or_u64 atomic_load_u32 atomic_store_u32 atomic_cas_u32 atomic_fetch_add_u32 atomic_fetch_sub_u32 atomic_load_i32 atomic_exchange_i32 atomic_compare_exchange_i32\n",
    "intrinsics/memory.vr ptr_read ptr_write ptr_offset ptr_offset_mut drop_in_place forget null_ptr null_ptr_mut ptr_is_null size_of slice_from_raw_parts slice_from_raw_parts_mut replace uninit list_storage_read list_storage_write list_storage_move list_storage_resize list_storage_stride\n",
    "intrinsics/runtime/cbgr.vr cbgr_allocate cbgr_deallocate cbgr_invalidate cbgr_validate_ref cbgr_new_generation cbgr_get_generation\n",
    "intrinsics/runtime/os.vr __alloc_zeroed_raw __dealloc_raw\n",
    "intrinsics/runtime/mem_raw.vr memzero memcpy_addr memset_addr load_byte store_byte __load_byte __store_byte\n",
    "intrinsics/runtime/tier.vr get_tier is_interpreted\n",
    "sys/darwin/libsystem.vr PthreadAttr PthreadT pthread_create pthread_join sched_yield\n",
    "sys/darwin/thread.vr yield_now\n",
    "sync/atomic.vr AtomicU64 AtomicU64.new AtomicU64.load AtomicU64.store AtomicU64.fetch_add MemoryOrdering ordering_to_u8\n",
    "mem/header.vr AllocationHeader HEADER_SIZE GEN_INITIAL GEN_UNALLOCATED GEN_OFFSET EPOCH_CAPS_OFFSET\n",
    "mem/capability.vr CAP_READ CAP_WRITE CAP_EXECUTE CAP_DELEGATE CAP_REVOKE CAP_BORROWED CAP_MUTABLE CAP_NO_ESCAPE CAP_ALL CAP_READ_ONLY CAP_READ_WRITE CAP_OWNED has_capability validate_read validate_write pack_epoch_caps unpack_epoch unpack_caps\n",
    "mem/epoch.vr EpochCallback RevocationCallback CallbackEntry RevocationCallbackEntry EpochManager EpochManager.current_epoch GLOBAL_EPOCH\n",
    "mem/hazard.vr HAZARD_POINTERS_PER_THREAD RETIRED_THRESHOLD MAX_THREADS WORD_BYTES ROW_BYTES TABLE_BYTES REGISTERED TABLE RETIRED_HEAD RETIRED_COUNT DOMAIN_EPOCH THREAD_ROW current_table hazard_domain_active ensure_table register_thread slot_address is_hazard_protected HazardGuard HazardGuard.ptr HazardGuard.is_protecting HazardGuard.release HazardGuard.release_in_place Drop@HazardGuard.drop acquire_hazard scan_hazards noop_retired_drop RetiredNode enqueue retire_hazard retire_cbgr_raw retire_cbgr_with_drop force_reclaim_all HazardStats hazard_stats cleanup_thread_hazards\n",
    "mem/allocator.vr AllocError AllocError.message cbgr_alloc cbgr_alloc_zeroed cbgr_dealloc\n",
    "mem/mod.vr CbgrTier CURRENT_TIER UseAfterFreeError UseAfterFreeError.null_pointer UseAfterFreeError.invalid_snapshot UseAfterFreeError.capability_violation UseAfterFreeError.missing_capability RevocationError get_execution_tier\n",
    "mem/thin_ref.vr ThinRef ThinRef<T>.new ThinRef<T>.is_null ThinRef<T>.as_ptr ThinRef<T>.generation ThinRef<T>.epoch ThinRef<T>.capabilities ThinRef<T>.has_capability ThinRef<T>.can_read ThinRef<T>.validate ThinRef<T>.validate_fast ThinRef<T>.is_valid ThinRef<T>.validate_for_tier ThinRef<T>.validate_tier0 ThinRef<T>.validate_tier1 ThinRef<T>.validate_tier2 ThinRef<T>.validate_tier3 ThinRef<T>.try_deref ThinRefGuard ThinRefGuard<T>.as_ref ThinRefGuard<T>.as_ptr ThinRefGuard<T>.release Deref@ThinRefGuard<T>.deref Drop@ThinRefGuard<T>.drop Copy@ThinRef<T> Clone@ThinRef<T>.clone thin_ref_from_heap deref_thin\n",
    "mod.vr\n"
);

#[test]
fn thin_ref_guard_pins_heap_payload_and_prevents_reuse_in_both_tiers() {
    let client = r#"
        module t4534_guard_lifecycle;
        mount core.base.memory.Heap;
        mount core.base.protocols.Drop;
        mount core.intrinsics.memory.{ptr_read, ptr_write};
        mount core.mem.allocator.{cbgr_alloc, cbgr_dealloc};
        mount core.mem.capability.CAP_READ;
        mount core.mem.hazard.{cleanup_thread_hazards, hazard_stats};
        mount core.mem.thin_ref.{ThinRef, ThinRefGuard, deref_thin, thin_ref_from_heap};
        mount core.sync.atomic.{AtomicU64, MemoryOrdering};

        static PAYLOAD_DROPS: AtomicU64 = AtomicU64.new(0);

        type affine TrackedPayload is { value: Int };

        implement Drop for TrackedPayload {
            fn drop(&mut self) {
                let _ = PAYLOAD_DROPS.fetch_add(1, MemoryOrdering.AcqRel);
            }
        }

        fn main() -> Int {
            // 1. Heap<TrackedPayload> drop is deferred while ThinRefGuard is live.
            let (owner, thin) = unsafe {
                thin_ref_from_heap(Heap.new(TrackedPayload { value: 73 }), CAP_READ)
            };
            let target_addr = thin.as_ptr() as Int;
            let guard = match thin.try_deref() {
                Result.Ok(g) => g,
                Result.Err(_) => return 1,
            };
            if hazard_stats().protected_count != 1 { return 2; }
            if (*guard).value != 73 || guard.as_ref().value != 73 { return 3; }

            // Drop the Heap owner while the guard is still live!
            drop(owner);
            // Payload destructor MUST NOT run yet; generation MUST be revoked immediately.
            if PAYLOAD_DROPS.load(MemoryOrdering.Acquire) != 0 { return 4; }
            if thin.is_valid() { return 5; }
            if !thin.try_deref().is_err() { return 6; }
            if hazard_stats().retired_count != 1 { return 7; }

            // Same-size Heap allocations MUST NOT reuse the hazard-pinned address.
            let mut others: List<Heap<TrackedPayload>> = List.new();
            let mut k = 0;
            while k < 8 {
                let fresh = Heap.new(TrackedPayload { value: 99 + k });
                if fresh.allocation_address() == target_addr { return 8; }
                others.push(fresh);
                k += 1;
            }
            // Guarded payload MUST still read intact value.
            if (*guard).value != 73 || guard.as_ref().value != 73 { return 9; }

            // Dropping the last guard triggers deterministic payload destruction + reclamation.
            guard.release();
            if PAYLOAD_DROPS.load(MemoryOrdering.Acquire) != 1 { return 10; }
            if hazard_stats().protected_count != 0 || hazard_stats().retired_count != 0 { return 11; }
            drop(others);
            if PAYLOAD_DROPS.load(MemoryOrdering.Acquire) != 9 { return 12; }

            // 2. Direct cbgr_alloc / cbgr_dealloc reuse prevention + large-page (>4096B) refusal.
            let (raw, gen, epoch) = match cbgr_alloc(64, 8) {
                Result.Ok(triple) => triple,
                Result.Err(_) => return 20,
            };
            unsafe { ptr_write(raw as &unsafe mut Int, 55); }
            let raw_thin = unsafe { ThinRef.new(raw as &unsafe Int, gen, epoch, CAP_READ) };
            let raw_guard = match deref_thin(&raw_thin) {
                Result.Ok(g) => g,
                Result.Err(_) => return 21,
            };
            if unsafe { ptr_read(raw_guard.as_ptr()) } != 55 { return 22; }
            unsafe { let _ = cbgr_dealloc(raw as &unsafe Byte); }
            // Revoked immediately; new try_deref fails while raw_guard keeps it pinned.
            if !raw_thin.try_deref().is_err() { return 23; }
            if hazard_stats().retired_count != 1 { return 24; }
            let mut i = 0;
            while i < 8 {
                let (other, _, _) = match cbgr_alloc(64, 8) {
                    Result.Ok(t) => t,
                    Result.Err(_) => return 25,
                };
                if other as Int == raw as Int { return 26; }
                unsafe { let _ = cbgr_dealloc(other as &unsafe Byte); }
                i += 1;
            }
            if unsafe { ptr_read(raw_guard.as_ptr()) } != 55 { return 27; }
            raw_guard.release();
            if hazard_stats().retired_count != 0 { return 28; }

            // 3. Large (>4096B) released allocation fails closed on both Tier 0 and Tier 1 AOT
            //    (proving validate_tier3 null-only bypass is removed and locked registry guards unmap).
            let (large, lgen, lepoch) = match cbgr_alloc(65536, 8) {
                Result.Ok(t) => t,
                Result.Err(_) => return 30,
            };
            let large_thin = unsafe { ThinRef.new(large as &unsafe Int, lgen, lepoch, CAP_READ) };
            unsafe { let _ = cbgr_dealloc(large as &unsafe Byte); }
            if !large_thin.try_deref().is_err() { return 31; }

            cleanup_thread_hazards();
            73
        }
    "#;
    let module = joined_task::module_with_source_clients(
        HAZARD_THIN_REF_MANIFEST,
        &[],
        &[],
        &[client],
    );
    // Tier 0: source & wire VBC execution.
    joined_task::check_both_images(module.clone(), "t4534_guard_lifecycle.main", 73);
    // Tier 1: native Darwin ARM64 AOT execution.
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    source_image::run_module(wire, |_| {});
}

#[test]
fn cross_thread_heap_drop_defers_destruction_until_remote_thin_ref_guard_drops() {
    let client = r#"
        module t4534_cross_thread;
        mount core.base.memory.Heap;
        mount core.base.protocols.Drop;
        mount core.mem.capability.CAP_READ;
        mount core.mem.hazard.{cleanup_thread_hazards, hazard_stats};
        mount core.mem.thin_ref.{ThinRef, thin_ref_from_heap};
        mount core.sync.atomic.{AtomicU64, MemoryOrdering};
        mount core.sys.darwin.libsystem.{PthreadT, PthreadAttr, pthread_create, pthread_join};

        static REMOTE_DROPS: AtomicU64 = AtomicU64.new(0);

        type affine CrossPayload is { value: Int };

        implement Drop for CrossPayload {
            fn drop(&mut self) {
                let _ = REMOTE_DROPS.fetch_add(1, MemoryOrdering.AcqRel);
            }
        }

        fn drop_owner_worker(arg: *mut Byte) -> *mut Byte {
            let owner = unsafe { Heap.from_raw(arg as &unsafe mut CrossPayload) };
            drop(owner);
            0 as *mut Byte
        }

        fn main() -> Int {
            let (owner, thin) = unsafe {
                thin_ref_from_heap(Heap.new(CrossPayload { value: 73 }), CAP_READ)
            };
            let guard = match thin.try_deref() {
                Result.Ok(g) => g,
                Result.Err(_) => return 1,
            };
            let raw_owner = owner.into_raw() as *mut Byte;
            let mut handle: PthreadT = 0 as *mut Byte;
            let rc = unsafe {
                pthread_create(
                    &mut handle as *mut PthreadT,
                    0 as *const PthreadAttr,
                    drop_owner_worker,
                    raw_owner,
                )
            };
            if rc != 0 { return 2; }
            let mut joined: *mut Byte = 0 as *mut Byte;
            if unsafe { pthread_join(handle, &mut joined as *mut *mut Byte) } != 0 { return 3; }

            // Worker thread dropped `owner`, but main thread's `guard` MUST still pin it!
            if REMOTE_DROPS.load(MemoryOrdering.Acquire) != 0 { return 4; }
            if thin.is_valid() { return 5; }
            if !thin.try_deref().is_err() { return 6; }
            if (*guard).value != 73 { return 7; }
            if hazard_stats().retired_count != 1 { return 8; }

            guard.release();
            if REMOTE_DROPS.load(MemoryOrdering.Acquire) != 1 { return 9; }
            if hazard_stats().retired_count != 0 { return 10; }
            cleanup_thread_hazards();
            73
        }
    "#;
    let module = joined_task::module_with_source_clients(
        HAZARD_THIN_REF_MANIFEST,
        &[],
        &[],
        &[client],
    );
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    source_image::run_module(wire, |_| {});
}
