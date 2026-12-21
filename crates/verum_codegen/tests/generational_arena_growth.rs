//! Chunked pinning verification for `core.mem.arena.GenerationalArena` and
//! `SpindleArena` decoded PostgreSQL rows across growth in Tier 0 (source + wire)
//! and Tier 1 (native AOT) (T3049).

#[allow(dead_code)]
#[path = "../../verum_vbc/tests/fixtures/joined_task.rs"]
mod joined_task;
#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

const MANIFEST: &str = concat!(
        "base/protocols.vr Drop Copy Clone PartialEq Eq Unpin From From@T.from\n",
        "base/ops.vr Try FromResidual ControlFlow Residual Never\n",
        "base/iterator.vr range Range Iterator Iterator#next IntoIterator IntoIterator#into_iter Iterator@Range<Int>.next IntoIterator@Range<Int>.into_iter FromIterator Extend\n",
        "base/maybe.vr Maybe Maybe<T>.is_none Maybe<T>.is_some Maybe<T>.unwrap Clone@Maybe<T>.clone PartialEq@Maybe<T>.eq Try@Maybe<T>.branch FromResidual@Maybe<T>.from_residual MaybeResidual\n",
        "base/result.vr Result Result<T,E>.is_ok Result<T,E>.is_err Try@Result<T,E>.branch FromResidual@Result<T,E>.from_residual ResultResidual\n",
        "base/primitives.vr Int.MAX Int.checked_add Int.checked_mul Int.max PartialEq@Int.eq PartialEq@Byte.eq\n",
        "base/memory.vr Shared SharedInner Shared<T>.new Shared<T>.clone Shared<T>.ptr_eq Clone@Shared<T>.clone Drop@Shared<T>.drop release_shared_allocation ALLOC_HEADER_SIZE alloc try_alloc try_realloc dealloc is_null null_ptr null_ptr_mut drop\n",
        "base/mod.vr Maybe Result Shared Text mount:Maybe mount:Result mount:Ok mount:Err mount:Some mount:None mount:Text mount:Shared\n",
        "text/text.vr Text Text.from Text.clone Text.to_text Clone@Text.clone\n",
        "intrinsics/runtime/text.vr text_copy utf8_decode_char text_parse_int int_to_text char_to_uppercase char_to_lowercase text_byte_len text_capacity text_as_bytes text_adopt_owned text_release_storage\n",
        "collections/list.vr List List<T>.new List<T>.with_capacity List<T>.push List<T>.pop List<T>.len List<T>.as_slice List<T>.clear List<T>.truncate List<T>.free_buffer List<T>.next_cap List<T>.grow List<T>.resize_buffer List<T>.append_within_capacity list_max_len Drop@List<T>.drop\n",
        "collections/mod.vr List mount:List\n",
        "intrinsics/arithmetic.vr checked_add checked_mul eq\n",
        "intrinsics/atomic.vr atomic_fetch_sub_u32 atomic_fence MemoryOrder fence_order ORDERING_RELAXED ORDERING_RELEASE ORDERING_ACQUIRE ORDERING_ACQ_REL ORDERING_SEQ_CST atomic_load_u32 atomic_fetch_add_u32 atomic_load_u64 atomic_store_u64 atomic_cas_u64 atomic_fetch_add_u64 atomic_fetch_sub_u64\n",
        "intrinsics/memory.vr ptr_read ptr_write ptr_offset ptr_offset_mut drop_in_place forget null_ptr null_ptr_mut ptr_is_null size_of memcpy memmove memset slice_from_raw_parts slice_from_raw_parts_mut list_storage_read list_storage_write list_storage_move list_storage_resize list_storage_stride\n",
        "intrinsics/runtime/cbgr.vr cbgr_deallocate cbgr_allocate cbgr_invalidate\n",
        "intrinsics/runtime/os.vr __alloc_raw __alloc_zeroed_raw __dealloc_raw\n",
        "intrinsics/runtime/mem_raw.vr memcpy_addr memset_addr memzero load_i64 store_i64 load_byte store_byte __load_byte __store_byte\n",
        "mem/header.vr AllocationHeader HEADER_SIZE GEN_INITIAL FLAG_ARENA\n",
        "mem/hazard.vr HAZARD_POINTERS_PER_THREAD MAX_THREADS WORD_BYTES ROW_BYTES TABLE RETIRED_HEAD RETIRED_COUNT current_table hazard_domain_active is_hazard_protected noop_retired_drop RetiredNode enqueue retire_cbgr_raw retire_cbgr_with_drop\n",
        "mem/allocator.vr cbgr_alloc cbgr_dealloc cbgr_realloc AllocError AllocError.message\n",
        "mem/arena.vr ARENA_ALIGNMENT ARENA_GEN_INITIAL ArenaConfig ArenaConfig.fixed ArenaConfig.custom ArenaCut ArenaChunk ArenaRegion Clone@ArenaRegion.clone ArenaRegion.same_allocation ArenaSnapshot GenerationalArena GenerationalArena.new GenerationalArena.with_config GenerationalArena.alloc GenerationalArena.allocate_region GenerationalArena.region_address GenerationalArena.cuts_through GenerationalArena.revision_at GenerationalArena.advance_generation GenerationalArena.generation GenerationalArena.used GenerationalArena.capacity GenerationalArena.alloc_count GenerationalArena.reset_count GenerationalArena.remaining GenerationalArena.is_destroyed GenerationalArena.contains_ptr GenerationalArena.reset GenerationalArena.destroy GenerationalArena.snapshot GenerationalArena.contains_snapshot GenerationalArena.restore\n",
        "database/common/arena.vr ArenaPhase ApPool ApConnection ApTx ApQuery ArenaScope ArenaScope.begin ArenaScope.commit ArenaScope.discard SpindleArena SpindleArena.with_config SpindleArena.alloc_bytes SpindleArena.allocate_region SpindleArena.region_address SpindleArena.generation SpindleArena.used SpindleArena.capacity SpindleArena.reset SpindleArena.snapshot SpindleArena.contains_snapshot SpindleArena.restore SpindleArena.destroy\n",
        "database/common/types.vr WireFormat FmtText FmtBinary WireReadError WireReader WireReader.new WireReader.need WireReader.read_u16_be WireReader.read_u32_be WireReader.read_i32_be WireReader.read_bytes WireReader.remaining ArenaSlice Clone@ArenaSlice.clone ArenaSlice.empty ArenaSlice.copy_from ArenaSlice.address ArenaSlice.is_stale ArenaSlice.len ArenaSlice.is_empty ArenaSlice.to_owned ArenaSlice.byte_at ArenaSlice.read_be ArenaWireValue AvNull AvPresent ArenaWireValue.copy_from ArenaWireValue.slice ArenaWireRow ArenaWireRow.with_values ArenaWireRow.is_stale ArenaWireRow.value ArenaWireRow.slice\n",
        "database/postgres/wire/backend.vr BackendDecodeError data_column_length data_row_end parse_data_row_arena read_arena_columns\n",
        "mod.vr\n"
    );

fn run_arena_probe(body: &str) {
    let client = format!(
        r#"
        module t3049_arena_growth;
        mount core.mem.arena.{{ArenaConfig, GenerationalArena}};
        mount core.intrinsics.runtime.mem_raw.{{load_byte, store_byte}};
        mount core.database.common.arena.{{SpindleArena, ArenaPhase}};
        mount core.database.postgres.wire.backend.parse_data_row_arena;

        {body}
    "#
    );
    let module = joined_task::module_with_source_clients(MANIFEST, &[], &[], &[&client]);
    joined_task::check_both_images(module.clone(), "t3049_arena_growth.main", 73);
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    let out = source_image::execute_module(wire, |_| {});
    assert_eq!(
        out.status.code(),
        Some(73),
        "stdout={}\nstderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
}

#[test]
fn raw_arena_pins_live_allocations_and_rewinds_snapshots_both_tiers() {
    run_arena_probe(
        r#"
        fn main() -> Int {
            let mut arena = GenerationalArena.with_config(ArenaConfig.custom(64, 4096, 200));
            let gen0 = arena.generation();
            let p1 = arena.alloc(48);
            if p1 == 0 { return 11; }
            let mut i = 0;
            while i < 48 {
                store_byte(p1 + i, (i * 3 + 5) & 255);
                i = i + 1;
            }

            // Force growth to chunk 1: p1 must stay pinned at its physical address.
            let p2 = arena.alloc(128);
            if p2 == 0 { return 12; }
            if arena.capacity() <= 64 { return 13; }
            if arena.generation() != gen0 { return 14; }
            if !arena.contains_ptr(p1) || !arena.contains_ptr(p2) { return 15; }
            let mut j = 0;
            while j < 128 {
                store_byte(p2 + j, (j * 7 + 1) & 255);
                j = j + 1;
            }
            // Verify p1 bytes are completely intact after growth + writes to p2.
            let mut k = 0;
            while k < 48 {
                if (load_byte(p1 + k) & 255) != ((k * 3 + 5) & 255) { return 16; }
                k = k + 1;
            }

            // Snapshot across chunks, grow again into chunk 2, then restore.
            let snap = arena.snapshot();
            let used_snap = arena.used();
            let p3 = arena.alloc(512);
            if p3 == 0 { return 17; }
            store_byte(p3, 99);
            if !arena.contains_ptr(p3) { return 18; }
            if !arena.restore(snap) { return 19; }
            if arena.used() != used_snap { return 20; }
            if arena.generation() != gen0 { return 21; }
            // p1 and p2 remain live and intact after restoring chunk 2 away.
            if !arena.contains_ptr(p1) || !arena.contains_ptr(p2) { return 22; }
            if (load_byte(p1 + 47) & 255) != ((47 * 3 + 5) & 255) { return 23; }
            if (load_byte(p2 + 127) & 255) != ((127 * 7 + 1) & 255) { return 24; }

            // Reset bumps generation and frees retired chunks.
            arena.reset();
            if arena.generation() <= gen0 { return 25; }
            if arena.used() != 0 { return 26; }

            // Destroy marks arena dead and blocks subsequent allocations.
            arena.destroy();
            if !arena.is_destroyed() { return 27; }
            if arena.alloc(16) != 0 { return 28; }
            73
        }
        "#,
    );
}

#[test]
fn unlimited_and_fixed_arena_growth_controls_both_tiers() {
    run_arena_probe(
        r#"
        fn main() -> Int {
            // max_capacity == 0 must allow unbounded growth (0 = no limit).
            let mut unbounded = GenerationalArena.with_config(ArenaConfig.custom(64, 0, 200));
            let a1 = unbounded.alloc(48);
            if a1 == 0 { return 31; }
            store_byte(a1, 77);
            let a2 = unbounded.alloc(256);
            if a2 == 0 { return 32; }
            if (load_byte(a1) & 255) != 77 { return 33; }
            // Overflow / negative size must return 0 cleanly.
            if unbounded.alloc(-1) != 0 { return 34; }
            if unbounded.alloc(Int.MAX) != 0 { return 35; }
            unbounded.destroy();

            // Fixed arena must refuse growth without corrupting existing bytes.
            let mut fixed = GenerationalArena.new(64);
            let f1 = fixed.alloc(48);
            if f1 == 0 { return 36; }
            store_byte(f1, 88);
            if fixed.alloc(32) != 0 { return 37; }
            if (load_byte(f1) & 255) != 88 { return 38; }
            fixed.destroy();
            73
        }
        "#,
    );
}

#[test]
fn postgres_data_rows_stay_live_across_chunk_growth_both_tiers() {
    run_arena_probe(
        r#"
        fn main() -> Int {
            let mut arena = SpindleArena.with_config(
                ArenaPhase.ApConnection,
                1,
                ArenaConfig.custom(64, 8192, 200),
            );
            let mut foreign = SpindleArena.with_config(
                ArenaPhase.ApConnection,
                1,
                ArenaConfig.fixed(256),
            );
            let formats: List<Int> = [1, 1];

            // Row 1: col 0 = 4 bytes (chunk 0), col 1 = 80 bytes (forces growth to chunk 1).
            let mut frame1: List<Byte> = [
                0_u8, 2_u8,
                0_u8, 0_u8, 0_u8, 4_u8, 0_u8, 0_u8, 0_u8, 42_u8,
                0_u8, 0_u8, 0_u8, 80_u8,
            ];
            let mut i = 0;
            while i < 80 {
                frame1.push(((i * 3 + 7) & 255) as Byte);
                i = i + 1;
            }
            let row1 = match parse_data_row_arena(frame1, &formats, &mut arena) {
                Result.Ok(r) => r,
                Result.Err(_) => return 41,
            };
            if arena.capacity() <= 64 { return 42; }

            // Row 2: col 0 = 4 bytes, col 1 = 160 bytes (forces growth to chunk 2).
            let mut frame2: List<Byte> = [
                0_u8, 2_u8,
                0_u8, 0_u8, 0_u8, 4_u8, 0_u8, 0_u8, 3_u8, 233_u8,
                0_u8, 0_u8, 0_u8, 160_u8,
            ];
            let mut j = 0;
            while j < 160 {
                frame2.push(((j * 5 + 11) & 255) as Byte);
                j = j + 1;
            }
            let row2 = match parse_data_row_arena(frame2, &formats, &mut arena) {
                Result.Ok(r) => r,
                Result.Err(_) => return 43,
            };

            if row1.is_stale(&arena) || row2.is_stale(&arena) { return 44; }
            if !row1.is_stale(&foreign) { return 45; }

            let r1c0 = row1.slice(0).unwrap();
            let r1c1 = row1.slice(1).unwrap();
            let r2c0 = row2.slice(0).unwrap();
            let r2c1 = row2.slice(1).unwrap();
            if r1c0.read_be(0, 4, &arena) != Maybe.Some(42) { return 46; }
            if r2c0.read_be(0, 4, &arena) != Maybe.Some(1001) { return 47; }
            if r1c1.byte_at(0, &arena) != Maybe.Some(7) { return 48; }
            if r1c1.byte_at(79, &arena) != Maybe.Some((79 * 3 + 7) & 255) { return 49; }
            if r2c1.byte_at(0, &arena) != Maybe.Some(11) { return 50; }
            if r2c1.byte_at(159, &arena) != Maybe.Some((159 * 5 + 11) & 255) { return 51; }
            let owned = match r1c1.to_owned(&arena) {
                Maybe.Some(b) => b,
                Maybe.None => return 52,
            };
            if owned.len() != 80 || (owned[79] as Int) != ((79 * 3 + 7) & 255) { return 53; }

            // Reset invalidates every decoded row and slice.
            arena.reset();
            if !row1.is_stale(&arena) || !row2.is_stale(&arena) { return 54; }
            if !r1c0.is_stale(&arena) || !r1c1.is_stale(&arena) { return 55; }
            if !r1c1.byte_at(0, &arena).is_none() { return 56; }
            arena.destroy();
            foreign.destroy();
            73
        }
        "#,
    );
}
