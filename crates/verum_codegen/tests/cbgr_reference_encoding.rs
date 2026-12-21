//! Native reference producers must share the VM's epoch/capability encoding.
#[cfg(target_os = "macos")]
#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;
#[cfg(target_os = "macos")]
#[allow(dead_code)]
#[path = "../../verum_vbc/tests/support/stdlib_client.rs"]
mod stdlib_client;
use std::sync::atomic::Ordering;
use verum_codegen::llvm::CbgrLowering;
use verum_common::{cbgr::AllocationHeader, layout};
use verum_llvm::{
    OptimizationLevel,
    context::Context,
    targets::{InitializationConfig, Target},
};

#[repr(C, align(32))]
struct Allocation {
    header: AllocationHeader,
    data: [u8; 32],
}

#[repr(C, align(32))]
struct RegisteredAllocation {
    // Matches heap_slot_registry::PREFIX (16 bytes) + 16-byte alignment pad so
    // `header` sits immediately at `data - 32` and `prefix` sits at `data - 48`.
    pad: [u64; 2],
    prefix: [u64; 2],
    header: AllocationHeader,
    data: [u8; 32],
}

#[test]
fn actual_thin_ref_producer_keeps_epoch_separate_from_capabilities() {
    Target::initialize_native(&InitializationConfig::default()).unwrap();
    let context = Context::create();
    let module = context.create_module("thin_ref_producer");
    let builder = context.create_builder();
    let pointer = context.ptr_type(Default::default());
    let function = module.add_function(
        "packed",
        context.i32_type().fn_type(&[pointer.into()], false),
        None,
    );
    let entry = context.append_basic_block(function, "entry");
    builder.position_at_end(entry);
    let mut cbgr = CbgrLowering::new(&context);
    let reference = cbgr
        .create_thin_ref(
            &builder,
            function.get_first_param().unwrap().into_pointer_value(),
        )
        .unwrap();
    let packed = builder
        .build_extract_value(reference, 2, "actual_packed")
        .unwrap();
    builder.build_return(Some(&packed)).unwrap();
    module.verify().unwrap();
    let engine = module
        .create_jit_execution_engine(OptimizationLevel::None)
        .unwrap();
    // SAFETY: the generated function takes one pointer and returns its packed u32.
    let packed = unsafe {
        engine
            .get_function::<unsafe extern "C" fn(*mut u8) -> u32>("packed")
            .unwrap()
    };
    for epoch in [1u16, 0x1234, u16::MAX] {
        for caps in [1u16, 3, 0, 0x00ff] {
            let mut allocation = Allocation {
                header: AllocationHeader::new(32, 32, 1, caps),
                data: [0; 32],
            };
            allocation.header.store_epoch(epoch, Ordering::Relaxed);
            // SAFETY: the live allocation has the real 32-byte header immediately
            // preceding the pointer read by CbgrLowering::create_thin_ref.
            let actual = unsafe { packed.call(allocation.data.as_mut_ptr()) };
            assert_eq!(
                actual,
                (u32::from(epoch) << layout::CAPS_BITS) | u32::from(caps),
                "epoch={epoch:#x}, caps={caps:#x}"
            );
        }
    }
}

#[repr(C)]
#[derive(Clone, Copy)]
struct Snapshot {
    pointer: *mut u8,
    generation: u32,
    epoch_caps: u32,
}

#[test]
fn actual_native_checks_distinguish_lifetime_and_capability_refusals() {
    use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering};
    use verum_common::{Text, cbgr::caps};
    use verum_llvm::{memory_buffer::MemoryBuffer, values::AnyValue};
    Target::initialize_native(&InitializationConfig::default()).unwrap();
    let context = Context::create();
    let ast = verum_fast_parser::Parser::new("fn main() {}")
        .parse_module()
        .unwrap();
    let vbc = verum_vbc::codegen::VbcCodegen::new()
        .compile_module(&ast)
        .unwrap();
    let mut lower = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("reference_validation").with_debug_info(false),
    );
    lower.lower_module(&vbc).unwrap();
    let module = lower.module();
    let builder = context.create_builder();
    let pointer = context.ptr_type(Default::default());
    let make = module.add_function(
        "snapshot",
        context
            .void_type()
            .fn_type(&[pointer.into(), pointer.into()], false),
        None,
    );
    builder.position_at_end(context.append_basic_block(make, "entry"));
    let mut cbgr = CbgrLowering::new(&context);
    let snapshot = cbgr
        .create_thin_ref(
            &builder,
            make.get_nth_param(0).unwrap().into_pointer_value(),
        )
        .unwrap();
    builder
        .build_store(
            make.get_nth_param(1).unwrap().into_pointer_value(),
            snapshot,
        )
        .unwrap();
    builder.build_return(None).unwrap();
    for (name, required) in [
        ("direct_read", caps::READ),
        ("direct_write", caps::WRITE),
        ("direct_both", caps::READ | caps::WRITE),
    ] {
        let function = module.add_function(
            name,
            context.bool_type().fn_type(&[pointer.into()], false),
            None,
        );
        builder.position_at_end(context.append_basic_block(function, "entry"));
        let snapshot = builder
            .build_load(
                cbgr.thin_ref_type(),
                function.get_first_param().unwrap().into_pointer_value(),
                "snapshot",
            )
            .unwrap()
            .into_struct_value();
        let valid = cbgr
            .reference_is_valid(&builder, &module, snapshot, required)
            .unwrap();
        builder.build_return(Some(&valid)).unwrap();
    }
    // Keep the actual emitted validator, registry globals, and callers; unrelated
    // platform services are not replaced by host-side doubles in this focused JIT gate.
    let mut definitions = Text::new();
    for global_name in ["verum.heap.slot.buckets", "verum.heap.slot.locks"] {
        let global = module.get_global(global_name).unwrap();
        definitions.push_str(&global.print_to_string().to_string());
        definitions.push('\n');
    }
    for name in [
        "verum.heap.slot.transition",
        "snapshot",
        "direct_read",
        "direct_write",
        "direct_both",
        "verum_cbgr_invalidate",
        "verum_cbgr_validate_ref",
        "verum_cbgr_check",
        "verum_cbgr_check_write",
        "verum_cbgr_check_fat",
    ] {
        let function = module.get_function(name).unwrap();
        assert!(function.verify(true), "{name}");
        definitions.push_str(&function.print_to_string().to_string());
        definitions.push('\n');
    }
    let executable = context
        .create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(
            definitions.as_bytes(),
            "actual_reference_runtime",
        ))
        .unwrap();
    executable.verify().unwrap();
    let engine = executable
        .create_jit_execution_engine(OptimizationLevel::None)
        .unwrap();
    // SAFETY: these exact ABI types match the emitted pointer arguments. Every
    // allocation/header below remains alive through its validation call.
    unsafe {
        let transition = engine
            .get_function::<unsafe extern "C" fn(*mut u8, u8, i64, i64, i64) -> i64>(
                "verum.heap.slot.transition",
            )
            .unwrap();
        let invalidate = engine
            .get_function::<unsafe extern "C" fn(*mut u8)>("verum_cbgr_invalidate")
            .unwrap();
        let make = engine
            .get_function::<unsafe extern "C" fn(*mut u8, *mut Snapshot)>("snapshot")
            .unwrap();
        let read = engine
            .get_function::<unsafe extern "C" fn(*const Snapshot) -> bool>("direct_read")
            .unwrap();
        let write = engine
            .get_function::<unsafe extern "C" fn(*const Snapshot) -> bool>("direct_write")
            .unwrap();
        let both = engine
            .get_function::<unsafe extern "C" fn(*const Snapshot) -> bool>("direct_both")
            .unwrap();
        let public_read = engine
            .get_function::<unsafe extern "C" fn(*const Snapshot) -> bool>("verum_cbgr_check")
            .unwrap();
        let public_write = engine
            .get_function::<unsafe extern "C" fn(*const Snapshot) -> bool>("verum_cbgr_check_write")
            .unwrap();
        let public_fat = engine
            .get_function::<unsafe extern "C" fn(*const Snapshot) -> bool>("verum_cbgr_check_fat")
            .unwrap();
        let mut allocation = RegisteredAllocation {
            pad: [0; 2],
            prefix: [0; 2],
            header: AllocationHeader::new(32, 32, 1, caps::ALL as u16),
            data: [0; 32],
        };
        allocation.header.store_epoch(0x1234, Ordering::Release);
        let mut reference = Snapshot {
            pointer: std::ptr::null_mut(),
            generation: 0,
            epoch_caps: 0,
        };
        make.call(allocation.data.as_mut_ptr(), &mut reference);
        assert_eq!(
            reference.epoch_caps,
            (0x1234 << layout::CAPS_BITS) | caps::ALL
        );
        // Unregistered addresses MUST be refused before touching header storage (T2719).
        assert!(!read.call(&reference), "unregistered address must fail closed");
        assert!(!public_read.call(&reference), "unregistered address must fail closed");
        assert!(!public_write.call(&reference), "unregistered address must fail closed");

        // Publish into the live allocation registry (Action::Publish = 0).
        assert_eq!(transition.call(allocation.data.as_mut_ptr(), 0, 0, 0, 0), 1);
        assert!(read.call(&reference));
        assert!(write.call(&reference));
        assert!(both.call(&reference));
        assert!(public_read.call(&reference));
        assert!(public_write.call(&reference));
        assert!(public_fat.call(&reference));

        allocation
            .header
            .store_generation(reference.generation + 1, Ordering::Release);
        assert!(
            !read.call(&reference),
            "stale generation on a live allocation"
        );
        assert!(!public_read.call(&reference));
        allocation
            .header
            .store_generation(reference.generation, Ordering::Release);
        allocation.header.store_epoch(0x1235, Ordering::Release);
        assert!(!read.call(&reference), "stale epoch on a live allocation");
        assert!(!public_fat.call(&reference));
        allocation.header.store_epoch(0x1234, Ordering::Release);

        let readonly = Snapshot {
            epoch_caps: (0x1234 << layout::CAPS_BITS) | caps::READ,
            ..reference
        };
        assert!(read.call(&readonly));
        assert!(!write.call(&readonly), "readonly snapshot cannot write");
        assert!(!both.call(&readonly), "one requested bit cannot grant both");
        assert!(!public_write.call(&readonly));
        allocation
            .header
            .store_capabilities(caps::READ as u16, Ordering::Release);
        assert!(
            !write.call(&reference),
            "allocation can revoke snapshot authority"
        );
        assert!(!public_write.call(&reference));
        assert!(read.call(&reference));
        allocation.header.store_capabilities(0, Ordering::Release);
        assert!(!read.call(&reference), "revoked read capability");

        // Restore capabilities, then test verum_cbgr_invalidate (revokes gen without unlinking).
        allocation
            .header
            .store_capabilities(caps::ALL as u16, Ordering::Release);
        assert!(read.call(&reference));
        invalidate.call(allocation.data.as_mut_ptr());
        assert!(!read.call(&reference), "invalidated allocation must fail closed");
        assert!(!public_read.call(&reference));
        // Even a forged snapshot with expected_gen == 0 must never validate a revoked header.
        let forged_zero_gen = Snapshot {
            generation: 0,
            ..reference
        };
        assert!(!read.call(&forged_zero_gen));

        // Retire from registry (Action::Retire = 3); subsequent checks & invalidate fail closed.
        allocation
            .header
            .store_generation(reference.generation, Ordering::Release);
        assert!(read.call(&reference));
        assert_eq!(transition.call(allocation.data.as_mut_ptr(), 3, 0, 0, 0), 1);
        assert!(!read.call(&reference), "retired allocation must fail closed");
        assert!(!public_read.call(&reference));
        assert!(!public_write.call(&reference));
        assert!(!public_fat.call(&reference));
        invalidate.call(allocation.data.as_mut_ptr());
        invalidate.call(std::ptr::null_mut());

        let null = Snapshot {
            pointer: std::ptr::null_mut(),
            ..reference
        };
        assert!(
            !read.call(&null),
            "null is refused before accessing its header"
        );
        let zero = Snapshot {
            pointer: 1usize as *mut u8,
            generation: 0,
            ..reference
        };
        assert!(
            !read.call(&zero),
            "invalid generation is refused before header access"
        );
    }
}

#[test]
fn explicit_check_and_dereference_instructions_emit_real_validation() {
    use verum_codegen::llvm::{FunctionContext, instruction::lower_instruction};
    use verum_llvm::values::AnyValue;
    use verum_vbc::{Reg, instruction::Instruction};
    let context = Context::create();
    let module = context.create_module("instruction_reference_checks");
    for (name, operation) in [
        ("explicit_check", Instruction::ChkRef { ref_reg: Reg(0) }),
        (
            "read_reference",
            Instruction::Deref {
                dst: Reg(1),
                ref_reg: Reg(0),
            },
        ),
    ] {
        let function = module.add_function(
            name,
            context
                .i32_type()
                .fn_type(&[context.ptr_type(Default::default()).into()], false),
            None,
        );
        let mut ctx = FunctionContext::new(&context, &module, function, name);
        ctx.builder()
            .position_at_end(context.append_basic_block(function, "entry"));
        let snapshot = ctx
            .builder()
            .build_load(
                CbgrLowering::new(&context).thin_ref_type(),
                function.get_first_param().unwrap().into_pointer_value(),
                "actual_snapshot",
            )
            .unwrap();
        ctx.set_register(0, snapshot);
        lower_instruction(&mut ctx, &operation).unwrap();
        ctx.builder()
            .build_return(Some(&context.i32_type().const_int(73, false)))
            .unwrap();
        assert!(function.verify(true));
        let ir = function.print_to_string().to_string();
        assert!(
            ir.contains("call i1 @verum_cbgr_validate_ref"),
            "{name}: {ir}"
        );
        assert!(
            ir.contains("call void @verum_panic"),
            "invalid references need an enforced refusal: {ir}"
        );
    }
    module.verify().unwrap();
}

#[cfg(target_os = "macos")]
#[test]
fn released_large_and_small_cbgr_allocations_fail_closed_without_faulting_in_native_executable() {
    use std::process::Command;
    use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering};
    use verum_llvm::{
        IntPredicate,
        targets::{CodeModel, FileType, RelocMode, TargetMachine},
    };

    Target::initialize_native(&InitializationConfig::default()).unwrap();
    let triple = TargetMachine::get_default_triple();
    let machine = Target::from_triple(&triple)
        .unwrap()
        .create_target_machine(
            &triple,
            "generic",
            "",
            OptimizationLevel::Default,
            RelocMode::PIC,
            CodeModel::Default,
        )
        .unwrap();
    let context = Context::create();
    // Compile an empty Verum module to emit the exact native CBGR runtime
    // (verum_cbgr_allocate, verum_cbgr_deallocate, verum_cbgr_check*,
    // verum_cbgr_validate_ref, verum_cbgr_invalidate, heap_slot_registry).
    let ast = verum_fast_parser::Parser::new("fn noop() {}")
        .parse_module()
        .unwrap();
    let vbc = verum_vbc::codegen::VbcCodegen::new()
        .compile_module(&ast)
        .unwrap();
    let mut lower = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("t2719_released_owner").with_debug_info(false),
    );
    lower.lower_module(&vbc).unwrap();
    let module = lower.module();

    // Emit native `main() -> i32` directly in LLVM IR calling the exact
    // emitted allocator, snapshot producer, deallocator (munmap for >4096B!),
    // and validators — zero C/C++ shims, zero libc beyond libSystem.
    let i32_ty = context.i32_type();
    let i64_ty = context.i64_type();
    let ptr_ty = context.ptr_type(Default::default());
    let main_fn = module.add_function("main", i32_ty.fn_type(&[], false), None);
    let entry = context.append_basic_block(main_fn, "entry");
    let builder = context.create_builder();
    builder.position_at_end(entry);

    let alloc_fn = module.get_function("verum_cbgr_allocate").unwrap();
    let dealloc_fn = module.get_function("verum_cbgr_deallocate").unwrap();
    let check_read_fn = module.get_function("verum_cbgr_check").unwrap();
    let check_write_fn = module.get_function("verum_cbgr_check_write").unwrap();
    let check_fat_fn = module.get_function("verum_cbgr_check_fat").unwrap();
    let validate_fn = module.get_function("verum_cbgr_validate_ref").unwrap();
    let invalidate_fn = module.get_function("verum_cbgr_invalidate").unwrap();

    let mut cbgr = CbgrLowering::new(&context);
    let thin_ty = cbgr.thin_ref_type();
    let snap_slot = builder.build_alloca(thin_ty, "snap_slot").unwrap();
    let snap_slot2 = builder.build_alloca(thin_ty, "snap_slot2").unwrap();

    let fail = |code: u64, cond: verum_llvm::values::IntValue<'_>, next_name: &str| {
        let fail_bb = context.append_basic_block(main_fn, &format!("fail_{code}"));
        let ok_bb = context.append_basic_block(main_fn, next_name);
        builder
            .build_conditional_branch(cond, ok_bb, fail_bb)
            .unwrap();
        builder.position_at_end(fail_bb);
        builder
            .build_return(Some(&i32_ty.const_int(code, false)))
            .unwrap();
        builder.position_at_end(ok_bb);
    };
    let expect_bool = |val: verum_llvm::values::IntValue<'_>, want: bool, code: u64, name: &str| {
        let cmp = builder
            .build_int_compare(
                IntPredicate::EQ,
                val,
                val.get_type().const_int(u64::from(want), false),
                "expect",
            )
            .unwrap();
        fail(code, cmp, name);
    };

    // 1. Large allocation (65536 bytes -> mmap/munmap page) allocate -> snapshot -> check -> free -> check!
    let large_ptr = builder
        .build_call(alloc_fn, &[i64_ty.const_int(65536, false).into()], "large")
        .unwrap()
        .try_as_basic_value()
        .basic()
        .unwrap()
        .into_pointer_value();
    let nonnull = builder.build_is_not_null(large_ptr, "large_nonnull").unwrap();
    fail(1, nonnull, "large_allocated");

    let large_snap = cbgr.create_thin_ref(&builder, large_ptr).unwrap();
    builder.build_store(snap_slot, large_snap).unwrap();

    let r1 = builder
        .build_call(check_read_fn, &[snap_slot.into()], "r1")
        .unwrap()
        .try_as_basic_value()
        .basic()
        .unwrap()
        .into_int_value();
    expect_bool(r1, true, 2, "large_read_ok");
    let w1 = builder
        .build_call(check_write_fn, &[snap_slot.into()], "w1")
        .unwrap()
        .try_as_basic_value()
        .basic()
        .unwrap()
        .into_int_value();
    expect_bool(w1, true, 3, "large_write_ok");

    // Extract packed gen|epoch for direct verum_cbgr_validate_ref call.
    let gen32 = builder
        .build_extract_value(large_snap, 1, "large_gen")
        .unwrap()
        .into_int_value();
    let ec32 = builder
        .build_extract_value(large_snap, 2, "large_ec")
        .unwrap()
        .into_int_value();
    let ep32 = builder
        .build_right_shift(ec32, i32_ty.const_int(16, false), false, "large_ep")
        .unwrap();
    let ep64 = builder
        .build_left_shift(
            builder.build_int_z_extend(ep32, i64_ty, "ep64").unwrap(),
            i64_ty.const_int(32, false),
            "ep_hi",
        )
        .unwrap();
    let gen64 = builder.build_int_z_extend(gen32, i64_ty, "gen64").unwrap();
    let packed = builder.build_or(ep64, gen64, "packed").unwrap();
    let large_addr = builder.build_ptr_to_int(large_ptr, i64_ty, "large_addr").unwrap();

    let v1 = builder
        .build_call(validate_fn, &[large_addr.into(), packed.into()], "v1")
        .unwrap()
        .try_as_basic_value()
        .basic()
        .unwrap()
        .into_int_value();
    expect_bool(v1, true, 4, "large_validate_ok");

    // Release (unmaps the OS page via verum_os_free / munmap!).
    builder
        .build_call(dealloc_fn, &[large_ptr.into()], "")
        .unwrap();

    // Every post-release check MUST return false without faulting (no SIGSEGV / exit 139)!
    let r2 = builder
        .build_call(check_read_fn, &[snap_slot.into()], "r2")
        .unwrap()
        .try_as_basic_value()
        .basic()
        .unwrap()
        .into_int_value();
    expect_bool(r2, false, 5, "large_post_free_read_false");
    let w2 = builder
        .build_call(check_write_fn, &[snap_slot.into()], "w2")
        .unwrap()
        .try_as_basic_value()
        .basic()
        .unwrap()
        .into_int_value();
    expect_bool(w2, false, 6, "large_post_free_write_false");
    let f2 = builder
        .build_call(check_fat_fn, &[snap_slot.into()], "f2")
        .unwrap()
        .try_as_basic_value()
        .basic()
        .unwrap()
        .into_int_value();
    expect_bool(f2, false, 7, "large_post_free_fat_false");
    let v2 = builder
        .build_call(validate_fn, &[large_addr.into(), packed.into()], "v2")
        .unwrap()
        .try_as_basic_value()
        .basic()
        .unwrap()
        .into_int_value();
    expect_bool(v2, false, 8, "large_post_free_validate_false");
    // Invalidate and double-free on the unmapped address must also be safe no-ops.
    builder
        .build_call(invalidate_fn, &[large_ptr.into()], "")
        .unwrap();
    builder
        .build_call(dealloc_fn, &[large_ptr.into()], "")
        .unwrap();

    // 2. Small allocation reuse control: allocate -> snapshot -> deallocate -> reallocate.
    // Old snapshot MUST stay refused even if allocator reuses the same address, while new snapshot passes.
    let small1 = builder
        .build_call(alloc_fn, &[i64_ty.const_int(64, false).into()], "small1")
        .unwrap()
        .try_as_basic_value()
        .basic()
        .unwrap()
        .into_pointer_value();
    let s1_snap = cbgr.create_thin_ref(&builder, small1).unwrap();
    builder.build_store(snap_slot, s1_snap).unwrap();
    let sr1 = builder
        .build_call(check_read_fn, &[snap_slot.into()], "sr1")
        .unwrap()
        .try_as_basic_value()
        .basic()
        .unwrap()
        .into_int_value();
    expect_bool(sr1, true, 10, "small1_live");

    builder.build_call(dealloc_fn, &[small1.into()], "").unwrap();
    let sr2 = builder
        .build_call(check_read_fn, &[snap_slot.into()], "sr2")
        .unwrap()
        .try_as_basic_value()
        .basic()
        .unwrap()
        .into_int_value();
    expect_bool(sr2, false, 11, "small1_freed");

    let small2 = builder
        .build_call(alloc_fn, &[i64_ty.const_int(64, false).into()], "small2")
        .unwrap()
        .try_as_basic_value()
        .basic()
        .unwrap()
        .into_pointer_value();
    let s2_snap = cbgr.create_thin_ref(&builder, small2).unwrap();
    builder.build_store(snap_slot2, s2_snap).unwrap();
    let sr_stale = builder
        .build_call(check_read_fn, &[snap_slot.into()], "sr_stale")
        .unwrap()
        .try_as_basic_value()
        .basic()
        .unwrap()
        .into_int_value();
    expect_bool(sr_stale, false, 12, "small1_stale_after_reuse");
    let sr_fresh = builder
        .build_call(check_read_fn, &[snap_slot2.into()], "sr_fresh")
        .unwrap()
        .try_as_basic_value()
        .basic()
        .unwrap()
        .into_int_value();
    expect_bool(sr_fresh, true, 13, "small2_fresh_valid");

    // Revoke small2 without deallocating: check must fail immediately, then deallocate succeeds.
    builder
        .build_call(invalidate_fn, &[small2.into()], "")
        .unwrap();
    let sr_revoked = builder
        .build_call(check_read_fn, &[snap_slot2.into()], "sr_revoked")
        .unwrap()
        .try_as_basic_value()
        .basic()
        .unwrap()
        .into_int_value();
    expect_bool(sr_revoked, false, 14, "small2_revoked");
    builder.build_call(dealloc_fn, &[small2.into()], "").unwrap();

    // Arbitrary unmapped bogus pointer must also fail closed without faulting.
    let bogus = builder
        .build_int_to_ptr(i64_ty.const_int(0x0000_0001_0000_1000, false), ptr_ty, "bogus")
        .unwrap();
    let bogus_snap = builder
        .build_insert_value(s2_snap, bogus, 0, "bogus_snap")
        .unwrap()
        .into_struct_value();
    builder.build_store(snap_slot, bogus_snap).unwrap();
    let sr_bogus = builder
        .build_call(check_read_fn, &[snap_slot.into()], "sr_bogus")
        .unwrap()
        .try_as_basic_value()
        .basic()
        .unwrap()
        .into_int_value();
    expect_bool(sr_bogus, false, 15, "bogus_refused");

    builder
        .build_return(Some(&i32_ty.const_int(73, false)))
        .unwrap();

    module.set_triple(&triple);
    module.set_data_layout(&machine.get_target_data().get_data_layout());
    module.verify().expect("valid native IR");
    let dir = tempfile::tempdir().unwrap();
    let obj = dir.path().join("t2719.o");
    let exe = dir.path().join("t2719");
    machine
        .write_to_file(module, FileType::Object, &obj)
        .expect("emit object");
    let link = Command::new("cc")
        .arg(&obj)
        .args(["-Wl,-dead_strip", "-nostdlib", "-lSystem", "-o"])
        .arg(&exe)
        .output()
        .expect("link");
    assert!(
        link.status.success(),
        "link failed: {}",
        String::from_utf8_lossy(&link.stderr)
    );
    let run = Command::new(&exe).output().expect("execute native binary");
    assert_eq!(
        run.status.code(),
        Some(73),
        "T2719 native released-owner check failed: status={:?}, stderr={}",
        run.status,
        String::from_utf8_lossy(&run.stderr)
    );
}

#[cfg(target_os = "macos")]
#[test]
fn concurrent_large_allocation_retirement_never_faults_under_validation() {
    let client = r#"
        module t2719_concurrent_retirement;
        mount core.sys.darwin.libsystem.{PthreadT, PthreadAttr, pthread_create, pthread_join};
        mount core.sys.darwin.thread.yield_now;
        mount core.sync.atomic.{AtomicU64, MemoryOrdering};

        @intrinsic("cbgr_allocate") unsafe fn cbgr_allocate(size: Int, align: Int) -> Int;
        @intrinsic("cbgr_deallocate") unsafe fn cbgr_deallocate(ptr: Int);
        @intrinsic("cbgr_get_generation") unsafe fn cbgr_get_generation(ptr: *const Byte) -> UInt32;
        @intrinsic("cbgr_validate_ref") unsafe fn cbgr_validate_ref(ptr: Int, packed: Int) -> Int;

        static SHARED_PTR: AtomicU64 = AtomicU64.new(0);
        static SHARED_STAMP: AtomicU64 = AtomicU64.new(0);
        static DONE: AtomicU64 = AtomicU64.new(0);
        static OBSERVATIONS: AtomicU64 = AtomicU64.new(0);

        fn reader_worker(_arg: *mut Byte) -> *mut Byte {
            while DONE.load(MemoryOrdering.Acquire) == 0 {
                let ptr = SHARED_PTR.load(MemoryOrdering.Acquire) as Int;
                let stamp = SHARED_STAMP.load(MemoryOrdering.Acquire) as Int;
                if ptr != 0 {
                    // Must NEVER fault even if main thread concurrently unmaps `ptr` via munmap!
                    let _ = unsafe { cbgr_validate_ref(ptr, stamp) };
                    let _ = OBSERVATIONS.fetch_add(1, MemoryOrdering.Relaxed);
                } else {
                    yield_now();
                }
            }
            0 as *mut Byte
        }

        fn main() -> Int {
            let mut handle: PthreadT = 0 as *mut Byte;
            let rc = unsafe {
                pthread_create(
                    &mut handle as *mut PthreadT,
                    0 as *const PthreadAttr,
                    reader_worker,
                    0 as *mut Byte,
                )
            };
            if rc != 0 { return 1; }

            let mut i = 0;
            while i < 200 {
                // Alternate large (65536B -> mmap/munmap) and small (64B -> freelist reuse) blocks.
                let size = if (i % 2) == 0 { 65536 } else { 64 };
                let ptr = unsafe { cbgr_allocate(size, 8) };
                if ptr == 0 { return 2; }
                let gen = unsafe { cbgr_get_generation(ptr as *const Byte) } as UInt64;
                // Epoch starts at 0 for fresh allocations; pack gen in low 32 bits.
                SHARED_STAMP.store(gen, MemoryOrdering.Release);
                SHARED_PTR.store(ptr as UInt64, MemoryOrdering.Release);
                if unsafe { cbgr_validate_ref(ptr, gen as Int) } != 1 { return 3; }
                yield_now();
                // Unmap/retire while reader_worker is actively calling cbgr_validate_ref(ptr, gen)!
                unsafe { cbgr_deallocate(ptr); }
                if unsafe { cbgr_validate_ref(ptr, gen as Int) } != 0 { return 4; }
                i += 1;
            }

            DONE.store(1, MemoryOrdering.Release);
            let mut joined: *mut Byte = 0 as *mut Byte;
            if unsafe { pthread_join(handle, &mut joined as *mut *mut Byte) } != 0 { return 5; }
            if OBSERVATIONS.load(MemoryOrdering.Acquire) == 0 { return 6; }
            73
        }
    "#;
    let source = stdlib_client::module(
        include_str!("../../verum_vbc/tests/fixtures/runtime_thread.symbols"),
        client,
    );
    let wire = verum_vbc::deserialize::deserialize_module_validated(
        &verum_vbc::serialize::serialize_module(&source).unwrap(),
    )
    .unwrap();
    source_image::run_module(wire, |_| {});
}
