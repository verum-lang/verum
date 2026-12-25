//! Exercise the pinned C ABI through the public wrapper, including the verifier.

use verum_llvm::builder::{BuilderError, CmpxchgOrderingError};
use verum_llvm::context::Context;
use verum_llvm::memory_buffer::MemoryBuffer;
use verum_llvm::support::get_llvm_version;
use verum_llvm::values::{AnyValue, AsValueRef, FIRST_CUSTOM_METADATA_KIND_ID, InstructionOpcode};
use verum_llvm::{AddressSpace, AtomicOrdering, AtomicRMWBinOp, LLVM_VERSION};

#[test]
fn configured_and_linked_versions_agree() {
    assert_eq!(LLVM_VERSION, "23.1.8");
    assert_eq!(get_llvm_version(), (23, 1, 8));
}

#[test]
fn branch_opcodes_and_indirect_callees_keep_their_identity() {
    let cx = Context::create();
    let module = cx.create_module("branches");
    let b = cx.create_builder();
    let ptr = cx.ptr_type(AddressSpace::default());
    let callee_type = cx.void_type().fn_type(&[], false);
    let target = module.add_function("direct", callee_type, None);
    let ty = cx
        .void_type()
        .fn_type(&[ptr.into(), cx.bool_type().into()], false);
    let caller = module.add_function("caller", ty, None);
    let entry = cx.append_basic_block(caller, "entry");
    let left = cx.append_basic_block(caller, "left");
    let end = cx.append_basic_block(caller, "end");
    let arg = caller.get_first_param().unwrap().into_pointer_value();
    let cond = caller.get_nth_param(1).unwrap().into_int_value();
    b.position_at_end(entry);
    let branch = b.build_conditional_branch(cond, left, end).unwrap();
    assert!(branch.is_conditional());
    assert_eq!(branch.get_opcode(), InstructionOpcode::CondBr);
    // LLVM 23 aligns the operand order with the true and false successors.
    use verum_llvm::values::Operand;
    assert_eq!(branch.get_operand(0), Some(Operand::Value(cond.into())));
    assert_eq!(branch.get_operand(1), Some(Operand::Block(left)));
    assert_eq!(branch.get_operand(2), Some(Operand::Block(end)));
    b.position_at_end(left);
    let call = b.build_indirect_call(callee_type, arg, &[], "").unwrap();
    assert_eq!(call.get_called_value(), arg);
    assert!(call.get_called_fn_value().is_none());
    let branch = b.build_unconditional_branch(end).unwrap();
    assert_eq!(branch.get_opcode(), InstructionOpcode::UncondBr);
    assert!(!branch.is_conditional());
    b.position_at_end(end);
    let call = b.build_call(target, &[], "").unwrap();
    assert_eq!(call.get_called_fn_value(), Some(target));
    assert_eq!(
        call.get_called_value().as_value_ref(),
        target.as_value_ref()
    );
    assert!(!b.build_return(None).unwrap().is_conditional());
    module.verify().unwrap();
}

#[test]
fn integer_construction_truncates_only_when_required() {
    let cx = Context::create();
    for width in [1, 7, 8, 16, 32, 63, 64] {
        let ty = cx.custom_width_int_type(width);
        for signed in [true, false] {
            let n = ty.const_int(u64::MAX, signed);
            assert_eq!(
                n.get_zero_extended_constant(),
                Some(u64::MAX >> (64 - width))
            );
            assert_eq!(n.get_sign_extended_constant(), Some(-1));
        }
    }
    let ty = cx.i128_type();
    let signed = ty.const_int(u64::MAX, true);
    let unsigned = ty.const_int(u64::MAX, false);
    assert_eq!(signed.print_to_string().to_str().unwrap(), "i128 -1");
    assert_eq!(
        unsigned.print_to_string().to_str().unwrap(),
        "i128 18446744073709551615"
    );
    let b = cx.create_builder();
    assert_eq!(
        b.build_int_nsw_add(unsigned, signed, ""),
        Err(BuilderError::UnsetPosition)
    );
}

#[test]
fn metadata_contents_are_length_delimited() {
    let cx = Context::create();
    assert_eq!(cx.get_kind_id("callgraph"), 54);
    assert_eq!(cx.get_kind_id("verum.test"), FIRST_CUSTOM_METADATA_KIND_ID);
    for text in ["", "plain", "before\0after", "λ\0"] {
        let metadata = cx.metadata_string(text);
        assert_eq!(metadata.get_string_value(), Some(text.as_bytes()));
    }
    assert_eq!(cx.metadata_node(&[]).get_string_value(), None);
}

#[test]
fn parse_owned_ir_after_source_drop_and_recover_from_bad_ir() {
    let cx = Context::create();
    let buf = {
        let data = *b"define i32 @answer() { ret i32 42 }";
        MemoryBuffer::create_from_memory_range_copy(&data, "answer")
    };
    let bad = MemoryBuffer::create_from_memory_range_copy(b"define i32 @bad(", "bad");
    assert!(cx.create_module_from_ir(bad).is_err());
    let module = cx.create_module_from_ir(buf).unwrap();
    assert!(module.get_function("answer").is_some());
    module.verify().unwrap();
}

#[test]
fn fields_are_not_operands_and_functions_are_not_storage() {
    let cx = Context::create();
    let module = cx.create_module("fields");
    let ty = cx.struct_type(&[cx.i8_type().into(), cx.i32_type().into()], false);
    let zero = ty.const_zero();
    assert_eq!(zero.count_fields(), 2);
    assert_eq!(zero.get_fields().count(), 2);
    assert_eq!(
        zero.get_field_at_index(1)
            .unwrap()
            .into_int_value()
            .get_zero_extended_constant(),
        Some(0)
    );
    assert!(zero.get_field_at_index(2).is_none());
    let fn_type = cx.void_type().fn_type(&[ty.into()], false);
    let f = module.add_function("f", fn_type, None);
    let arg = f.get_first_param().unwrap().into_struct_value();
    assert_eq!(arg.count_fields(), 2);
    assert_eq!(arg.get_fields().count(), 0);
    assert_eq!(arg.get_field_at_index(0), None);
    let handle = f.as_global_value();
    assert!(!handle.is_global_variable());
    assert!(handle.get_initializer().is_none());
    assert!(!handle.is_thread_local());
    assert_eq!(handle.get_thread_local_mode(), None);
    let g = module.add_global(ty, None, "g");
    assert!(g.is_global_variable());
    g.set_initializer(&zero);
    g.set_thread_local(true);
    assert!(g.is_thread_local());
    assert_eq!(g.get_initializer().unwrap().into_struct_value(), zero);
    module.verify().unwrap();
}

#[test]
fn atomic_ir_checks_operand_kind_ordering_and_alignment() {
    use AtomicOrdering::*;
    use AtomicRMWBinOp::*;
    let cx = Context::create();
    let module = cx.create_module("atomics");
    let b = cx.create_builder();
    let ty = cx
        .void_type()
        .fn_type(&[cx.ptr_type(Default::default()).into()], false);
    let f = module.add_function("f", ty, None);
    b.position_at_end(cx.append_basic_block(f, "entry"));
    let ptr = f.get_first_param().unwrap().into_pointer_value();
    let one = cx.i32_type().const_int(1, false);
    let two = cx.i32_type().const_int(2, false);
    let fp = cx.f32_type().const_float(1.0);
    for op in [FMaximumNum, FMinimumNum] {
        assert_eq!(
            b.build_atomicrmw(op, ptr, one, Monotonic),
            Err(BuilderError::AtomicOperand)
        );
        let v = b.build_float_atomicrmw(op, ptr, fp, Monotonic).unwrap();
        let inst = v.as_instruction().unwrap();
        assert_eq!(inst.get_atomic_rmw_bin_op(), Some(op));
        inst.set_alignment(8).unwrap();
        assert_eq!(inst.get_alignment(), Ok(8));
    }
    assert_eq!(
        b.build_float_atomicrmw(Add, ptr, fp, Acquire),
        Err(BuilderError::AtomicOperand)
    );
    for failure in [Release, AcquireRelease] {
        assert_eq!(
            b.build_cmpxchg(ptr, one, two, Monotonic, failure),
            Err(BuilderError::CmpxchgOrdering(
                CmpxchgOrderingError::ReleaseOrAcqRel
            ))
        );
    }
    let cmp = b.build_cmpxchg(ptr, one, two, Monotonic, Acquire).unwrap();
    let inst = cmp.as_instruction().unwrap();
    assert!(inst.set_alignment(3).is_err());
    inst.set_alignment(4).unwrap();
    assert_eq!(inst.get_alignment(), Ok(4));
    b.build_return(None).unwrap();
    module.verify().unwrap();
}

#[test]
fn byte_types_and_values_round_trip_without_becoming_integers() {
    use verum_llvm::types::{AnyType, BasicType, ByteType};
    use verum_llvm::values::BasicValue;
    let cx = Context::create();
    assert_eq!(cx.byte_type(0), None);
    assert_eq!(cx.byte_type(ByteType::MAX_BITS + 1), None);
    for width in [1, 7, 8, 32, 64, 128] {
        let ty = cx.byte_type(width).unwrap();
        assert_eq!(ty.get_bit_width(), width);
        assert_eq!(ty.as_any_type_enum().into_byte_type(), ty);
        let basic = ty.as_basic_type_enum();
        assert!(basic.is_byte_type());
        assert!(!basic.is_int_type());
        let literal = ty.const_byte(u64::MAX);
        assert_eq!(literal.get_type(), ty);
        assert!(literal.get_name().to_bytes().is_empty());
        assert_eq!(literal.as_basic_value_enum().into_byte_value(), literal);
        assert_eq!(literal.as_any_value_enum().into_byte_value(), literal);
        assert_eq!(
            literal.get_zero_extended_constant(),
            (width <= 64).then(|| u64::MAX >> (64 - width))
        );
    }
    let ty = cx.byte_type(8).unwrap();
    let module = cx.create_module("byte");
    let b = cx.create_builder();
    let f = module.add_function("identity", ty.fn_type(&[ty.into()], false), None);
    let param = f.get_first_param().unwrap().into_byte_value();
    assert_eq!(param.get_zero_extended_constant(), None);
    b.position_at_end(cx.append_basic_block(f, "entry"));
    b.build_return(Some(&param)).unwrap();
    let g = module.add_global(ty, None, "literal");
    g.set_initializer(&ty.const_byte(0xa5));
    module.verify().unwrap();
    let ir = module.print_to_string();
    let buf = MemoryBuffer::create_from_memory_range_copy(ir.to_bytes(), "byte");
    let parsed = cx.create_module_from_ir(buf).unwrap();
    parsed.verify().unwrap();
    let parameter = parsed
        .get_function("identity")
        .unwrap()
        .get_first_param()
        .unwrap();
    assert!(parameter.is_byte_value());
    let literal = parsed
        .get_global("literal")
        .unwrap()
        .get_initializer()
        .unwrap()
        .into_byte_value();
    assert_eq!(literal.get_zero_extended_constant(), Some(0xa5));
}

#[test]
fn constant_aggregate_reads_check_kind_and_bounds() {
    let cx = Context::create();
    let zeroes = cx.i8_type().array_type(4).const_zero();
    assert!(!zeroes.is_const_string());
    assert_eq!(zeroes.as_const_string(), None);
    let bytes = cx.const_string(b"a\0b", false);
    assert_eq!(bytes.as_const_string(), Some(b"a\0b".as_slice()));
    let vector = cx.i32_type().vec_type(4).const_zero();
    assert_eq!(
        vector
            .get_element_as_constant(0)
            .unwrap()
            .into_int_value()
            .get_zero_extended_constant(),
        Some(0)
    );
    assert!(vector.get_element_as_constant(4).is_none());
}

#[test]
fn debug_records_do_not_change_the_instruction_sequence() {
    use verum_llvm::debug_info::{
        AsDIScope, DIFlags, DIFlagsConstants, DWARFEmissionKind, DWARFSourceLanguage, DbgRecord,
    };
    use verum_llvm::module::FlagBehavior;
    let cx = Context::create();
    let module = cx.create_module("debug");
    module.add_basic_value_flag(
        "Debug Info Version",
        FlagBehavior::Warning,
        cx.i32_type().const_int(3, false),
    );
    let (db, unit) = module.create_debug_info_builder(
        true,
        DWARFSourceLanguage::C,
        "sample.c",
        ".",
        "verum-llvm-test",
        false,
        "",
        0,
        "",
        DWARFEmissionKind::Full,
        0,
        false,
        false,
        "",
        "",
    );
    let file = unit.get_file();
    let flags = DIFlags::ZERO;
    let int = db.create_basic_type("int", 32, 0x05, flags).unwrap();
    let subroutine = db.create_subroutine_type(file, None, &[], flags);
    let sp = db.create_function(
        unit.as_debug_info_scope(),
        "example",
        None,
        file,
        1,
        subroutine,
        false,
        true,
        1,
        flags,
        false,
    );
    let function = module.add_function("example", cx.void_type().fn_type(&[], false), None);
    function.set_subprogram(sp);
    let scope = sp.as_debug_info_scope();
    let loc = db.create_debug_location(&cx, 2, 1, scope, None);
    let local = db.create_auto_variable(scope, "counter", file, 2, int.as_type(), true, flags, 32);
    let b = cx.create_builder();
    let block = cx.append_basic_block(function, "entry");
    b.position_at_end(block);
    let addr = b.build_alloca(cx.i32_type(), "counter.addr").unwrap();
    let declare: DbgRecord<'_> = db.insert_declare_at_end(addr, local, None, loc, block);
    let ret = b.build_return(None).unwrap();
    let value: DbgRecord<'_> =
        db.insert_dbg_value_before(cx.i32_type().const_zero().into(), local, None, loc, ret);
    assert_ne!(declare.as_mut_ptr(), value.as_mut_ptr());
    drop(db);
    assert_eq!(block.get_instructions().count(), 2);
    module.verify().unwrap();
    let ir = module.print_to_string();
    assert!(ir.to_str().unwrap().contains("#dbg_declare"));
    assert!(ir.to_str().unwrap().contains("#dbg_value"));
}

#[test]
fn invalid_ir_and_paths_return_owned_diagnostics() {
    let cx = Context::create();
    let module = cx.create_module("diagnostics");
    let function = module.add_function("unterminated", cx.void_type().fn_type(&[], false), None);
    let entry = cx.append_basic_block(function, "entry");
    let err = module.verify().unwrap_err();
    assert!(err.to_string().contains("terminator"), "{err}");
    let builder = cx.create_builder();
    builder.position_at_end(entry);
    builder.build_return(None).unwrap();
    module.verify().unwrap();

    let invalid = std::env::current_exe().unwrap().join("missing.ll");
    assert!(MemoryBuffer::create_from_file(&invalid).is_err());
    assert!(module.print_to_file(&invalid).is_err());
    let nul = std::env::current_exe().unwrap().join("bad\0name");
    assert!(
        MemoryBuffer::create_from_file(&nul)
            .unwrap_err()
            .to_string()
            .contains("NUL")
    );
    assert!(
        module
            .print_to_file(&nul)
            .unwrap_err()
            .to_string()
            .contains("NUL")
    );
    assert!(!module.write_bitcode_to_path(&nul));

    use verum_llvm::targets::{Target, TargetTriple};
    let err = Target::from_triple(&TargetTriple::create("invalid-target-triple")).unwrap_err();
    assert!(!err.to_bytes().is_empty());
}

#[cfg(feature = "target-x86")]
fn x86_machine() -> (
    verum_llvm::targets::TargetTriple,
    verum_llvm::targets::TargetMachine,
) {
    use verum_llvm::OptimizationLevel;
    use verum_llvm::targets::{CodeModel, RelocMode, Target, TargetTriple};

    Target::initialize_x86(&Default::default());
    let triple = TargetTriple::create("x86_64-unknown-linux-gnu");
    let machine = Target::from_triple(&triple)
        .unwrap()
        .create_target_machine(
            &triple,
            "generic",
            "",
            OptimizationLevel::None,
            RelocMode::Default,
            CodeModel::Default,
        )
        .unwrap();
    (triple, machine)
}

#[cfg(feature = "target-x86")]
#[test]
fn pass_errors_are_owned_and_nul_never_runs_a_valid_prefix() {
    use verum_llvm::module::Linkage;
    use verum_llvm::passes::PassBuilderOptions;

    let (triple, machine) = x86_machine();
    let diagnostic = {
        let cx = Context::create();
        let module = cx.create_module("pipeline");
        module.set_triple(&triple);
        module.set_data_layout(&machine.get_target_data().get_data_layout());
        let function = module.add_function(
            "unused",
            cx.void_type().fn_type(&[], false),
            Some(Linkage::Internal),
        );
        let builder = cx.create_builder();
        builder.position_at_end(cx.append_basic_block(function, "entry"));
        builder.build_return(None).unwrap();
        drop(builder);
        module.verify().unwrap();

        for input in ["globaldce\0bad-pass", "globaldce\0"] {
            let error = module
                .run_passes(input, &machine, PassBuilderOptions::create())
                .unwrap_err();
            assert!(error.to_string().contains("NUL at byte 9"), "{error}");
            assert!(module.get_function("unused").is_some());
        }
        let error = module
            .run_passes("verum-unknown-pass", &machine, PassBuilderOptions::create())
            .unwrap_err();
        assert!(module.get_function("unused").is_some());
        module
            .run_passes("globaldce", &machine, PassBuilderOptions::create())
            .unwrap();
        assert!(module.get_function("unused").is_none());
        module.verify().unwrap();
        error
    };
    // The next pass has run and the module and context are gone.
    assert!(
        diagnostic.to_string().contains("verum-unknown-pass"),
        "{diagnostic}"
    );
}

#[cfg(feature = "target-x86")]
#[test]
fn emit_real_memory_buffer_and_reject_invalid_output_path() {
    use verum_llvm::targets::FileType;

    let (triple, machine) = x86_machine();
    let cx = Context::create();
    let module = cx.create_module("emission");
    module.set_triple(&triple);
    module.set_data_layout(&machine.get_target_data().get_data_layout());
    let function = module.add_function("emit", cx.void_type().fn_type(&[], false), None);
    let builder = cx.create_builder();
    builder.position_at_end(cx.append_basic_block(function, "entry"));
    builder.build_return(None).unwrap();
    module.verify().unwrap();

    let invalid = std::env::current_exe().unwrap().join("missing.o");
    let err = machine
        .write_to_file(&module, FileType::Object, &invalid)
        .unwrap_err();
    assert!(!err.to_bytes().is_empty());
    let object = machine
        .write_to_memory_buffer(&module, FileType::Object)
        .unwrap();
    assert!(object.as_slice().starts_with(b"\x7fELF"));
}

#[test]
fn engine_consumes_the_original_module_and_rejects_duplicate_ownership() {
    use verum_llvm::OptimizationLevel;
    use verum_llvm::execution_engine::{ExecutionEngine, RemoveModuleError};

    ExecutionEngine::link_in_mc_jit();
    let cx = Context::create();
    let image = cx.create_module("owner");
    let raw = image.as_mut_ptr();
    let signature = cx.i64_type().fn_type(&[], false);
    let import = image.add_function("host_import", signature, None);
    let entry = image.add_function("answer", signature, None);
    let builder = cx.create_builder();
    builder.position_at_end(cx.append_basic_block(entry, "entry"));
    builder
        .build_return(Some(&cx.i64_type().const_int(42, false)))
        .unwrap();
    let engine = image
        .create_jit_execution_engine(OptimizationLevel::None)
        .unwrap();
    assert_eq!(engine.module().as_mut_ptr(), raw);
    assert_eq!(engine.module().get_function("host_import"), Some(import));
    assert_eq!(engine.module().get_function("answer"), Some(entry));
    assert!(engine.add_module(engine.module()).is_err());
    assert_eq!(
        engine.remove_module(engine.module()),
        Err(RemoveModuleError::InitialModule)
    );

    let other = cx
        .create_module("owner2")
        .create_jit_execution_engine(OptimizationLevel::None)
        .unwrap();
    let additional = cx.create_module("attached");
    let second_raw = additional.as_mut_ptr();
    let body = additional.add_function("incomplete", cx.void_type().fn_type(&[], false), None);
    let block = cx.append_basic_block(body, "entry");
    assert!(
        engine
            .add_module(&additional)
            .unwrap_err()
            .to_string()
            .contains("terminator")
    );
    assert_eq!(
        engine.remove_module(&additional),
        Err(RemoveModuleError::ModuleNotOwned)
    );
    builder.position_at_end(block);
    builder.build_return(None).unwrap();
    engine.add_module(&additional).unwrap();
    assert!(other.add_module(&additional).is_err());
    assert!(engine.add_module(&additional).is_err());
    assert_eq!(
        other.remove_module(&additional),
        Err(RemoveModuleError::IncorrectModuleOwner)
    );
    engine.clone().remove_module(&additional).unwrap();
    assert_eq!(additional.as_mut_ptr(), second_raw);
    assert_eq!(
        engine.remove_module(&additional),
        Err(RemoveModuleError::ModuleNotOwned)
    );
    other.add_module(&additional).unwrap();
    drop(other);
    additional.verify().unwrap();
    drop(additional);

    // SAFETY: answer is a verified, argument-free function returning i64.
    let answer = unsafe { engine.get_function::<unsafe extern "C" fn() -> u64>("answer") }.unwrap();
    let alias = engine.clone();
    drop(engine);
    assert_eq!(alias.module().as_mut_ptr(), raw);
    drop(alias);
    // SAFETY: the typed function retains the engine after both handles drop.
    assert_eq!(unsafe { answer.call() }, 42);
}

#[test]
fn engine_failures_before_and_after_the_native_transfer_are_distinct() {
    use verum_llvm::OptimizationLevel;
    use verum_llvm::execution_engine::ExecutionEngine;
    use verum_llvm::targets::TargetTriple;

    ExecutionEngine::link_in_mc_jit();
    let cx = Context::create();
    let broken = cx.create_module("unverified");
    let function = broken.add_function("bad", cx.void_type().fn_type(&[], false), None);
    cx.append_basic_block(function, "empty");
    let error = broken
        .create_jit_execution_engine(OptimizationLevel::None)
        .unwrap_err();
    assert!(error.to_string().contains("terminator"), "{error}");

    for _ in 0..3 {
        let unsupported = cx.create_module("unsupported");
        unsupported.set_triple(&TargetTriple::create("verum_unknown_arch-unknown-none"));
        unsupported.verify().unwrap();
        let error = unsupported
            .create_jit_execution_engine(OptimizationLevel::None)
            .unwrap_err();
        assert!(error.to_string().contains("target"), "{error}");
    }
    let accepted = cx
        .create_module("valid")
        .create_jit_execution_engine(OptimizationLevel::None)
        .unwrap();
    accepted.module().verify().unwrap();
}

#[test]
fn mcjit_memory_manager_is_released_once_even_after_a_creation_error() {
    use std::cell::Cell;
    use std::rc::Rc;
    use verum_llvm::OptimizationLevel;
    use verum_llvm::execution_engine::ExecutionEngine;
    use verum_llvm::memory_manager::McjitMemoryManager;
    use verum_llvm::targets::{CodeModel, TargetTriple};

    #[derive(Debug)]
    struct EmptyImage(Rc<Cell<usize>>);
    impl McjitMemoryManager for EmptyImage {
        fn allocate_code_section(&mut self, _: usize, _: u32, _: u32, _: &str) -> *mut u8 {
            std::ptr::null_mut()
        }
        fn allocate_data_section(&mut self, _: usize, _: u32, _: u32, _: &str, _: bool) -> *mut u8 {
            std::ptr::null_mut()
        }
        fn finalize_memory(&mut self) -> Result<(), String> {
            Ok(())
        }
        fn destroy(&mut self) {
            self.0.set(self.0.get() + 1);
        }
    }
    ExecutionEngine::link_in_mc_jit();
    let cx = Context::create();
    for valid in [true, false] {
        let destroyed = Rc::new(Cell::new(0));
        let module = cx.create_module("manager");
        if !valid {
            module.set_triple(&TargetTriple::create("verum_unknown_arch-unknown-none"));
        }
        // The image has no code or data to allocate. Exercise only creation and teardown.
        let result = module.create_mcjit_execution_engine_with_memory_manager(
            EmptyImage(destroyed.clone()),
            OptimizationLevel::None,
            CodeModel::Default,
            false,
            false,
        );
        if valid {
            let engine = result.unwrap();
            let alias = engine.clone();
            drop(engine);
            assert_eq!(destroyed.get(), 0);
            drop(alias);
        } else {
            assert!(result.is_err());
        }
        assert_eq!(destroyed.get(), 1);
    }
}

#[test]
fn automatic_and_interpreted_engines_share_the_same_ownership_contract() {
    use verum_llvm::execution_engine::ExecutionEngine;
    ExecutionEngine::link_in_mc_jit();
    ExecutionEngine::link_in_interpreter();
    let cx = Context::create();
    for interpreted in [true, false] {
        let module = cx.create_module("initial");
        let raw = module.as_mut_ptr();
        let engine = if interpreted {
            module.create_interpreter_execution_engine()
        } else {
            module.create_execution_engine()
        }
        .unwrap();
        assert_eq!(engine.module().as_mut_ptr(), raw);
        assert!(engine.add_module(engine.module()).is_err());
        drop(engine.clone());
        engine.module().verify().unwrap();
    }
}
