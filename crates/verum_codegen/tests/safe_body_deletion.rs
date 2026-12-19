//! Regression tests for T5582 (M3A Win 2):
//! 1. `FunctionValue::delete_body` safely tears down multi-block functions with
//!    cross-block SSA uses, PHIs, loop back-edges, `Internal` linkage, and
//!    attached `DISubprogram` without use-list corruption.
//! 2. `cleanup_orphan_blocks_in_function` safely removes both dead chains with
//!    cross-block SSA uses (`dead1 -> dead2`) and dead cycles (`cyc1 <-> cyc2`).
//! 3. `VbcToLlvmLowering::replace_module` drops `DIBuilder` before dropping the
//!    old `Module`, preventing `DIBuilder` use-after-free during in-memory
//!    bitcode round-trips when `debug_info = true`.

use verum_codegen::llvm::verum_llvm::{
    context::Context,
    debug_info::{AsDIScope, DWARFEmissionKind, DWARFSourceLanguage},
    module::{Linkage, Module},
    IntPredicate,
};
use verum_codegen::llvm::{
    LoweringConfig, VbcToLlvmLowering, vbc_lowering::cleanup_orphan_blocks_in_function,
};
use verum_vbc::module::VbcModule;

#[test]
fn t5582_delete_body_handles_cross_block_ssa_loops_phis_and_subprogram() {
    let ctx = Context::create();
    let module = ctx.create_module("delete_body_test");
    let i64_ty = ctx.i64_type();
    let fn_ty = i64_ty.fn_type(&[i64_ty.into()], false);

    // Callee with internal linkage, loop back-edge, PHI, cross-block SSA uses,
    // and an attached DISubprogram.
    let callee = module.add_function("internal_loop", fn_ty, Some(Linkage::Internal));
    let (dibuilder, cu) = module.create_debug_info_builder(
        true,
        DWARFSourceLanguage::C,
        "test.vr",
        ".",
        "verum",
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
    let di_file = cu.get_file();
    let di_fn_ty = dibuilder.create_subroutine_type(di_file, None, &[], 0);
    let sp = dibuilder.create_function(
        di_file.as_debug_info_scope(),
        "internal_loop",
        None,
        di_file,
        1,
        di_fn_ty,
        true,
        true,
        1,
        0,
        false,
    );
    callee.set_subprogram(sp);

    let builder = ctx.create_builder();
    let entry = ctx.append_basic_block(callee, "entry");
    let loop_bb = ctx.append_basic_block(callee, "loop");
    let exit_bb = ctx.append_basic_block(callee, "exit");

    builder.position_at_end(entry);
    let n = callee.get_first_param().unwrap().into_int_value();
    let base = builder
        .build_int_add(n, i64_ty.const_int(1, false), "base")
        .unwrap();
    builder.build_unconditional_branch(loop_bb).unwrap();

    builder.position_at_end(loop_bb);
    let phi = builder.build_phi(i64_ty, "acc").unwrap();
    let next = builder.build_int_add(phi.as_basic_value().into_int_value(), base, "next").unwrap();
    phi.add_incoming(&[(&base, entry), (&next, loop_bb)]);
    let cond = builder
        .build_int_compare(IntPredicate::SLT, next, i64_ty.const_int(100, false), "cond")
        .unwrap();
    builder
        .build_conditional_branch(cond, loop_bb, exit_bb)
        .unwrap();

    builder.position_at_end(exit_bb);
    let final_v = builder.build_int_add(next, base, "final").unwrap();
    builder.build_return(Some(&final_v)).unwrap();

    // Caller referencing `callee` — must remain valid after `callee.delete_body()`.
    let caller = module.add_function("caller", fn_ty, None);
    let c_entry = ctx.append_basic_block(caller, "entry");
    builder.position_at_end(c_entry);
    let arg = caller.get_first_param().unwrap();
    let res = builder
        .build_call(callee, &[arg.into()], "call_res")
        .unwrap()
        .try_as_basic_value()
        .unwrap_basic();
    builder.build_return(Some(&res)).unwrap();

    dibuilder.finalize();
    module.verify().expect("initial module verifies");

    // Strip body -> valid bodyless External declaration, caller still valid.
    callee.delete_body();
    assert_eq!(callee.count_basic_blocks(), 0);
    assert_eq!(callee.get_linkage(), Linkage::External);
    module
        .verify()
        .expect("module verifies with bodyless external declaration");

    // Re-populate with a replacement body and verify + bitcode round-trip.
    let new_entry = ctx.append_basic_block(callee, "replacement");
    builder.position_at_end(new_entry);
    builder
        .build_return(Some(&i64_ty.const_int(42, false)))
        .unwrap();
    module
        .verify()
        .expect("module verifies after body replacement");

    let bc = module.write_bitcode_to_memory();
    let parsed = Module::parse_bitcode_from_buffer(&bc, &ctx).expect("bitcode round-trip");
    parsed
        .verify()
        .expect("round-tripped module verifies cleanly");
}

#[test]
fn t5582_cleanup_orphan_blocks_handles_dead_chains_and_dead_cycles() {
    let ctx = Context::create();
    let module = ctx.create_module("orphan_cleanup_test");
    let i64_ty = ctx.i64_type();
    let fn_ty = i64_ty.fn_type(&[i64_ty.into()], false);
    let f = module.add_function("with_orphans", fn_ty, None);
    let builder = ctx.create_builder();

    let entry = ctx.append_basic_block(f, "entry");
    let dead1 = ctx.append_basic_block(f, "dead1");
    let dead2 = ctx.append_basic_block(f, "dead2");
    let cyc1 = ctx.append_basic_block(f, "cyc1");
    let cyc2 = ctx.append_basic_block(f, "cyc2");

    // Reachable entry simply returns param.
    builder.position_at_end(entry);
    let p = f.get_first_param().unwrap().into_int_value();
    builder.build_return(Some(&p)).unwrap();

    // Dead chain: dead1 defines %x, branches to dead2 which uses %x.
    builder.position_at_end(dead1);
    let x = builder
        .build_int_add(p, i64_ty.const_int(7, false), "x")
        .unwrap();
    builder.build_unconditional_branch(dead2).unwrap();

    builder.position_at_end(dead2);
    let y = builder
        .build_int_mul(x, i64_ty.const_int(3, false), "y")
        .unwrap();
    builder.build_return(Some(&y)).unwrap();

    // Dead cycle: cyc1 <-> cyc2 with cross-block PHI & SSA uses.
    builder.position_at_end(cyc1);
    let phi1 = builder.build_phi(i64_ty, "c1").unwrap();
    let c1_next = builder
        .build_int_add(
            phi1.as_basic_value().into_int_value(),
            i64_ty.const_int(1, false),
            "c1_next",
        )
        .unwrap();
    builder.build_unconditional_branch(cyc2).unwrap();

    builder.position_at_end(cyc2);
    let c2_next = builder
        .build_int_add(c1_next, i64_ty.const_int(2, false), "c2_next")
        .unwrap();
    phi1.add_incoming(&[(&c2_next, cyc2)]);
    builder.build_unconditional_branch(cyc1).unwrap();

    let removed = cleanup_orphan_blocks_in_function(f, &builder);
    assert_eq!(removed, 4, "must remove both dead chain and dead cycle");
    assert_eq!(f.count_basic_blocks(), 1);
    module
        .verify()
        .expect("module verifies after orphan chain+cycle removal");

    let bc = module.write_bitcode_to_memory();
    let parsed = Module::parse_bitcode_from_buffer(&bc, &ctx).expect("bitcode round-trip");
    parsed.verify().expect("parsed bitcode verifies");
}

#[test]
fn t5582_replace_module_with_debug_info_roundtrips_without_dibuilder_uaf() {
    let ctx = Context::create();
    let vbc = VbcModule::new("debug_roundtrip".into());
    let mut cfg = LoweringConfig::debug("debug_roundtrip");
    cfg.debug_info = true;
    let mut lowering = VbcToLlvmLowering::new(&ctx, cfg);
    lowering.lower_module(&vbc).expect("lower empty module");
    lowering.finalize_debug_info();
    let bc = lowering.module().write_bitcode_to_memory();
    let fresh =
        Module::parse_bitcode_from_buffer(&bc, lowering.llvm_context()).expect("parse bitcode");
    lowering.replace_module(fresh);
    // Calling verify() (which invokes finalize_debug_info()) and dropping
    // `lowering` must not touch the freed old Module's DIBuilder.
    lowering.verify().expect("verify after replace_module");
}

#[test]
fn t5582_scoped_declare_functions_omits_unreachable_declarations() {
    use verum_vbc::instruction::{Instruction, Reg};
    use verum_vbc::module::{FunctionDescriptor, FunctionId, ParamDescriptor};
    use verum_vbc::types::{TypeId, TypeRef};

    let ctx = Context::create();
    let mut vbc = VbcModule::new("scoped_decls".into());

    let mut main_fn = FunctionDescriptor::new(vbc.intern_string("main"));
    main_fn.id = FunctionId(0);
    main_fn.return_type = TypeRef::Concrete(TypeId::INT);
    main_fn.instructions = Some(vec![
        Instruction::LoadI { dst: Reg(0), value: 0 },
        Instruction::Ret { value: Reg(0) },
    ]);
    vbc.functions.push(main_fn);

    // Two unreachable functions with identical spelling and differing arities.
    let mut dead_a = FunctionDescriptor::new(vbc.intern_string("dead_unused_helper"));
    dead_a.id = FunctionId(1);
    dead_a.return_type = TypeRef::Concrete(TypeId::INT);
    dead_a.instructions = Some(vec![
        Instruction::LoadI { dst: Reg(0), value: 1 },
        Instruction::Ret { value: Reg(0) },
    ]);
    vbc.functions.push(dead_a);

    let mut dead_b = FunctionDescriptor::new(vbc.intern_string("dead_unused_helper"));
    dead_b.id = FunctionId(2);
    dead_b.return_type = TypeRef::Concrete(TypeId::INT);
    dead_b.params = vec![ParamDescriptor {
        name: vbc.intern_string("x"),
        type_ref: TypeRef::Concrete(TypeId::INT),
        is_mut: false,
        default: None,
        type_name: verum_vbc::types::StringId::EMPTY,
    }]
    .into();
    dead_b.instructions = Some(vec![Instruction::Ret { value: Reg(0) }]);
    vbc.functions.push(dead_b);

    let cfg = LoweringConfig::release("scoped_decls");
    let mut lowering = VbcToLlvmLowering::new(&ctx, cfg);
    lowering.lower_module(&vbc).expect("lower program module");

    assert!(
        lowering.module().get_function("dead_unused_helper").is_none(),
        "unreachable function must not be declared in LLVM module for executable builds"
    );
    lowering.verify().expect("module verifies cleanly");
}
