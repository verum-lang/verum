//! Regression tests for T5577: propagating canonical `List` / `Result` / `Maybe`
//! register marks across archive-relocated nominal `TypeId`s, `Mov`, `Unpack`,
//! and `GetVariantData` with `dst == variant` register reuse.

use verum_codegen::llvm::{
    FunctionContext,
    instruction::lower_instruction,
    verum_llvm::{context::Context, values::AnyValue},
};
use verum_vbc::{
    Instruction, Reg, TypeId, TypeRef, VbcModule,
    instruction::RegRange,
    types::{StringId, TypeDescriptor, TypeKind, Visibility},
};

fn add_nominal_type(
    module: &mut VbcModule,
    id: TypeId,
    name: &str,
    origin: &str,
    kind: TypeKind,
) {
    let name_id = module.intern_string(name);
    let origin_id = module.intern_string(origin);
    let mut td = TypeDescriptor {
        id,
        name: name_id,
        kind,
        origin_module: Some(origin_id),
        ..TypeDescriptor::default()
    };
    if name == "List" {
        td.type_params.push(verum_vbc::types::TypeParamDescriptor {
            name: module.intern_string("T"),
            id: verum_vbc::types::TypeParamId(0),
            bounds: Vec::new().into(),
            type_bounds: Vec::new().into(),
            default: None,
            variance: verum_vbc::types::Variance::Invariant,
        });
    }
    module.add_type(td);
}

#[test]
fn t5577_in_place_get_variant_data_preserves_nominal_result_list_mark() {
    let context = Context::create();
    let llvm_mod = context.create_module("t5577_in_place");
    let mut vbc = VbcModule::new("t5577_in_place".into());

    // Archive-relocated nominal TypeIds (deliberately != TypeId::RESULT / TypeId::LIST).
    let nominal_result = TypeId(700);
    let nominal_list = TypeId(701);
    let nominal_err = TypeId(702);
    add_nominal_type(&mut vbc, nominal_result, "Result", "core.base.result", TypeKind::Sum);
    add_nominal_type(&mut vbc, nominal_list, "List", "core.collections.list", TypeKind::Record);
    add_nominal_type(&mut vbc, nominal_err, "DerError", "core.security.der", TypeKind::Record);

    let list_of_byte = TypeRef::Instantiated {
        base: nominal_list,
        args: vec![TypeRef::Concrete(TypeId::U8)],
    };
    let result_arms = vec![list_of_byte, TypeRef::Concrete(nominal_err)];

    let word = context.i64_type();
    let sig = context.void_type().fn_type(&[word.into()], false);
    let func = llvm_mod.add_function("parse_cert_probe", sig, None);
    let mut ctx = FunctionContext::with_vbc_module(&context, &llvm_mod, &vbc, func, "parse_cert_probe");
    ctx.builder()
        .position_at_end(context.append_basic_block(func, "entry"));

    let arg0 = func.get_nth_param(0).unwrap();
    ctx.set_register(5, arg0);
    ctx.set_result_arm_types(5, result_arms);
    ctx.set_variant_match_tag(5, 0);

    // Move r5 -> r6 and verify `variant_match_tag` survives `Mov`.
    lower_instruction(&mut ctx, &Instruction::Mov { dst: Reg(6), src: Reg(5) })
        .expect("Mov lowers");
    assert_eq!(ctx.get_variant_match_tag(6), Some(0));

    // In-place GetVariantData (dst == variant == r6) must NOT erase result_arm_types
    // or variant_match_tag before classifying the extracted `List<Byte>` payload.
    lower_instruction(
        &mut ctx,
        &Instruction::GetVariantData {
            dst: Reg(6),
            variant: Reg(6),
            field: 0,
        },
    )
    .expect("GetVariantData lowers");

    assert!(
        ctx.is_list_register(6),
        "in-place GetVariantData must mark archive-relocated List<Byte> payload as a list register"
    );

    // Borrowing `&raw_der` (`Ref`) must pass the heap List pointer through directly,
    // NEVER spilling into a `ref_prim` stack slot or setting `is_ref_param_register`.
    lower_instruction(&mut ctx, &Instruction::Ref { dst: Reg(7), src: Reg(6) })
        .expect("Ref on extracted List lowers");
    assert!(
        !ctx.is_ref_param_register(7),
        "Ref of extracted List<Byte> must not fabricate a ref_prim scalar slot"
    );
    let ir = llvm_mod.print_to_string().to_string();
    assert!(
        !ir.contains("ref_prim"),
        "Ref of extracted List<Byte> must not allocate ref_prim stack slot:\n{ir}"
    );
}

#[test]
fn t5577_tuple_payload_unpack_and_negative_fake_list_control() {
    let context = Context::create();
    let llvm_mod = context.create_module("t5577_tuple");
    let mut vbc = VbcModule::new("t5577_tuple".into());

    let nominal_list = TypeId(711);
    let fake_list = TypeId(712);
    let header_ty = TypeId(713);
    add_nominal_type(&mut vbc, nominal_list, "List", "core.collections.list", TypeKind::Record);
    add_nominal_type(&mut vbc, fake_list, "List", "app.custom", TypeKind::Record);
    add_nominal_type(&mut vbc, header_ty, "Header", "app.x509", TypeKind::Record);

    let tuple_arms = vec![
        TypeRef::Tuple(vec![
            TypeRef::Concrete(header_ty),
            TypeRef::Instantiated {
                base: nominal_list,
                args: vec![TypeRef::Concrete(TypeId::U8)],
            },
            TypeRef::Instantiated {
                base: fake_list,
                args: vec![TypeRef::Concrete(TypeId::U8)],
            },
        ]),
        TypeRef::Concrete(TypeId::INT),
    ];

    let word = context.i64_type();
    let sig = context.void_type().fn_type(&[word.into()], false);
    let func = llvm_mod.add_function("parse_tbs_probe", sig, None);
    let mut ctx = FunctionContext::with_vbc_module(&context, &llvm_mod, &vbc, func, "parse_tbs_probe");
    ctx.builder()
        .position_at_end(context.append_basic_block(func, "entry"));

    ctx.set_register(2, func.get_nth_param(0).unwrap());
    ctx.set_result_arm_types(2, tuple_arms);
    ctx.set_variant_match_tag(2, 0);

    // Extract tuple payload in-place (dst == variant == r2), then Unpack into r10..r12.
    lower_instruction(
        &mut ctx,
        &Instruction::GetVariantData {
            dst: Reg(2),
            variant: Reg(2),
            field: 0,
        },
    )
    .expect("GetVariantData tuple lowers");
    lower_instruction(
        &mut ctx,
        &Instruction::Unpack {
            dst_start: Reg(10),
            tuple: Reg(2),
            count: 3,
        },
    )
    .expect("Unpack tuple lowers");

    // Slot 1 is canonical `core.collections.list.List<Byte>`: MUST be marked list.
    assert!(
        ctx.is_list_register(11),
        "canonical List<Byte> unpacked from Result<(Header, List<Byte>, _), _> must be marked list"
    );
    // Negative control: slot 2 is `app.custom.List<Byte>` (non-stdlib): must NOT be marked list.
    assert!(
        !ctx.is_list_register(12),
        "unrelated user type named `List` must not be misclassified as canonical stdlib List"
    );
}

#[test]
fn t5577_cfg_proven_asvar_classifies_ok_list_and_preserves_t1441_err_arm() {
    use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering};
    use verum_vbc::{
        FunctionDescriptor, FunctionId,
        module::ParamDescriptor,
    };

    let mut vbc = VbcModule::new("t5577_asvar_cfg".into());
    let nominal_result = TypeId(720);
    let nominal_list = TypeId(721);
    let nominal_err = TypeId(722);
    add_nominal_type(&mut vbc, nominal_result, "Result", "core.base.result", TypeKind::Sum);
    add_nominal_type(&mut vbc, nominal_list, "List", "core.collections.list", TypeKind::Record);
    add_nominal_type(&mut vbc, nominal_err, "DerError", "core.security.der", TypeKind::Record);

    let list_of_byte = TypeRef::Instantiated {
        base: nominal_list,
        args: vec![TypeRef::Concrete(TypeId::U8)],
    };
    let result_of_list = TypeRef::Instantiated {
        base: nominal_result,
        args: vec![list_of_byte, TypeRef::Concrete(nominal_err)],
    };

    // Function 0: take_bytes() -> Result<List<Byte>, DerError>
    let mut take_bytes = FunctionDescriptor::new(vbc.intern_string("take_bytes"));
    take_bytes.id = FunctionId(0);
    take_bytes.visibility = Visibility::Public;
    take_bytes.register_count = 4;
    take_bytes.return_type = result_of_list.clone();
    take_bytes.instructions = Some(vec![
        Instruction::LoadI { dst: Reg(0), value: 0 },
        Instruction::Ret { value: Reg(0) },
    ]);
    vbc.add_function(take_bytes);

    // Function 1: consume_bytes(&List<Byte>) -> Int
    let mut consume_bytes = FunctionDescriptor::new(vbc.intern_string("consume_bytes"));
    consume_bytes.id = FunctionId(1);
    consume_bytes.visibility = Visibility::Public;
    consume_bytes.register_count = 4;
    consume_bytes.params = vec![ParamDescriptor {
        name: vbc.intern_string("bytes"),
        type_ref: TypeRef::Instantiated {
            base: nominal_list,
            args: vec![TypeRef::Concrete(TypeId::U8)],
        },
        is_mut: false,
        default: None,
        type_name: StringId::EMPTY,
    }]
    .into();
    consume_bytes.return_type = TypeRef::Concrete(TypeId::INT);
    consume_bytes.instructions = Some(vec![
        Instruction::LoadI { dst: Reg(1), value: 73 },
        Instruction::Ret { value: Reg(1) },
    ]);
    vbc.add_function(consume_bytes);

    // Function 2: caller() mirrors `let bytes = take_bytes()?; consume_bytes(&bytes)`
    // CFG:
    //   0: Call r1 = take_bytes()
    //   1: IsVar r2 = (r1 is tag 0)
    //   2: JmpIf r2 -> pc 5 (ok arm)
    //   3: AsVar r3 = r1 (tag 0 — Err arm! Must NOT be classified as List, pinning T1441)
    //   4: Ret r3
    //   5: AsVar r1 = r1 (tag 0 — Ok arm, in-place dst == value! MUST be classified as List)
    //   6: Ref r4 = &r1 (must pass heap List directly, NO ref_prim)
    //   7: Call r5 = consume_bytes(r4)
    //   8: Ret r5
    let mut caller = FunctionDescriptor::new(vbc.intern_string("caller_ok_try"));
    caller.id = FunctionId(2);
    caller.visibility = Visibility::Public;
    caller.register_count = 8;
    caller.return_type = TypeRef::Concrete(TypeId::INT);
    caller.instructions = Some(vec![
        Instruction::Call { dst: Reg(1), func_id: 0, args: RegRange::new(Reg(0), 0) },
        Instruction::IsVar { dst: Reg(2), value: Reg(1), tag: 0 },
        Instruction::JmpIf { cond: Reg(2), offset: 3 },
        Instruction::AsVar { dst: Reg(3), value: Reg(1), tag: 0 },
        Instruction::Ret { value: Reg(3) },
        Instruction::AsVar { dst: Reg(1), value: Reg(1), tag: 0 },
        Instruction::Ref { dst: Reg(4), src: Reg(1) },
        Instruction::Call { dst: Reg(5), func_id: 1, args: RegRange::new(Reg(4), 1) },
        Instruction::Ret { value: Reg(5) },
    ]);
    vbc.add_function(caller);

    let context = Context::create();
    let mut lowering = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("t5577_asvar_cfg").with_debug_info(false),
    );
    lowering
        .lower_module(&vbc)
        .expect("CFG-proven Ok AsVar must propagate List<Byte> across Ref -> &List<Byte>");
    let caller_ir = lowering
        .module()
        .get_function("caller_ok_try")
        .expect("caller_ok_try")
        .print_to_string()
        .to_string();
    assert!(
        !caller_ir.contains("ref_prim"),
        "Ok-proven AsVar List<Byte> borrowed via Ref must not spill to ref_prim:\n{caller_ir}"
    );
}

#[test]
fn t5577_asvar_in_merged_block_refuses_unproven_list_borrow() {
    use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering};
    use verum_vbc::{
        FunctionDescriptor, FunctionId,
        module::ParamDescriptor,
    };

    let mut vbc = VbcModule::new("t5577_asvar_merged".into());
    let nominal_result = TypeId(730);
    let nominal_list = TypeId(731);
    let nominal_err = TypeId(732);
    add_nominal_type(&mut vbc, nominal_result, "Result", "core.base.result", TypeKind::Sum);
    add_nominal_type(&mut vbc, nominal_list, "List", "core.collections.list", TypeKind::Record);
    add_nominal_type(&mut vbc, nominal_err, "DerError", "core.security.der", TypeKind::Record);

    let list_of_byte = TypeRef::Instantiated {
        base: nominal_list,
        args: vec![TypeRef::Concrete(TypeId::U8)],
    };
    let result_of_list = TypeRef::Instantiated {
        base: nominal_result,
        args: vec![list_of_byte, TypeRef::Concrete(nominal_err)],
    };

    let mut take_bytes = FunctionDescriptor::new(vbc.intern_string("take_bytes"));
    take_bytes.id = FunctionId(0);
    take_bytes.visibility = Visibility::Public;
    take_bytes.register_count = 4;
    take_bytes.return_type = result_of_list;
    take_bytes.instructions = Some(vec![
        Instruction::LoadI { dst: Reg(0), value: 0 },
        Instruction::Ret { value: Reg(0) },
    ]);
    vbc.add_function(take_bytes);

    let mut consume_bytes = FunctionDescriptor::new(vbc.intern_string("consume_bytes"));
    consume_bytes.id = FunctionId(1);
    consume_bytes.visibility = Visibility::Public;
    consume_bytes.register_count = 4;
    consume_bytes.params = vec![ParamDescriptor {
        name: vbc.intern_string("bytes"),
        type_ref: TypeRef::Instantiated {
            base: nominal_list,
            args: vec![TypeRef::Concrete(TypeId::U8)],
        },
        is_mut: false,
        default: None,
        type_name: StringId::EMPTY,
    }]
    .into();
    consume_bytes.return_type = TypeRef::Concrete(TypeId::INT);
    consume_bytes.instructions = Some(vec![
        Instruction::LoadI { dst: Reg(1), value: 0 },
        Instruction::Ret { value: Reg(1) },
    ]);
    vbc.add_function(consume_bytes);

    // Negative control: Ok and Err both converge at pc 4 before AsVar,
    // so proven_variant_tag_at(4) MUST be None (refusing to fabricate a List mark).
    let mut merged = FunctionDescriptor::new(vbc.intern_string("caller_merged"));
    merged.id = FunctionId(2);
    merged.visibility = Visibility::Public;
    merged.register_count = 8;
    merged.return_type = TypeRef::Concrete(TypeId::INT);
    merged.instructions = Some(vec![
        Instruction::Call { dst: Reg(1), func_id: 0, args: RegRange::new(Reg(0), 0) },
        Instruction::IsVar { dst: Reg(2), value: Reg(1), tag: 0 },
        Instruction::JmpIf { cond: Reg(2), offset: 2 },
        Instruction::Nop,
        Instruction::AsVar { dst: Reg(3), value: Reg(1), tag: 0 },
        Instruction::Ref { dst: Reg(4), src: Reg(3) },
        Instruction::Call { dst: Reg(5), func_id: 1, args: RegRange::new(Reg(4), 1) },
        Instruction::Ret { value: Reg(5) },
    ]);
    vbc.add_function(merged);

    let context = Context::create();
    let mut lowering = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("t5577_asvar_merged").with_debug_info(false),
    );
    assert!(
        lowering.lower_module(&vbc).is_err(),
        "merged Ok/Err block must not falsely prove Ok tag and mark unproven AsVar as List<Byte>"
    );
}
