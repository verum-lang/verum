//! Reject known-invalid slot borrows before exposing the destination. Only
//! lower the negative examples. Never execute malformed input as native code.
use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering};
use verum_llvm::{context::Context, values::AnyValue};
use verum_vbc::{
    FunctionDescriptor, Instruction as I, Reg, TypeId, TypeRef, VbcModule,
    types::{TypeDescriptor, TypeKind, VariantDescriptor, VariantKind},
};

const OWNER: TypeId = TypeId(TypeId::FIRST_USER);

fn sum(tag: u32, field_count: u32) -> I {
    I::MakeVariantTyped {
        dst: Reg(0),
        type_id: OWNER.0,
        tag,
        field_count,
    }
}

fn check(producer: I, field: u32) -> Result<(), verum_common::Text> {
    let mut vbc = VbcModule::new("variant_projection".into());
    let mut owner = TypeDescriptor {
        id: OWNER,
        name: vbc.intern_string("Packet"),
        kind: TypeKind::Sum,
        ..Default::default()
    };
    owner.variants.push(VariantDescriptor {
        name: vbc.intern_string("Empty"),
        tag: 0,
        ..Default::default()
    });
    owner.variants.push(VariantDescriptor {
        name: vbc.intern_string("Single"),
        tag: 1,
        kind: VariantKind::Tuple,
        arity: 1,
        payload: Some(TypeRef::Concrete(TypeId::INT)),
        ..Default::default()
    });
    vbc.add_type(owner);
    let mut main = FunctionDescriptor::new(vbc.intern_string("main"));
    main.register_count = 4;
    main.return_type = TypeRef::Concrete(TypeId::INT);
    main.instructions = Some(
        [
            producer,
            I::Mov {
                dst: Reg(1),
                src: Reg(0),
            },
            // Reusing the producer register must not change the copied word.
            I::LoadI {
                dst: Reg(0),
                value: 73,
            },
            I::GetVariantDataRef {
                dst: Reg(1),
                variant: Reg(1),
                field,
            },
            I::ChkRef { ref_reg: Reg(1) },
            I::Deref {
                dst: Reg(2),
                ref_reg: Reg(1),
            },
            I::Ret { value: Reg(2) },
        ]
        .into(),
    );
    vbc.add_function(main);
    let context = Context::create();
    let config = LoweringConfig::debug("variant_projection").with_debug_info(false);
    let mut lowering = VbcToLlvmLowering::new(&context, config);
    lowering
        .lower_module(&vbc)
        .map_err(|e| verum_common::Text::from(e.to_string()))?;
    lowering.module().verify().unwrap();
    Ok(())
}

#[test]
fn either_constructor_can_lend_one_existing_slot() {
    check(sum(1, 1), 0).unwrap();
    check(
        I::MakeVariant {
            dst: Reg(0),
            tag: 1,
            field_count: 1,
        },
        0,
    )
    .unwrap();
}

#[test]
fn contradictory_local_slot_evidence_is_rejected_before_emission() {
    for (producer, field, expected) in [
        (sum(0, 0), 0, "tag 0 has only 0 fields"),
        (sum(1, 1), 1, "tag 1 has only 1 fields"),
        (sum(1, 2), 0, "MakeVariantTyped"),
        (sum(2, 1), 0, "MakeVariantTyped"),
        (
            I::MakeVariant {
                dst: Reg(0),
                tag: 1,
                field_count: 1,
            },
            1,
            "tag 1 has only 1 fields",
        ),
        (
            I::LoadI {
                dst: Reg(0),
                value: 37,
            },
            0,
            "literal",
        ),
        (I::LoadNil { dst: Reg(0) }, 0, "literal"),
    ] {
        let error = check(producer, field).unwrap_err();
        assert!(
            error.contains("GetVariantDataRef") && error.contains(expected),
            "{error}"
        );
    }
}

#[test]
fn parameter_null_edge_aborts_before_any_pointer_arithmetic() {
    use verum_codegen::llvm::{FunctionContext, instruction::lower_instruction};
    let context = Context::create();
    let module = context.create_module("borrow");
    let word = context.i64_type();
    let function = module.add_function("borrow", word.fn_type(&[word.into()], false), None);
    let vbc = VbcModule::new("borrow".into());
    let mut ctx = FunctionContext::with_vbc_module(&context, &module, &vbc, function, "borrow");
    ctx.builder()
        .position_at_end(context.append_basic_block(function, "entry"));
    ctx.set_register(0, function.get_nth_param(0).unwrap());
    lower_instruction(
        &mut ctx,
        &I::GetVariantDataRef {
            dst: Reg(1),
            variant: Reg(0),
            field: 0,
        },
    )
    .unwrap();
    let result = ctx.get_register(1).unwrap();
    ctx.builder().build_return(Some(&result)).unwrap();
    module.verify().unwrap();
    let ir = function.print_to_string().to_string_lossy().into_owned();
    let (entry, remainder) = ir.split_once("variant_slot_reject:").expect("reject block");
    let (reject, success) = remainder
        .split_once("variant_slot_project:")
        .expect("project block");
    assert!(
        entry.contains("icmp eq") && entry.contains("br i1") && !entry.contains("getelementptr"),
        "{ir}"
    );
    assert!(
        reject.contains("@verum_panic") && reject.contains("unreachable"),
        "{ir}"
    );
    assert!(success.contains("getelementptr inbounds"), "{ir}");
}

#[test]
fn impossible_payload_offset_is_rejected_at_the_lowering_boundary() {
    use verum_codegen::llvm::runtime::RuntimeLowering;
    let context = Context::create();
    let module = context.create_module("extent");
    let signature = context.void_type().fn_type(
        &[context.ptr_type(verum_llvm::AddressSpace::default()).into()],
        false,
    );
    let f = module.add_function("extent", signature, None);
    let builder = context.create_builder();
    builder.position_at_end(context.append_basic_block(f, "entry"));
    let owner = f.get_nth_param(0).unwrap().into_pointer_value();
    let runtime = RuntimeLowering::new(&context);
    let error = runtime
        .lower_get_variant_data_addr(&builder, owner, u32::MAX)
        .unwrap_err();
    assert!(error.to_string().contains("extent"), "{error}");
}
