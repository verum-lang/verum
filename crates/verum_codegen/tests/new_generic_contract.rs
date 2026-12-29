//! Tier-1 LLVM lowering positive and negative contract tests for `Opcode::NewG` (T6748).

use verum_codegen::llvm::{context::FunctionContext, instruction::lower_instruction};
use verum_llvm::{context::Context, values::AnyValue};
use verum_vbc::{
    bytecode::{decode_instruction, encode_instruction},
    instruction::{Instruction, Reg},
    module::VbcModule,
    types::{FieldDescriptor, TypeDescriptor, TypeId, TypeKind, TypeParamDescriptor, TypeRef},
};

fn make_record(
    module: &mut VbcModule,
    id: TypeId,
    name: &str,
    type_params: usize,
    fields: usize,
) {
    let mut desc = TypeDescriptor {
        id,
        name: module.intern_string(name),
        kind: TypeKind::Record,
        ..Default::default()
    };
    for i in 0..type_params {
        desc.type_params.push(TypeParamDescriptor {
            name: module.intern_string(&format!("T{i}")),
            id: verum_vbc::types::TypeParamId(i as u16),
            ..Default::default()
        });
    }
    for i in 0..fields {
        desc.fields.push(FieldDescriptor {
            name: module.intern_string(&format!("f{i}")),
            type_ref: TypeRef::Concrete(TypeId::INT),
            offset: (i * 8) as u32,
            ..Default::default()
        });
    }
    module.types.push(desc);
}

#[test]
fn newg_llvm_lowering_uses_authoritative_field_layout_and_rejects_missing_or_mismatched_arity() {
    let mut vbc = VbcModule::new("newg_llvm".to_string());
    let marker_id = TypeId(TypeId::FIRST_USER);
    let triple_id = TypeId(TypeId::FIRST_USER + 1);
    make_record(&mut vbc, marker_id, "Marker", 0, 0);
    make_record(&mut vbc, triple_id, "Triple", 2, 3);

    let context = Context::create();
    let module = context.create_module("newg_llvm_test");
    let word = context.i64_type();
    let function = module.add_function("probe", word.fn_type(&[], false), None);
    let mut ctx = FunctionContext::with_vbc_module(&context, &module, &vbc, function, "probe");
    ctx.builder()
        .position_at_end(context.append_basic_block(function, "entry"));

    // Positive: 0-field marker (allocates 1 slot = 32 bytes total) and 3-field 2-arg record (48 bytes total).
    for (dst, tid, args) in [
        (Reg(0), marker_id, vec![]),
        (Reg(258), triple_id, vec![Reg(130), Reg(200)]),
    ] {
        let instr = Instruction::NewG {
            dst,
            type_id: tid.0,
            type_args: args,
        };
        let mut wire = Vec::new();
        encode_instruction(&instr, &mut wire);
        let mut offset = 0;
        let roundtrip = decode_instruction(&wire, &mut offset).unwrap();
        assert_eq!(offset, wire.len());
        lower_instruction(&mut ctx, &roundtrip).expect("valid NewG must lower to LLVM IR");
    }

    // Negative controls: undeclared type (no 8-field guess!), Text, and mismatched type-arg arities.
    for bad in [
        Instruction::NewG {
            dst: Reg(1),
            type_id: TypeId::FIRST_USER + 99,
            type_args: vec![],
        },
        Instruction::NewG {
            dst: Reg(1),
            type_id: TypeId::TEXT.0,
            type_args: vec![],
        },
        Instruction::NewG {
            dst: Reg(1),
            type_id: triple_id.0,
            type_args: vec![Reg(0)], // expects 2, got 1
        },
        Instruction::NewG {
            dst: Reg(1),
            type_id: marker_id.0,
            type_args: vec![Reg(0)], // expects 0, got 1
        },
    ] {
        assert!(
            lower_instruction(&mut ctx, &bad).is_err(),
            "LLVM lowering must fail closed on invalid NewG: {bad:?}"
        );
    }

    ctx.builder()
        .build_return(Some(&word.const_zero()))
        .unwrap();
    let ir = function.print_to_string().to_string();
    // 0-field marker stamps total header+1slot = 32; 3-field triple stamps 24 + 24 = 48.
    assert!(ir.contains("store i32 32"), "expected 32-byte header size for 0-field marker:\n{ir}");
    assert!(ir.contains("store i32 48"), "expected 48-byte header size for 3-field record:\n{ir}");
    module.verify().unwrap();
}
