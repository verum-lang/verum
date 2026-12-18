//! The scalar sampler in core.math.rag shares a VBC family with tensor allocation.
use verum_codegen::llvm::{context::FunctionContext, instruction::lower_instruction};
use verum_llvm::context::Context;
use verum_vbc::{
    bytecode::{decode_instruction, encode_instruction},
    instruction::{Instruction, SysSubOpcode, TensorSubOpcode},
};

fn sample(tensor: bool, operands: &[u8]) -> Instruction {
    if tensor {
        Instruction::TensorExtended {
            sub_op: TensorSubOpcode::RandomFloat01 as u8,
            operands: operands.to_vec(),
        }
    } else {
        Instruction::SysExtended {
            sub_op: SysSubOpcode::RandomFloat as u8,
            operands: operands.to_vec(),
        }
    }
}

#[test]
fn scalar_samples_use_one_float_call_and_an_exact_destination() {
    let context = Context::create();
    for tensor in [true, false] {
        let direct = sample(tensor, &[0x80, 129]);
        let mut wire = vec![];
        encode_instruction(&direct, &mut wire);
        let mut offset = 0;
        let decoded = decode_instruction(&wire, &mut offset).unwrap();
        assert_eq!(offset, wire.len());
        for instruction in [direct, decoded] {
            let module = context.create_module("scalar_sample");
            let float = context.f64_type();
            let function = module.add_function("draw", float.fn_type(&[], false), None);
            let mut ctx = FunctionContext::new(&context, &module, function, "draw");
            ctx.builder()
                .position_at_end(context.append_basic_block(function, "entry"));
            for bad in [&[][..], &[0x80], &[1, 2]] {
                assert!(lower_instruction(&mut ctx, &sample(tensor, bad)).is_err());
            }
            lower_instruction(&mut ctx, &instruction).unwrap();
            let result = ctx.get_register(129).unwrap();
            assert_eq!(result.get_type(), float.into());
            ctx.builder().build_return(Some(&result)).unwrap();
            module.verify().unwrap();
            let ir = module.print_to_string().to_string();
            assert_eq!(
                ir.matches("call double @verum_random_float()").count(),
                1,
                "{ir}"
            );
            assert!(module.get_function("verum_tensor_rand").is_none());
        }
    }
}

#[test]
fn tensor_rand_still_returns_a_tensor() {
    let context = Context::create();
    let module = context.create_module("tensor_sample");
    let word = context.i64_type();
    let function = module.add_function("draw", word.fn_type(&[], false), None);
    let mut ctx = FunctionContext::new(&context, &module, function, "draw");
    ctx.builder()
        .position_at_end(context.append_basic_block(function, "entry"));
    ctx.set_register(1, word.const_int(4, false).into());
    ctx.set_register(2, word.const_int(2, false).into());
    lower_instruction(
        &mut ctx,
        &Instruction::TensorExtended {
            sub_op: TensorSubOpcode::Rand as u8,
            operands: vec![0, 1, 2],
        },
    )
    .unwrap();
    let tensor = ctx.get_register(0).unwrap();
    ctx.builder().build_return(Some(&tensor)).unwrap();
    module.verify().unwrap();
    assert!(module.get_function("verum_tensor_rand").is_some());
    assert!(module.get_function("verum_random_float").is_none());
}

#[cfg(target_os = "macos")]
#[path = "support/source_image.rs"]
mod source_image;

#[cfg(target_os = "macos")]
#[test]
fn rag_sampler_returns_a_unit_interval_float_in_a_native_image() {
    use verum_fast_parser::Parser;
    use verum_vbc::codegen::VbcCodegen;
    let mut source = Parser::new(include_str!("../../../core/math/rag.vr"))
        .parse_module()
        .unwrap();
    source.items.retain(|item| {
        matches!(&item.kind,
        verum_ast::ItemKind::Function(decl) if decl.name.name.as_str() == "random_float")
    });
    assert_eq!(source.items.len(), 1);
    let main = Parser::new(
        r#"
        fn main() -> Int {
            let value = random_float();
            if value >= 0.0 && value < 1.0 { return 73; }
            1
        }
    "#,
    )
    .parse_module()
    .unwrap();
    source.items.extend(main.items);
    let program = VbcCodegen::new().compile_module(&source).unwrap();
    let bytes = verum_vbc::serialize::serialize_module(&program).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module(&bytes).unwrap();
    verum_vbc::validate::validate_module(&wire).unwrap();
    source_image::run_module(wire, |_| {});
}
