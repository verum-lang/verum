//! The canonical sum returns a rank-zero tensor. Only the projection returns Float.
use verum_vbc::{
    bytecode::decode_instruction,
    encoding::{decode_tensor_reduction_operands, decode_tensor_scalar_operands},
    instruction::{Opcode, RETIRED_TENSOR_SUM_SUB_OP, Reg, TensorExtSubOpcode, TensorSubOpcode},
    intrinsics::{
        lookup_intrinsic,
        registry::{CodegenStrategy, tensor_carrier_sub_ops},
    },
};

#[test]
fn sum_is_selected_by_the_reduction_operand_and_the_old_wire_is_reserved() {
    assert!(lookup_intrinsic("SUM").is_none());
    assert!(lookup_intrinsic("tensor_sum").is_none());
    let all = lookup_intrinsic("TENSOR_REDUCE_ALL").unwrap().intrinsic;
    let scalar = lookup_intrinsic("TENSOR_GET_SCALAR").unwrap().intrinsic;
    assert!(matches!(all.strategy, CodegenStrategy::TensorExtendedOpcodeWithMode(TensorSubOpcode::ReduceFromArgs, 1)));
    assert!(matches!(scalar.strategy, CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::GetElementFromArgs)));
    assert_eq!((all.param_count, all.return_count), (2, 1));
    assert_eq!((scalar.param_count, scalar.return_count), (2, 1));

    assert_eq!(RETIRED_TENSOR_SUM_SUB_OP, 0x82);
    assert_eq!(TensorSubOpcode::from_byte(0x82), None);
    assert_eq!(TensorExtSubOpcode::from_byte(0x82), None);
    assert!(!tensor_carrier_sub_ops().contains(&0x82));
    assert_eq!(TensorSubOpcode::Tanh.to_byte(), 0x81);
    assert_eq!(TensorSubOpcode::FromArray.to_byte(), 0x83);
    let old = [Opcode::TensorExtended.to_byte(), 0x82, 2, 0, 1];
    let error = decode_instruction(&old, &mut 0).unwrap_err().to_string();
    assert!(error.contains("retired tensor SUM") && error.contains("TENSOR_REDUCE_ALL"), "{error}");
}

#[test]
fn tensor_results_require_exact_envelopes_and_canonical_registers() {
    let scalar = TensorSubOpcode::GetElementFromArgs.to_byte();
    let reduce = TensorSubOpcode::ReduceFromArgs.to_byte();
    // The interpreter passes a cursor into a function bounded by the envelope.
    let packet = [9, 9, 0x81, 1, 0x80, 128, 0xbf, 255];
    let mut cursor = 2;
    assert_eq!(decode_tensor_scalar_operands(&packet, &mut cursor).unwrap(), [Reg(257), Reg(128), Reg(Reg::MAX)]);
    assert_eq!(cursor, packet.len());
    let args = decode_tensor_reduction_operands(&[0x81, 1, 1, 0x80, 128, 0xbf, 255], &mut 0).unwrap();
    assert_eq!([args.dst, args.storage, args.operation], [Reg(257), Reg(128), Reg(Reg::MAX)]);
    assert!(args.axis.is_none() && !args.keep);
    for (opcode, payload) in [
        (scalar, &[][..]),
        (scalar, &[1, 0x80]),
        (scalar, &[1, 2, 3, 4]),
        (scalar, &[1, 0x80, 2, 3]),
        (scalar, &[1, 2, 0xc0, 0]),
        (reduce, &[1, 0, 2, 3]),
        (reduce, &[1, 1, 2, 3, 4]),
        (reduce, &[1, 2, 2, 3]),
        (reduce, &[1, 3, 2, 3]),
        (reduce, &[1, 1, 2, 0x80, 3]),
        (reduce, &[1, 1, 2, 0xff, 255]),
    ] {
        let mut wire = verum_common::List::from_iter([Opcode::TensorExtended.to_byte(), opcode, payload.len() as u8]);
        wire.extend_from_slice(payload);
        wire.push(Opcode::Ret.to_byte());
        wire.push(0);
        assert!(decode_instruction(wire.as_slice(), &mut 0).is_err(), "{wire:?}");
    }
}

#[cfg(feature = "codegen")]
#[test]
fn source_cannot_select_the_retired_sum_or_acquire_a_synthetic_alias() {
    use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
    let mut bootstrap = VbcCodegen::new();
    bootstrap.register_stdlib_intrinsics();
    assert!(!bootstrap.export_functions().contains_key("tensor_sum"));
    for call in ["@vbc(SUM, x)", r#"@intrinsic("SUM", x)"#] {
        let source = format!("fn probe(x: Int) -> Float {{ let scalar: Float = {call}; scalar }}");
        let ast = verum_fast_parser::Parser::new(&source).parse_module().unwrap();
        let mut config = CodegenConfig::new("retired_sum");
        config.strict_codegen = true;
        let error = VbcCodegen::with_config(config).compile_module(&ast).unwrap_err().to_string();
        assert!(error.contains("SUM") && error.contains("registry"), "{error}");
    }
}
