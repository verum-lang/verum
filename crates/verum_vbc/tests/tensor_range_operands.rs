//! A registry range is one CPU storage result and four input registers.
use verum_common::{List, layout::MAX_ALLOCATION_SIZE};
use verum_vbc::{
    bytecode::decode_instruction,
    encoding::decode_tensor_range_operands,
    instruction::{Opcode, Reg, TensorSubOpcode},
    interpreter::tensor::{DType, tensor_arange, tensor_linspace},
};

#[test]
fn ranges_validate_the_fifth_register_and_stop_at_the_envelope() {
    let packet = [9, 0x81, 1, 0, 0x80, 128, 15, 0xbf, 255];
    let mut cursor = 1;
    assert_eq!(
        decode_tensor_range_operands(&packet, &mut cursor).unwrap(),
        [Reg(257), Reg(0), Reg(128), Reg(15), Reg(Reg::MAX)]
    );
    assert_eq!(cursor, packet.len());
    for op in [TensorSubOpcode::Arange, TensorSubOpcode::Linspace] {
        for payload in [
            &[0, 1, 2, 3][..],
            &[0, 1, 2, 3, 0x80],
            &[0, 1, 2, 3, 0x80, 1],
            &[0, 1, 2, 3, 0xc0, 0],
            &[0, 1, 2, 3, 4, 5],
        ] {
            let mut wire = List::from_iter([
                Opcode::TensorExtended.to_byte(),
                op.to_byte(),
                payload.len() as u8,
            ]);
            wire.extend_from_slice(payload);
            wire.extend_from_slice(&[Opcode::Ret.to_byte(), 0]);
            assert!(decode_instruction(&wire, &mut 0).is_err(), "{wire:?}");
        }
    }
}

#[test]
fn range_extents_are_checked_before_integer_conversion_or_allocation() {
    let one = tensor_linspace(f64::MAX, -f64::MAX, 1, DType::F64).unwrap();
    assert_eq!(one.get_element_f64(0), Some(f64::MAX));
    for dtype in [DType::F32, DType::F64] {
        let too_many = MAX_ALLOCATION_SIZE / dtype.size() + 1;
        let descending = tensor_arange(1.75, -0.6, -0.5, dtype).unwrap();
        assert_eq!(descending.numel, 5);
        assert_eq!(descending.get_element_f64(4), Some(-0.25));
        assert!(tensor_arange(0.0, too_many as f64, 1.0, dtype).is_none());
        assert!(tensor_linspace(-1.0, 2.0, too_many, dtype).is_none());
        assert!(tensor_linspace(0.0, 1.0, usize::MAX, dtype).is_none());
        assert!(tensor_linspace(f64::MAX, -f64::MAX, 2, dtype).is_none());
        assert!(tensor_arange(-f64::MAX, f64::MAX, 1.0, dtype).is_none());
        assert!(tensor_arange(0.0, 1.0, f64::MIN_POSITIVE, dtype).is_none());
        assert!(tensor_arange(0.0, 1.0, -0.0, dtype).is_none());
        assert!(tensor_arange(1.0, 1.0, 1.0, dtype).is_none());
        assert!(tensor_arange(2.0, 1.0, 1.0, dtype).is_none());
        for invalid in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
            assert!(tensor_arange(invalid, 1.0, 1.0, dtype).is_none());
            assert!(tensor_arange(0.0, invalid, 1.0, dtype).is_none());
            assert!(tensor_arange(0.0, 1.0, invalid, dtype).is_none());
            assert!(tensor_linspace(invalid, 1.0, 1, dtype).is_none());
            assert!(tensor_linspace(0.0, invalid, 1, dtype).is_none());
        }
    }
}

#[cfg(feature = "codegen")]
#[test]
fn source_and_validated_wire_report_bad_inputs_at_the_range_constructor() {
    use std::sync::Arc;
    use verum_fast_parser::Parser;
    use verum_vbc::{
        Value,
        codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
        deserialize::deserialize_module_validated,
        interpreter::Interpreter,
        serialize::serialize_module,
    };
    let program = Parser::new(
        r#"
        fn sequence(start: Float, end: Float, step: Float, device: U16) -> Float {
            @vbc(TENSOR_GET_SCALAR, @vbc(TENSOR_ARANGE, start, end, step, device), 2)
        }
        fn points(start: Float, end: Float, count: USize, device: U16) -> Float {
            @vbc(TENSOR_GET_SCALAR, @vbc(TENSOR_LINSPACE, start, end, count, device), 0)
        }
    "#,
    )
    .parse_module()
    .unwrap();
    let mut generator = VbcCodegen::with_config(CodegenConfig::new("ranges"));
    generator.initialize();
    let units = [("ranges", &program)];
    generator.collect_owned_unit_declarations(&units).unwrap();
    generator.resolve_pending_imports();
    generator
        .compile_owned_unit_items(&units, ItemFailurePolicy::Strict)
        .unwrap();
    let source = generator.finalize_module().unwrap();
    let wire = deserialize_module_validated(&serialize_module(&source).unwrap()).unwrap();
    for image in [source, wire] {
        let image = Arc::new(image);
        let run = |name, args: [Value; 4]| {
            let id = image
                .find_function_by_name(&format!("ranges.{name}"))
                .unwrap();
            Interpreter::try_new_validated(image.clone())
                .unwrap()
                .execute_function_with_args(id, &args)
        };
        let f = Value::from_f64;
        let i = Value::from_i64;
        let cpu = i(0);
        assert_eq!(
            run("sequence", [f(1.75), f(-1.0), f(-0.5), cpu])
                .unwrap()
                .try_as_f64(),
            Some(0.75)
        );
        assert_eq!(
            run("sequence", [i(-2), i(2), i(1), cpu])
                .unwrap()
                .try_as_f64(),
            Some(0.0)
        );
        assert_eq!(
            run("points", [f(3.5), f(-4.0), i(1), cpu])
                .unwrap()
                .try_as_f64(),
            Some(3.5)
        );
        for (name, third, expected) in [
            ("sequence", f(0.0), "invalid tensor arange"),
            ("sequence", f(f64::NAN), "invalid tensor arange"),
            ("sequence", Value::from_bool(true), "invalid tensor arange"),
            ("points", i(0), "invalid tensor linspace"),
            ("points", i(-1), "invalid tensor linspace"),
            ("points", f(3.0), "invalid tensor linspace"),
        ] {
            let error = run(name, [f(0.0), f(2.0), third, cpu]).unwrap_err();
            assert!(error.to_string().contains(expected), "{error}");
        }
        for device in [i(1), i(0x1000), i(65536), Value::from_bool(false)] {
            for name in ["sequence", "points"] {
                let error = run(name, [f(0.0), f(4.0), i(1), device]).unwrap_err();
                assert!(
                    error
                        .to_string()
                        .contains("tensor scalar factory requires the CPU device"),
                    "{error}"
                );
            }
        }
    }
}
