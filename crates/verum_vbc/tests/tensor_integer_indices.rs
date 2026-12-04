#![cfg(feature = "codegen")]

use std::sync::Arc;
use verum_fast_parser::Parser;
use verum_vbc::{
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    deserialize::deserialize_module_validated,
    interpreter::Interpreter,
    serialize::serialize_module,
};

#[test]
fn selected_integer_storage_follows_moves_and_expires_on_overwrite() {
    use verum_vbc::{
        array_storage::{ArrayResultFact, ArrayResultFacts},
        instruction::{Instruction, Reg, TensorSubOpcode},
    };

    let mut facts = ArrayResultFacts::default();
    facts.observe(&Instruction::TensorExtended {
        sub_op: TensorSubOpcode::TensorFromSliceUsize.to_byte(),
        operands: vec![2, 1],
    });
    facts.observe(&Instruction::Mov { dst: Reg(3), src: Reg(2) });
    assert_eq!(facts.get(Reg(3)), Some(ArrayResultFact::IndexTensor));
    facts.observe(&Instruction::LoadUnit { dst: Reg(3) });
    assert_eq!(facts.get(Reg(3)), None);
    facts.clear();
    assert_eq!(facts.get(Reg(2)), None);
}

#[test]
fn selection_requires_two_integer_storage_producers() {
    use verum_vbc::{
        array_storage::{ArrayResultFact, ArrayResultFacts},
        instruction::{Instruction, Reg, TensorSubOpcode},
    };

    let mut facts = ArrayResultFacts::default();
    for dst in [2, 3] {
        facts.observe(&Instruction::TensorExtended {
            sub_op: TensorSubOpcode::TensorFromSliceUsize.to_byte(),
            operands: vec![dst, 1],
        });
    }
    for (left, right, expected) in [(2, 3, true), (2, 1, false), (1, 3, false)] {
        facts.observe(&Instruction::TensorExtended {
            sub_op: TensorSubOpcode::Where.to_byte(),
            operands: vec![4, 0, left, right],
        });
        assert_eq!(facts.get(Reg(4)), expected.then_some(ArrayResultFact::IndexTensor));
    }
    assert!(!facts.observe(&Instruction::TensorExtended {
        sub_op: TensorSubOpcode::Where.to_byte(),
        operands: vec![4, 0, 2, 3, 5],
    }));
    assert_eq!(facts.get(Reg(2)), None);
}

#[test]
fn index_vector_preserves_integral_bits_and_rejects_invalid_reads() {
    let program = Parser::new(
        r#"
        fn take(xs: &[USize], position: USize) -> USize {
            @vbc(TENSOR_INDEX_VALUE, @vbc(TENSOR_FROM_SLICE_USIZE, xs), position)
        }
        fn precise() -> Int {
            let values: [USize; 4] = [3, 9007199254740992, 9007199254740993, ~0 as USize];
            let tail = &values[1..4];
            if take(tail, 0) == 9007199254740992 && take(tail, 1) == 9007199254740993 &&
                take(tail, 2) == ~0 as USize { 1 } else { 0 }
        }
        fn selected() -> USize {
            let values = @vbc(TENSOR_ARANGE, -1.0, 3.0, 1.0, 1);
            @vbc(TENSOR_INDEX_VALUE, @vbc(TENSOR_ARGMAX, values, -1), 0)
        }
        fn wrong_dtype() -> USize {
            @vbc(TENSOR_INDEX_VALUE, @vbc(TENSOR_ARANGE, 0.0, 3.0, 1.0, 1), 0)
        }
        fn outside() -> USize {
            let values: [USize; 2] = [2, 5];
            take(&values[..], 2)
        }
        fn empty_window() -> USize {
            let values: [USize; 2] = [2, 5];
            take(&values[1..1], 0)
        }
    "#,
    )
    .parse_module()
    .unwrap();
    let mut generator = VbcCodegen::with_config(CodegenConfig::new("indices"));
    generator.initialize();
    let units = [("indices", &program)];
    generator.collect_owned_unit_declarations(&units).unwrap();
    generator.resolve_pending_imports();
    generator
        .compile_owned_unit_items(&units, ItemFailurePolicy::Strict)
        .unwrap();
    let source = generator.finalize_module().unwrap();
    let wire = deserialize_module_validated(&serialize_module(&source).unwrap()).unwrap();

    for image in [source, wire] {
        let image = Arc::new(image);
        for (name, expected) in [
            ("precise", Some(1)),
            ("selected", Some(3)),
            ("wrong_dtype", None),
            ("outside", None),
            ("empty_window", None),
        ] {
            let id = image
                .find_function_by_name(&format!("indices.{name}"))
                .unwrap();
            let mut interpreter = Interpreter::try_new_validated(image.clone()).unwrap();
            let result = interpreter.execute_function(id);
            if let Some(expected) = expected {
                assert_eq!(result.unwrap().try_as_i64(), Some(expected), "{name}");
            } else {
                assert!(
                    result
                        .unwrap_err()
                        .to_string()
                        .contains("rank-one index tensor"),
                    "{name}"
                );
            }
        }
    }
}
