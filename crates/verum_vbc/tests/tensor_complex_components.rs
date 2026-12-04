//! The complex layout operations preserve both physical lanes and require their own VBC minor.
#![cfg(feature = "codegen")]

use verum_common::Shared;
use verum_fast_parser::Parser;
use verum_vbc::{
    VbcModule,
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    deserialize::deserialize_module_validated,
    format::COMPLEX128_COMPONENTS_VERSION,
    interpreter::Interpreter,
    serialize::serialize_module,
};

fn image() -> VbcModule {
    let source = r#"
        module core.math.tensor;
        type TensorStorage is {};
        fn measure() -> Int {
            let shape = [2 as USize];
            let values = [-0.25, 17.5];
            let real: TensorStorage = @vbc(TENSOR_FROM_SLICE, &values[..], &shape[..], 1);
            let complex: TensorStorage = @vbc(TENSOR_COMPLEX128_FROM_COMPONENTS, real);
            let pair: TensorStorage = @vbc(TENSOR_COMPLEX128_COMPONENTS, complex);
            let a: Float = @vbc(TENSOR_GET_SCALAR, pair, 0);
            let b: Float = @vbc(TENSOR_GET_SCALAR, pair, 1);
            if a == -0.25 && b == 17.5 { 73 } else { 41 }
        }
        fn bad_precision() {
            let pair: TensorStorage = @vbc(TENSOR_FILL, 2, 1.0, 0);
            @vbc(TENSOR_COMPLEX128_FROM_COMPONENTS, pair);
        }
        fn real_input_to_unpack() {
            let real: TensorStorage = @vbc(TENSOR_FILL, 2, -1.0, 1);
            @vbc(TENSOR_COMPLEX128_COMPONENTS, real);
        }
        fn wrong_extent() {
            let triple: TensorStorage = @vbc(TENSOR_FILL, 3, 5.0, 1);
            @vbc(TENSOR_COMPLEX128_FROM_COMPONENTS, triple);
        }
        fn foreign_storage() { @vbc(TENSOR_COMPLEX128_FROM_COMPONENTS, 75); }
    "#;
    let unit = Parser::new(source).parse_module().unwrap();
    let sources = [("core.math.tensor", &unit)];
    let mut generator = VbcCodegen::with_config(CodegenConfig::new("complex_components"));
    generator.initialize();
    generator.collect_owned_unit_declarations(&sources).unwrap();
    generator.resolve_pending_imports();
    generator
        .compile_owned_unit_items(&sources, ItemFailurePolicy::Strict)
        .unwrap();
    generator.finalize_module().unwrap()
}

#[test]
fn signed_components_and_rejections_survive_the_wire() {
    let source = image();
    let wire = deserialize_module_validated(&serialize_module(&source).unwrap()).unwrap();
    for module in [source, wire] {
        let module = Shared::new(module).into_arc();
        let mut vm = Interpreter::try_new_validated(module.clone()).unwrap();
        for (name, reason) in [
            ("bad_precision", "invalid dtype, shape or storage"),
            ("real_input_to_unpack", "invalid dtype, shape or storage"),
            ("wrong_extent", "invalid dtype, shape or storage"),
            (
                "foreign_storage",
                "expected live kernel-issued tensor storage",
            ),
        ] {
            let function = module
                .find_function_by_name(&format!("core.math.tensor.{name}"))
                .unwrap();
            assert!(
                vm.execute_function(function)
                    .unwrap_err()
                    .to_string()
                    .contains(reason)
            );
        }
        let measure = module
            .find_function_by_name("core.math.tensor.measure")
            .unwrap();
        assert_eq!(vm.execute_function(measure).unwrap().try_as_i64(), Some(73));
    }
}

#[test]
fn older_header_cannot_authorize_either_component_operation() {
    let mut bytes = serialize_module(&image()).unwrap();
    bytes[6..8].copy_from_slice(&(COMPLEX128_COMPONENTS_VERSION - 1).to_le_bytes());
    let diagnostic = deserialize_module_validated(&bytes)
        .unwrap_err()
        .to_string();
    assert!(
        diagnostic
            .matches("complex128 tensor components require VBC 2.122")
            .count()
            >= 2,
        "{diagnostic}"
    );
}

#[test]
fn each_component_operation_requires_two_valid_registers() {
    use verum_vbc::{
        bytecode::encode_instructions,
        instruction::{Instruction, Reg, TensorSubOpcode},
        module::FunctionDescriptor,
        validate::validate_module,
    };
    for sub_op in [
        TensorSubOpcode::Complex128FromComponents,
        TensorSubOpcode::Complex128Components,
    ] {
        for (operands, expected) in [
            (&[0, 0][..], None),
            (&[0], Some("end of")),
            (&[1, 0], Some("register")),
            (&[0, 1], Some("register")),
            (&[0, 0, 0], Some("trailing")),
        ] {
            let mut module = VbcModule::new("complex_encoding".into());
            let name = module.intern_string("complex_encoding.run");
            encode_instructions(
                &[
                    Instruction::TensorExtended {
                        sub_op: sub_op.to_byte(),
                        operands: operands.to_vec(),
                    },
                    Instruction::Ret { value: Reg(0) },
                ],
                &mut module.bytecode,
            );
            module.add_function(FunctionDescriptor {
                name,
                register_count: 1,
                bytecode_length: module.bytecode.len() as u32,
                ..Default::default()
            });
            module.header.function_table_count = module.functions.len() as u32;
            let result = validate_module(&module);
            if let Some(expected) = expected {
                let error = result.unwrap_err().to_string().to_lowercase();
                assert!(error.contains(expected), "{sub_op:?} {operands:?}: {error}");
            } else {
                result.unwrap();
            }
        }
    }
}
