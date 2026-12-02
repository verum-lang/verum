#![cfg(feature = "codegen")]

#[path = "support/selected_stdlib.rs"]
mod selected_stdlib;

use std::sync::Arc;
use verum_ast::Module;
use verum_fast_parser::Parser;
use verum_vbc::{
    codegen::{CodegenConfig, CodegenError, ItemFailurePolicy, VbcCodegen},
    deserialize::deserialize_module_validated,
    interpreter::Interpreter,
    module::VbcModule,
    serialize::serialize_module,
};

fn compile(declarations: &[(&str, &Module)]) -> Result<VbcModule, CodegenError> {
    let mut generator = VbcCodegen::with_config(CodegenConfig::new("application"));
    generator.initialize();
    generator.collect_owned_unit_declarations(declarations)?;
    generator.resolve_pending_imports();
    generator.compile_owned_unit_items(declarations, ItemFailurePolicy::Strict)?;
    generator.finalize_module()
}

#[test]
fn reduction_operands_preserve_the_declared_operation_and_numeric_abi() {
    let operation = selected_stdlib::nominal_declaration("math/tensor.vr", "ReduceOp", 1);
    let source = Parser::new(r#"
        mount core.math.tensor.ReduceOp;
        fn matrix() -> Int {
            let shape: [USize; 2] = [2, 3];
            @vbc(TENSOR_RESHAPE, @vbc(TENSOR_ARANGE, 1.0, 7.0, 1.0, 0), &shape[..])
        }
        fn column(op: ReduceOp, index: Int) -> Float {
            @vbc(TENSOR_GET_SCALAR, @vbc(TENSOR_REDUCE, matrix(), op, 0), index)
        }
        fn column_mean() -> Float { column(ReduceOp.Mean, 2) }
        fn column_sum() -> Float { column(ReduceOp.Sum, 1) }
        fn maximum() -> Float {
            @vbc(TENSOR_GET_SCALAR, @intrinsic("TENSOR_REDUCE_ALL", matrix(), ReduceOp.Max), 0)
        }
        fn minimum() -> Float {
            @vbc(TENSOR_GET_SCALAR, @vbc(TENSOR_REDUCE_ALL, matrix(), ReduceOp.Min), 0)
        }
        fn row_means_product() -> Float {
            let reduced: Int = @vbc(TENSOR_REDUCE_KEEPDIM, matrix(), ReduceOp.Mean, 1);
            @vbc(TENSOR_GET_SCALAR, @vbc(TENSOR_MATMUL, reduced, @vbc(TENSOR_TRANSPOSE, reduced)), 1)
        }
        fn raw(op: Int) -> Float {
            @vbc(TENSOR_GET_SCALAR, @vbc(TENSOR_REDUCE_ALL, matrix(), op), 0)
        }
        fn raw_product() -> Float { raw(1) }
    "#).parse_module().unwrap();
    let image = compile(&[("core.math.tensor", &operation), ("application", &source)]).unwrap();
    let bytes = serialize_module(&image).unwrap();
    for module in [image, deserialize_module_validated(&bytes).unwrap()] {
        let module = Arc::new(module);
        for (name, expected) in [
            ("column_mean", 4.5), ("column_sum", 7.0), ("maximum", 6.0),
            ("minimum", 1.0), ("row_means_product", 10.0), ("raw_product", 720.0),
        ] {
            let id = module.find_function_by_name(&format!("application.{name}")).unwrap();
            let mut vm = Interpreter::try_new_validated(module.clone()).unwrap();
            let result = vm.execute_function(id).unwrap();
            assert_eq!(result.try_as_f64(), Some(expected), "{name}");
        }
    }
}

#[test]
fn elementwise_instructions_use_the_declared_variant_or_a_valid_numeric_code() {
    let operations = selected_stdlib::nominal_declaration("math/tensor.vr", "BinaryOp UnaryOp CompareOp", 1);
    let source = Parser::new(r#"
        mount core.math.tensor.{BinaryOp, CompareOp, UnaryOp};
        fn cells(x: Float) -> Int { @vbc(TENSOR_FILL, 1, x, 1) }
        fn difference(op: BinaryOp) -> Float {
            @vbc(TENSOR_GET_SCALAR, @vbc(TENSOR_BINOP, cells(3.0), cells(8.0), op), 0)
        }
        fn absolute(op: UnaryOp) -> Float {
            @vbc(TENSOR_GET_SCALAR, @vbc(TENSOR_UNOP, cells(-3.0), op), 0)
        }
        fn compare(op: CompareOp) -> Float {
            @vbc(TENSOR_GET_SCALAR, @vbc(TENSOR_CMP, cells(8.0), cells(3.0), op), 0)
        }
        fn subtract() -> Float { difference(BinaryOp.Sub) }
        fn magnitude() -> Float { absolute(UnaryOp.Abs) }
        fn greater_equal() -> Float { compare(CompareOp.Ge) }
        fn invalid_signed() { @vbc(TENSOR_UNOP, cells(1.0), -1); }
        fn invalid_wide() { @vbc(TENSOR_BINOP, cells(1.0), cells(2.0), 257); }
        fn invalid_comparison() { @vbc(TENSOR_CMP, cells(1.0), cells(2.0), 6); }
    "#).parse_module().unwrap();
    let module = compile(&[("core.math.tensor", &operations), ("application", &source)]).unwrap();
    let wire = serialize_module(&module).unwrap();
    for image in [module, deserialize_module_validated(&wire).unwrap()] {
        let image = Arc::new(image);
        for (entry, expected) in [("subtract", -5.0), ("magnitude", 3.0), ("greater_equal", 1.0)] {
            let id = image.find_function_by_name(&format!("application.{entry}")).unwrap();
            let mut vm = Interpreter::try_new_validated(image.clone()).unwrap();
            assert_eq!(vm.execute_function(id).unwrap().try_as_f64(), Some(expected), "{entry}");
        }
        for entry in ["invalid_signed", "invalid_wide", "invalid_comparison"] {
            let id = image.find_function_by_name(&format!("application.{entry}")).unwrap();
            let mut vm = Interpreter::try_new_validated(image.clone()).unwrap();
            let error = vm.execute_function(id).unwrap_err();
            assert!(error.to_string().contains("invalid tensor operation code"), "{entry}: {error}");
        }
    }
}

#[test]
fn a_foreign_sum_or_payload_cannot_supply_a_reduction_code() {
    for (owner, declaration) in [
        ("user.math", "public type ReduceOp is Sum | Mean;"),
        ("core.math.tensor", "public type ReduceOp is Sum | Mean(Int);"),
    ] {
        let operation = Parser::new(declaration).parse_module().unwrap();
        let source = Parser::new(&format!(r#"
            mount {owner}.ReduceOp;
            fn invalid(op: ReduceOp) -> Int {{ @vbc(TENSOR_REDUCE_ALL, 0, op) }}
        "#)).parse_module().unwrap();
        let error = compile(&[(owner, &operation), ("application", &source)]).unwrap_err();
        assert!(error.to_string().contains("core.math.tensor.ReduceOp or an integer"), "{error}");
    }
}
