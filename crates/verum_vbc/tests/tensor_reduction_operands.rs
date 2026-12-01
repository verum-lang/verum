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
