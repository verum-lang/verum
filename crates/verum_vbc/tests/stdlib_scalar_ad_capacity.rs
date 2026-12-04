#![cfg(feature = "codegen")]

#[path = "fixtures/scalar_jvp.rs"]
mod source;

use verum_vbc::{
    Value,
    deserialize::deserialize_module_validated,
    interpreter::{Interpreter, autodiff::MAX_TRACKED_TENSORS},
    serialize::serialize_module,
};

#[test]
fn recording_limits_reject_a_dependent_output_and_release_the_scope() {
    let program = r#"
        module scalar_capacity;
        fn signs(x: Float, count: Int) -> Float {
            let mut y = x;
            let mut i = 0;
            while i < count { y = -y; i = i + 1; }
            y
        }
        fn forward_signs(count: Int) -> Float {
            let x = 2.0;
            let scope: Int = @vbc(JVP_BEGIN, x, -3.0);
            let y = signs(x, count);
            @vbc(JVP_END, scope, y)
        }
        fn reverse_signs(count: Int) -> Float {
            let x = 2.0;
            @vbc(GRAD_BEGIN, x);
            let y = signs(x, count);
            let tape: Int = @vbc(GRAD_END, y);
            @vbc(GRAD_BACKWARD, tape, 3.0)
        }
        fn reverse_adds(count: Int) -> Float {
            let x = 2.0;
            @vbc(GRAD_BEGIN, x);
            let mut y = x;
            let mut i = 0;
            while i < count { y = y + 1.0; i = i + 1; }
            let tape: Int = @vbc(GRAD_END, y);
            @vbc(GRAD_BACKWARD, tape, 2.0)
        }
    "#;
    let source = source::program(&[("scalar_capacity", program)]);
    let wire = deserialize_module_validated(&serialize_module(&source).unwrap()).unwrap();

    for module in [source, wire] {
        let forward = module
            .find_function_by_name("scalar_capacity.forward_signs")
            .unwrap();
        let reverse = module
            .find_function_by_name("scalar_capacity.reverse_signs")
            .unwrap();
        let adds = module
            .find_function_by_name("scalar_capacity.reverse_adds")
            .unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        vm.run_global_ctors().unwrap();

        // A unary chain needs one input node plus one node for each negation.
        let capacity = MAX_TRACKED_TENSORS as i64;
        let last = capacity - 1;
        let sign = if last % 2 == 0 { 1.0 } else { -1.0 };
        for (function, seed) in [(forward, -3.0), (reverse, 3.0)] {
            let value = vm
                .execute_function_with_args(function, &[Value::from_i64(last)])
                .unwrap();
            assert_eq!(value.try_as_f64(), Some(sign * seed));
            let error = vm
                .execute_function_with_args(function, &[Value::from_i64(capacity)])
                .unwrap_err();
            assert!(
                error
                    .to_string()
                    .contains("scalar gradient tape storage exhausted"),
                "{error}"
            );
            let value = vm
                .execute_function_with_args(function, &[Value::from_i64(3)])
                .unwrap();
            assert_eq!(value.try_as_f64(), Some(-seed));
        }
        let error = vm
            .execute_function_with_args(adds, &[Value::from_i64(capacity + 1)])
            .unwrap_err();
        assert!(
            error
                .to_string()
                .contains("scalar gradient tape storage exhausted"),
            "{error}"
        );
        let value = vm
            .execute_function_with_args(adds, &[Value::from_i64(5)])
            .unwrap();
        assert_eq!(value.try_as_f64(), Some(2.0));
    }
}
