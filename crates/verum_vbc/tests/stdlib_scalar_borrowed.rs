#![cfg(feature = "codegen")]

#[path = "fixtures/scalar_jvp.rs"]
mod source;

use verum_vbc::{
    Value,
    deserialize::deserialize_module_validated,
    interpreter::{Interpreter, InterpreterError},
    serialize::serialize_module,
};

#[test]
fn checked_scalar_borrows_carry_the_current_referent_origin() {
    let stale = r#"
        module borrowed_validation;
        fn read_stale(pointer: &Float) -> Float {
            let x = 2.0;
            @vbc(GRAD_BEGIN, x);
            let y = *pointer;
            let tape: Int = @vbc(GRAD_END, y);
            @vbc(GRAD_BACKWARD, tape, 1.0)
        }
    "#;
    let source = source::program(&[
        (
            "autodiff_borrowed_scalar",
            include_str!("../../../vcs/specs/core/math/autodiff_borrowed_scalar.vr"),
        ),
        ("borrowed_validation", stale),
    ]);
    let restored = deserialize_module_validated(&serialize_module(&source).unwrap()).unwrap();
    for image in [source, restored] {
        let invalid = image
            .find_function_by_name("borrowed_validation.read_stale")
            .unwrap();
        let probes = ["probe_read", "probe_write", "probe_equal_constant"].map(|name| {
            image
                .find_function_by_name(&format!("autodiff_borrowed_scalar.{name}"))
                .unwrap()
        });
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        vm.run_global_ctors().unwrap();
        let error = vm
            .execute_function_with_args(invalid, &[Value::cbgr_regref(0, 1234, false)])
            .unwrap_err();
        assert!(
            matches!(error, InterpreterError::CbgrPanic { .. }),
            "{error}"
        );
        for id in probes {
            assert_eq!(vm.execute_function(id).unwrap().try_as_i64(), Some(73));
        }
    }
}
