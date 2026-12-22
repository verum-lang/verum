#![cfg(target_os = "macos")]
#[path = "../../verum_vbc/tests/fixtures/scalar_jvp.rs"]
mod source;
#[path = "../../verum_vbc/tests/fixtures/scalar_examples.rs"]
mod examples;
#[path = "support/source_image.rs"]
mod source_image;

#[test]
fn linked_public_scope_guards_preserve_both_recording_directions() {
    let program = include_str!("../../../vcs/specs/core/math/gradient_recording_scopes.vr");
    let module = source::program(&[("scoped_gradient", program)]);
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    let main = wire.find_function_by_name("scoped_gradient.main").unwrap();
    let mut vm =
        verum_vbc::interpreter::Interpreter::try_new_validated(wire.clone().into()).unwrap();
    vm.run_global_ctors().unwrap();
    assert_eq!(vm.execute_function(main).unwrap().try_as_i64(), Some(0));
    let child = source_image::execute_module(wire, |_| {});
    assert_eq!(child.status.code(), Some(0), "{}", verum_common::Text::from_utf8_lossy(&child.stderr));
}

#[test]
fn linked_public_scalar_rules_use_both_recording_directions() {
    let module = source::program(&[("autodiff_scalar_rules", examples::RULES)]);
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    source_image::run_module(wire, |_| {});
}

#[test]
fn linked_scalar_callbacks_return_their_directional_derivatives() {
    let module = source::program(&[("autodiff_scalar_jvp", examples::NUMERICAL)]);
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    source_image::run_module(wire, |_| {});
}

#[test]
fn linked_nested_recording_refuses_an_unsupported_order() {
    let module = source::program(&[("autodiff_nested_jvp", examples::NESTED)]);
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    let output = source_image::execute_module(wire, |_| {});
    assert!(!output.status.success());
    assert!(
        verum_common::Text::from_utf8_lossy(&output.stderr)
            .contains("higher-order differentiation")
    );
}

#[test]
fn linked_composite_requires_a_forward_rule_for_its_carrier() {
    let module = source::program(&[("autodiff_jvp_carrier", examples::COMPOSITE)]);
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    let output = source_image::execute_module(wire, |_| {});
    assert!(!output.status.success());
    assert!(
        verum_common::Text::from_utf8_lossy(&output.stderr)
            .contains("requires a Float primal, tangent and output")
    );
}

#[test]
fn native_recording_policies_survive_nested_scopes_and_exception_recovery() {
    for (name, source) in [
        ("guard_native", include_str!("fixtures/gradient_recording_scopes.vr")),
        ("guard_recover", include_str!("fixtures/gradient_recording_recovery.vr")),
    ] {
        let module = source::program(&[(name, source)]);
        let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
        let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        source_image::run_module(wire, |_| {});
    }
}

fn reverse_image(source_text: &str) -> verum_vbc::VbcModule {
    let image = source::program(&[("reverse_check", source_text)]);
    let bytes = verum_vbc::serialize::serialize_module(&image).unwrap();
    verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap()
}

#[test]
fn retained_pullbacks_follow_each_recording_and_reset_every_adjoint() {
    let program = r#"
        module reverse_check;
        mount core.math.autodiff.{VJPResult, vjp};

        fn square(x: Float) -> Float { x * x }
        fn pass(x: Float) -> Float { x }

        fn main() -> Int {
            let a: VJPResult<Float, Float> = vjp(square, 3.0);
            let b: VJPResult<Float, Float> = vjp(square, -3.0);
            let c: VJPResult<Float, Float> = vjp(pass, 9.0);
            if a.pullback(-0.5) == -3.0 && b.pullback(2.0) == -12.0 &&
               c.pullback(4.0) == 4.0 && b.pullback(0.0) == 0.0 &&
               a.pullback(0.25) == 1.5 && b.pullback(-1.0) == 6.0 { 73 } else { 42 }
        }
    "#;
    source_image::run_module(reverse_image(program), |_| {});
}

#[test]
fn records_may_not_hide_a_live_float_even_with_zero_tangent() {
    for (start, finish) in [
        (
            "@vbc(GRAD_BEGIN, x);",
            "let tape: Int = @vbc(GRAD_END, value); let g: Float = @vbc(GRAD_BACKWARD, tape, 1.0);",
        ),
        (
            "let scope: Int = @vbc(JVP_BEGIN, x, 0.0);",
            "let g: Float = @vbc(JVP_END, scope, value);",
        ),
    ] {
        let program = format!(r#"
            module reverse_check;
            type BoxedScalar is {{ item: Float }};
            fn main() -> Int {{
                let x: Float = 3.0;
                {start}
                let cell = BoxedScalar {{ item: x }};
                let value: Float = cell.item;
                {finish}
                if g == 0.0 {{ 73 }} else {{ 41 }}
            }}
        "#);
        let child = source_image::execute_module(reverse_image(&program), |_| {});
        let stderr = verum_common::Text::from_utf8_lossy(&child.stderr);
        assert!(!child.status.success() && stderr.contains("cannot carry a differentiated Float"), "{stderr}");
    }
}

#[test]
fn malformed_reverse_operations_do_not_fabricate_a_gradient() {
    for (body, diagnostic) in [
        ("@vbc(GRAD_BEGIN, true);", "expected a Float primal"),
        ("@vbc(GRAD_BEGIN, 2.0);", "left its owning frame"),
        (
            "let tape: Int = @vbc(GRAD_END, 2.0);",
            "matching live reverse scope",
        ),
        (
            "@vbc(GRAD_BEGIN, 2.0); let tape: Int = @vbc(GRAD_END, false);",
            "expected a Float output",
        ),
        (
            "@vbc(GRAD_BEGIN, 2.0); @vbc(GRAD_BEGIN, 3.0);",
            "require higher-order differentiation",
        ),
        (
            "let x = 2.0; @vbc(GRAD_BEGIN, x); let tape: Int = @vbc(GRAD_END, x);
             let g: Float = @vbc(GRAD_BACKWARD, tape, true);",
            "expected a Float cotangent seed",
        ),
        (
            "let g: Float = @vbc(GRAD_BACKWARD, 0, 1.0);",
            "expected a live reverse tape handle",
        ),
        (
            "let x = 2.0; @vbc(GRAD_BEGIN, x); let tape: Int = @vbc(GRAD_END, x);
             let g: Float = @vbc(GRAD_BACKWARD, true, 1.0);",
            "expected a live reverse tape handle",
        ),
        (
            "let x = 2.0; @vbc(GRAD_BEGIN, x); let tape: Int = @vbc(GRAD_END, x);
             let g: Float = @vbc(GRAD_BACKWARD, 1.0, 1.0);",
            "expected a live reverse tape handle",
        ),
        (
            "let x = 2.0; @vbc(GRAD_BEGIN, x); let tape: Int = @vbc(GRAD_END, x);
             let g: Float = @vbc(GRAD_BACKWARD, 777, 1.0);",
            "cannot evaluate the recorded pullback",
        ),
    ] {
        let program = format!("module reverse_check; fn main() -> Int {{ {body} 73 }}");
        let child = source_image::execute_module(reverse_image(&program), |_| {});
        let stderr = verum_common::Text::from_utf8_lossy(&child.stderr);
        assert!(
            !child.status.success() && child.status.code() != Some(73),
            "{body}: {stderr}"
        );
        assert!(stderr.contains(diagnostic), "{body}: {stderr}");
    }
}

#[test]
fn public_grad_records_a_fresh_path_for_every_invocation_in_both_tiers() {
    let program = r#"
        module reverse_check;
        mount core.math.autodiff.grad;

        fn loss(x: Float) -> Float {
            let residual = 2.0 * x - 2.5;
            residual * residual
        }

        fn main() -> Int {
            let derivative: fn(Float) -> Float = grad(loss);
            if derivative(1.0) == -2.0 && derivative(1.25) == 0.0 &&
               derivative(2.0) == 6.0 { 73 } else { 41 }
        }
    "#;
    let wire = reverse_image(program);
    let main = wire.find_function_by_name("reverse_check.main").unwrap();
    let mut vm =
        verum_vbc::interpreter::Interpreter::try_new_validated(wire.clone().into()).unwrap();
    vm.run_global_ctors().unwrap();
    assert_eq!(vm.execute_function(main).unwrap().try_as_i64(), Some(73));
    source_image::run_module(wire, |_| {});
}

#[test]
fn raw_reverse_uses_the_supplied_cotangent_without_library_wrappers() {
    source_image::run(r#"
        module raw_reverse;
        fn main() -> Int {
            let x = 3.0;
            @vbc(GRAD_BEGIN, x);
            let tape: Int = @vbc(GRAD_END, x * x);
            let pullback: Float = @vbc(GRAD_BACKWARD, tape, -2.0);
            if pullback == -12.0 { 73 } else { 42 }
        }
    "#);
}
