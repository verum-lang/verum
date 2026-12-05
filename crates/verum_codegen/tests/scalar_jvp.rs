#![cfg(target_os = "macos")]
#[path = "../../verum_vbc/tests/fixtures/scalar_jvp.rs"]
mod source;
#[path = "support/source_image.rs"]
mod source_image;

#[test]
fn linked_scalar_callbacks_return_their_directional_derivatives() {
    let module = source::program(&[("autodiff_scalar_jvp", source::NUMERICAL)]);
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    source_image::run_module(wire, |_| {});
}

#[test]
fn linked_nested_recording_refuses_an_unsupported_order() {
    let module = source::program(&[("autodiff_nested_jvp", source::NESTED)]);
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
    let module = source::program(&[("autodiff_jvp_carrier", source::COMPOSITE)]);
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
