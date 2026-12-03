//! T3467: native mutable storage selects only compatible active formations.
#![cfg(target_os = "macos")]
#[allow(dead_code)]
#[path = "../../verum_vbc/tests/fixtures/stored_callable.rs"]
mod fixture;
#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

#[test]
fn a_generic_record_field_calls_its_actual_specialized_producer() {
    source_image::run_module(fixture::wire(&fixture::generic_field_program()), |_| {});
}

#[test]
fn changing_and_mismatched_stored_callables_execute_their_declared_contract() {
    use fixture::{Change, program, wire};
    for (change, accepted) in [
        (Change::None, true),
        (Change::WrongParameter, false),
        (Change::WrongResult, false),
    ] {
        let out = source_image::execute_module(wire(&program(change)), |_| {});
        let message = String::from_utf8_lossy(&out.stderr);
        if accepted {
            assert_eq!(out.status.code(), Some(73), "{message}");
        } else {
            assert!(
                !out.status.success() && out.status.code() != Some(73),
                "{message}"
            );
            assert!(
                message.contains("stored callable has no compatible live formation"),
                "{message}"
            );
        }
    }
}

#[test]
fn native_record_copies_check_the_formation_in_each_field() {
    use fixture::NestedFormation::*;
    for change in [Valid, WrongInput, WrongOutput, Unissued, Borrowed] {
        let out =
            source_image::execute_module(fixture::wire(&fixture::nested_program(change)), |_| {});
        let message = String::from_utf8_lossy(&out.stderr);
        if matches!(change, Valid) {
            assert_eq!(out.status.code(), Some(73), "{message}");
        } else {
            assert!(
                !out.status.success() && out.status.code() != Some(73),
                "{change:?}"
            );
            assert!(
                message.contains("typed copy requires valid declared owned storage")
                    || message.contains("stored callable has no compatible live formation"),
                "{change:?}: {message}"
            );
        }
    }
}
