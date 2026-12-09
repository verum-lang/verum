#![cfg(target_os = "macos")]

#[path = "../../verum_vbc/tests/fixtures/dynamic_callable_argument.rs"]
mod fixture;
#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

#[test]
fn registered_callback_arguments_reach_the_checked_entry() {
    use fixture::Argument::*;
    for change in [Valid, Unissued, WrongSignature, Legacy] {
        let out = source_image::execute_module(fixture::wire(&fixture::program(change)), |_| {});
        let error = String::from_utf8_lossy(&out.stderr);
        match change {
            Valid => assert_eq!(out.status.code(), Some(73), "{error}"),
            Unissued | WrongSignature => {
                assert_ne!(out.status.code(), Some(73), "{change:?}");
                assert!(error.contains("stored callable has no compatible live formation"), "{change:?}: {error}");
            }
            Legacy => {
                assert_ne!(out.status.code(), Some(73), "{change:?}");
                assert!(error.contains("requires a producer-issued parameter convention"), "{error}");
            }
        }
    }
}
