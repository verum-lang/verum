#![cfg(target_os = "macos")]

#[path = "../../verum_vbc/tests/fixtures/ranked_closure_invocations.rs"]
mod fixture;
#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

#[test]
fn both_accumulators_execute_from_copies_of_the_same_captured_function() {
    for source in [
        fixture::SOURCE.to_owned(),
        fixture::SOURCE.replace("step: move", "step: async move"),
    ] {
        let image = fixture::compile(&source);
        let bytes = verum_vbc::serialize::serialize_module(&image).unwrap();
        let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        source_image::run_module(wire, |_| {});
    }
}
