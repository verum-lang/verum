//! Execute compiler-selected reverse owner cleanup in the linked program.
#![cfg(target_os = "macos")]

#[allow(dead_code)]
#[path = "../../verum_vbc/tests/fixtures/joined_task.rs"]
mod joined_task;
#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

#[test]
fn native_rethrow_preserves_the_outer_packet_across_destructors() {
    let module = joined_task::module_from_units(
        "base/protocols.vr Drop", "base/protocols.vr",
        include_str!("../../verum_vbc/tests/fixtures/unwound_owners.vr"), &[],
    );
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    source_image::run_module(wire, |_| {});
}

#[test]
fn a_secondary_destructor_failure_preserves_the_original_disposition() {
    let fixture = include_str!("../../verum_vbc/tests/fixtures/secondary_drop.vr");
    for (entry, expected) in [("observe_recovery", 73), ("unhandled", 134)] {
        let source = format!("{fixture}\nfn main() -> Int {{ {entry}() }}");
        let module = joined_task::module_from_units("base/protocols.vr Drop\nintrinsics/control.vr panic_impl",
            "base/protocols.vr", &source, &[]);
        let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
        let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        let output = source_image::execute_module(wire, |_| {});
        let stderr = verum_common::Text::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(expected), "{entry}: {stderr}");
        let messages = stderr.lines();
        assert_eq!(messages.len(), 2, "{entry}: {stderr}");
        assert!(messages[0].contains("Fragile during unwind: raw throw, payload word 99"), "{entry}: {stderr}");
        assert!(messages[1].contains("Fragile during unwind: release failed at secondary.vr:12:7"), "{entry}: {stderr}");
    }
}
