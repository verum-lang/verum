//! Exercise SETTINGS written to the connection's real control stream.
#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

#[test]
fn the_control_stream_distinguishes_omitted_and_finite_field_section_limits() {
    let module = joined_task::module_from_units(
        include_str!("fixtures/h3_settings.symbols"),
        "net/h3/connection.vr",
        include_str!("fixtures/h3_settings.vr"),
        &[],
    );
    joined_task::check_both_images(
        module,
        "core.net.h3.connection.probe_field_section_limits",
        1,
    );
}
