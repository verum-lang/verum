#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

#[test]
fn buffered_writers_preserve_the_unwritten_bytes_after_short_writes_and_errors() {
    let manifest = concat!(
        include_str!("fixtures/joined_task.symbols"),
        "\n",
        include_str!("fixtures/buffered_write_recovery.symbols"),
    );
    let module = joined_task::module_with_source_clients(
        manifest, &[], &[], &[include_str!("fixtures/buffered_write_recovery.vr")],
    );
    joined_task::check_both_images(module, "verification.buffered_write_recovery.probe_buffered_output", 73);
}
