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

#[test]
fn complete_transfers_retry_interruptions_and_validate_each_reported_count() {
    let module = joined_task::module_with_source_clients(
        include_str!("fixtures/joined_task.symbols"),
        &[],
        &[
            ("io/buffer.vr", "DEFAULT_BUF_CAPACITY copy read_all"),
            ("io/protocols.vr", "Read Read#read Read#read_exact Read#read_to_end Write Write#write Write#write_all Write#flush IoResult StreamError StreamError.new StreamError.kind IoErrorKind"),
        ],
        &[include_str!("fixtures/byte_transfer_counts.vr")],
    );
    joined_task::check_both_images(module, "verification.byte_transfer_counts.probe_transfers", 73);
}
