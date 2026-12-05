#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

#[test]
fn chained_and_buffered_reads_keep_bytes_in_source_order() {
    let roster = concat!(
        include_str!("fixtures/joined_task.symbols"), "\n", include_str!("fixtures/chain_reader.symbols")
    );
    let client = include_str!("fixtures/chain_reader.vr");
    let module = joined_task::module_with_source_clients(roster, &[], &[], &[client]);
    joined_task::check_both_images(module, "verification.chain_reader.run_chain", 73);
}
