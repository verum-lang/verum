#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

#[test]
fn owned_blocks_survive_advancement_and_errors_preserve_the_cursor() {
    let module = joined_task::module_with_rosters(
        "encoding/pem.vr",
        &joined_task::probe_source("pem_reader.vr"),
        &["pem_reader.symbols"],
    );
    for probe in ["probe_stream", "probe_retry"] {
        joined_task::check_both_images(module.clone(), &format!("core.encoding.pem.{probe}"), 73);
    }
}
