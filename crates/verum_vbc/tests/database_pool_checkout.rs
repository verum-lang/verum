#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod source;

#[test]
fn a_reused_connection_preserves_its_value_under_a_new_checkout_id() {
    let module = source::module_with_rosters(
        "mod.vr",
        &source::probe_source("database_pool_checkout.vr"),
        &["database_pool_checkout.symbols"],
    );
    source::check_both_images(module, "core.observe_checkout", 73);
}
