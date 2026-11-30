#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

#[test]
fn database_retry_attempts_timers_and_pool_limits() {
    let module = joined_task::module_with_rosters(
        "mod.vr",
        &joined_task::probe_source("database_retry_sizing.vr"),
        &["mysql_connect_errors.symbols", "database_retry_sizing.symbols"],
    );
    for probe in ["core.probe_retry_sync", "core.probe_retry_async", "core.probe_sizer_boundaries"] {
        joined_task::check_both_images(module.clone(), probe, 1);
    }
}
