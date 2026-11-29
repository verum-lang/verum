#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

fn check_prepared_exchange(family: &str) {
    let dialect_close = format!("{family}_connection_close.symbols");
    let prepared = format!("{family}_prepared_retry.symbols");
    let rosters = [
        "deque_operations.symbols",
        "mpsc_receive.symbols",
        "database_command_close.symbols",
        &dialect_close,
        "mysql_connection_packets.symbols",
        &prepared,
    ]
    .map(joined_task::probe_source);
    let extra: verum_common::List<_> = rosters.iter().flat_map(|roster| roster.lines())
        .map(|line| line.split_once(' ').expect("module and selected declarations"))
        .collect();
    let actor_test = format!(
        "{}\n{}",
        joined_task::probe_source("database_connection_shutdown.vr"),
        joined_task::probe_source(&format!("{family}_prepared_retry.vr")),
    );
    let replies = joined_task::probe_source(&format!("{family}_prepared_reply.vr"));
    let module = joined_task::module_with_source_probes(
        include_str!("fixtures/joined_task.symbols"),
        &[
            (&format!("database/{family}/async_connection.vr"), &actor_test),
            (&format!("database/{family}/connection.vr"), &replies),
        ],
        extra.as_slice(),
    );
    joined_task::check_both_images(
        module,
        &format!("core.database.{family}.async_connection.probe_prepared_exchange"),
        1,
    );
}

#[test]
fn mysql_reprepares_once_with_the_original_bindings() {
    check_prepared_exchange("mysql");
}

#[test]
fn postgres_reprepares_once_with_the_original_bindings() {
    check_prepared_exchange("postgres");
}
