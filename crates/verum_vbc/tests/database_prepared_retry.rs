#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

fn check_prepared_exchange(family: &str, cache_path: &str, cache_type: &str) {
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
    let cache_test = format!(
        "mount core.database.{family}.connection.{{fixture_prepared, fixture_has_id}};\n\
         fn fixture_cache() -> {cache_type} {{ {cache_type}.with_cap(3) }}\n{}",
        joined_task::probe_source("prepared_cache_keys.vr"),
    );
    let module = joined_task::module_with_source_probes(
        include_str!("fixtures/joined_task.symbols"),
        &[
            (&format!("database/{family}/async_connection.vr"), &actor_test),
            (&format!("database/{family}/connection.vr"), &replies),
            (&format!("database/{family}/{cache_path}.vr"), &cache_test),
        ],
        extra.as_slice(),
    );
    joined_task::check_both_images(
        module.clone(),
        &format!("core.database.{family}.async_connection.probe_prepared_exchange"),
        1,
    );
    joined_task::check_both_images(
        module,
        &format!("core.database.{family}.{cache_path}.probe_prepared_sql_keys"),
        1,
    );
}

#[test]
fn mysql_reprepares_once_with_the_original_bindings() {
    check_prepared_exchange("mysql", "stmt_cache", "MysqlStmtCache");
}

#[test]
fn postgres_reprepares_once_with_the_original_bindings() {
    check_prepared_exchange("postgres", "pg_stmt_cache", "PgStmtCache");
}
