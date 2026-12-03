#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

#[test]
fn an_acknowledged_worker_returns_one_outcome_to_its_receivers() {
    let module = joined_task::module_with_units(
        "database/common/actor.vr",
        &joined_task::probe_source("database_actor_shutdown.vr"),
        &[
            (
                "database/common/actor.vr",
                "finish_shutdown ShutdownFailure ShutdownFailure.operation",
            ),
            (
                "database/common/error.vr",
                "DbError AdapterId AdapterSpecific SqlState ConnectionErrorKind DecodeFault EncodeFault TimeoutPhase PoolErrorKind AuthErrorKind",
            ),
            (
                "async/channel.vr",
                "RecvError OneshotInner OneshotSender OneshotReceiver close_oneshot oneshot OneshotSender<T>.send Drop@OneshotSender<T>.drop Drop@OneshotReceiver<T>.drop Future@OneshotReceiver<T>.poll",
            ),
        ],
    );
    joined_task::check_both_images(
        module,
        "core.database.common.actor.probe_shutdown_outcomes",
        73,
    );
}

#[test]
fn postgres_listener_clones_report_the_closed_command_queue() {
    let compiled = joined_task::module_with_rosters(
        "database/postgres/async_listener.vr",
        &joined_task::probe_source("postgres_listener_close.vr"),
        &[
            "deque_operations.symbols",
            "mpsc_receive.symbols",
            "postgres_listener_close.symbols",
        ],
    );
    joined_task::check_both_images(
        compiled,
        "core.database.postgres.async_listener.probe_listener_disconnected",
        73,
    );
}

#[test]
fn postgres_backup_clones_keep_the_workers_failure_after_the_terminal_event_was_read() {
    let compiled = joined_task::module_with_rosters(
        "database/postgres/async_base_backup.vr",
        &joined_task::probe_source("postgres_backup_close.vr"),
        &[
            "deque_operations.symbols",
            "mpsc_receive.symbols",
            "semaphore_waiters.symbols",
            "database_stream_completion.symbols",
            "postgres_backup_close.symbols",
            "tcp_read_interrupt.symbols",
        ],
    );
    joined_task::check_both_images(
        compiled,
        "core.database.postgres.async_base_backup.probe_backup_final_result",
        73,
    );
}

#[test]
fn mysql_binlog_clones_drain_the_terminal_event_and_observe_the_same_outcome() {
    let module = joined_task::module_with_rosters(
        "database/mysql/async_binlog.vr",
        &joined_task::probe_source("mysql_binlog_close.vr"),
        &[
            "deque_operations.symbols",
            "mpsc_receive.symbols",
            "semaphore_waiters.symbols",
            "database_stream_completion.symbols",
            "mysql_binlog_close.symbols",
            "tcp_read_interrupt.symbols",
        ],
    );
    joined_task::check_both_images(
        module,
        "core.database.mysql.async_binlog.probe_binlog_close",
        73,
    );
}

#[test]
fn connection_clones_keep_session_identity_and_report_closed_requests() {
    for family in ["mysql", "postgres"] {
        let probe = format!(
            "{}\n{}",
            joined_task::probe_source("database_connection_shutdown.vr"),
            joined_task::probe_source(&format!("{family}_connection_close.vr"))
        );
        let module = joined_task::module_with_rosters(
            &format!("database/{family}/async_connection.vr"),
            &probe,
            &[
                "deque_operations.symbols",
                "mpsc_receive.symbols",
                "database_command_close.symbols",
                &format!("{family}_connection_close.symbols"),
            ],
        );
        joined_task::check_both_images(
            module.clone(),
            &format!("core.database.{family}.async_connection.probe_connection_shutdown"),
            73,
        );
        joined_task::check_both_images(
            module,
            &format!("core.database.{family}.async_connection.probe_command_reply"),
            73,
        );
    }
}
