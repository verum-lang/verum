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
            "postgres_backup_close.symbols",
        ],
    );
    joined_task::check_both_images(
        compiled,
        "core.database.postgres.async_base_backup.probe_backup_final_result",
        73,
    );
}
