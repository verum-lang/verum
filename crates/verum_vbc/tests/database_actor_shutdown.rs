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
            ("async/channel.vr", "RecvError OneshotInner OneshotSender OneshotReceiver close_oneshot oneshot OneshotSender<T>.send Drop@OneshotSender<T>.drop Drop@OneshotReceiver<T>.drop Future@OneshotReceiver<T>.poll"),
        ],
    );
    joined_task::check_both_images(
        module,
        "core.database.common.actor.probe_shutdown_outcomes",
        73,
    );
}
