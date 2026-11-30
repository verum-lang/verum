#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

#[test]
fn mysql_connection_reads_the_owned_frame_and_the_decoded_reply_fields() {
    let module = joined_task::module_with_rosters(
        "database/mysql/connection.vr",
        &joined_task::probe_source("mysql_connection_packets.vr"),
        &["mysql_connection_packets.symbols"],
    );
    joined_task::check_both_images(
        module,
        "core.database.mysql.connection.probe_connection_packets",
        73,
    );
}

#[test]
fn connection_errors_preserve_the_connect_phase_endpoint_and_driver() {
    let module = joined_task::module_with_rosters(
        "database/common/error.vr",
        &joined_task::probe_source("mysql_connect_errors.vr"),
        &["mysql_connect_errors.symbols"],
    );
    joined_task::check_both_images(
        module,
        "core.database.common.error.probe_connect_errors",
        73,
    );
}

#[test]
fn transaction_options_render_two_complete_mysql_commands() {
    let module = joined_task::module_from_units(
        "",
        "database/mysql/transaction.vr",
        r#"
        fn pair_matches(kind: MyTxKind, isolation: Text) -> Bool {
            let opts = my_tx_opts_default().with_isolation(kind);
            let (rw_isolation, rw_start) = opts.begin_statements();
            let (ro_isolation, ro_start) = opts.with_mode(MyAmReadOnly).begin_statements();
            rw_isolation == isolation && ro_isolation == isolation &&
                rw_start == "START TRANSACTION READ WRITE" && ro_start == "START TRANSACTION READ ONLY"
        }
        fn probe_begin_commands() -> Int {
            let (isolation, start) = my_tx_opts_default().begin_statements();
            if isolation != "SET TRANSACTION ISOLATION LEVEL REPEATABLE READ" ||
                start != "START TRANSACTION READ WRITE" { return 1; }
            if !pair_matches(MyTkRepeatableRead, isolation) { return 2; }
            if !pair_matches(MyTkReadCommitted, "SET TRANSACTION ISOLATION LEVEL READ COMMITTED") { return 3; }
            if !pair_matches(MyTkReadUncommitted, "SET TRANSACTION ISOLATION LEVEL READ UNCOMMITTED") { return 4; }
            if !pair_matches(MyTkSerializable, "SET TRANSACTION ISOLATION LEVEL SERIALIZABLE") { return 5; }
            73
        }"#,
        &[(
            "database/mysql/transaction.vr",
            "MyTxOpts MyTxKind MyAccessMode my_tx_opts_default MyTxOpts.begin_statements MyTxOpts.with_isolation MyTxOpts.with_mode",
        )],
    );
    joined_task::check_both_images(
        module,
        "core.database.mysql.transaction.probe_begin_commands",
        73,
    );
}
