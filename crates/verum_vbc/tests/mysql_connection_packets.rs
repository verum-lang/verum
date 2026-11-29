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
fn mysql_preserves_the_connect_phase_endpoint_and_transport_error() {
    let module = joined_task::module_with_rosters(
        "database/mysql/connection.vr",
        &joined_task::probe_source("mysql_connect_errors.vr"),
        &["mysql_connect_errors.symbols"],
    );
    joined_task::check_both_images(
        module,
        "core.database.mysql.connection.probe_connect_errors",
        73,
    );
}
