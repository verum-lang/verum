//! QUIC v1 Retry and directional Initial packet protection.
#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

#[test]
fn standard_retry_and_server_initial_use_the_authenticated_connection_ids() {
    let manifest = concat!(
        include_str!("fixtures/tls13_record_vectors.symbols"),
        include_str!("fixtures/quic_retry.symbols")
    );
    let module = joined_task::module_from_units(
        manifest,
        "net/quic/transport/listener.vr",
        include_str!("fixtures/quic_retry.vr"),
        &[],
    );
    joined_task::check_both_images(
        module,
        "core.net.quic.transport.listener.probe_directional_retry_keys",
        1,
    );
}
