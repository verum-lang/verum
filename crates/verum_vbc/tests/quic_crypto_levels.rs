//! QUIC delivers reassembled TLS messages at the encryption level for that message.
#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

#[test]
fn reassembled_messages_require_their_own_encryption_level() {
    let manifest = concat!(
        include_str!("fixtures/tls13_record_vectors.symbols"),
        include_str!("fixtures/quic_retry.symbols"),
    );
    let module = joined_task::module_from_units(
        manifest,
        "net/quic/connection_sm/handshake_driver.vr",
        include_str!("fixtures/quic_crypto_levels.vr"),
        &[
            ("net/quic/connection_sm/handshake_driver.vr", "CryptoRun CryptoStream CryptoStream.new CryptoStream.insert CryptoStream.take_message CryptoStream.take_message_at_level handshake_space mount:PnSpaceKind mount:TlsError mount:List"),
            ("net/quic/recovery/mod.vr", "mount:PnSpaceKind"),
            ("net/quic/recovery/pn_space.vr", "PnSpaceKind PnSpaceKind.as_index"),
            ("base/maybe.vr", "Maybe<T>.unwrap Maybe<T>.is_none"),
            ("base/result.vr", "Result<T,E>.unwrap"),
            ("collections/list.vr", "List<T>.insert List<T>.remove List<T>.split_off List<T>.extend_from_slice"),
        ],
    );
    joined_task::check_both_images(
        module,
        "core.net.quic.connection_sm.handshake_driver.probe_crypto_levels",
        1,
    );
}
