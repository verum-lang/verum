//! QUIC delivers reassembled TLS messages at the encryption level for that message.
#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

#[test]
fn frame_dispatch_transfers_crypto_chunks_and_challenge_responses() {
    let module = joined_task::module_from_units(
        concat!(
            include_str!("fixtures/tls13_record_vectors.symbols"),
            include_str!("fixtures/quic_retry.symbols"),
            include_str!("fixtures/quic_frame_dispatch.symbols"),
        ),
        "net/quic/connection_sm/dispatch.vr",
        include_str!("fixtures/quic_frame_dispatch.vr"),
        &[],
    );
    joined_task::check_both_images(
        module,
        "core.net.quic.connection_sm.dispatch.probe_frames_are_delivered_in_order_and_own_their_bytes",
        1,
    );
}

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
            ("net/quic/connection_sm/handshake_driver.vr", "CryptoRun CryptoStream CryptoStream.new CryptoStream.insert CryptoStream.insert_owned CryptoStream.take_message CryptoStream.take_message_at_level crypto_end handshake_space mount:PnSpaceKind mount:TlsError mount:List mount:replace"),
            ("net/quic/recovery/mod.vr", "mount:PnSpaceKind"),
            ("net/quic/recovery/pn_space.vr", "PnSpaceKind PnSpaceKind.as_index"),
            ("base/maybe.vr", "Maybe<T>.unwrap Maybe<T>.is_none"),
            ("base/result.vr", "Result<T,E>.unwrap"),
            ("base/memory.vr", "replace"),
            ("intrinsics/platform.vr", "target_is_little_endian"),
            ("collections/list.vr", "List<T>.insert List<T>.remove List<T>.split_off List<T>.take_range List<T>.extend_from_slice List<T>.as_ptr List<T>.raw_data_offset"),
        ],
    );
    joined_task::check_both_images(
        module,
        "core.net.quic.connection_sm.handshake_driver.probe_crypto_levels",
        1,
    );
}
