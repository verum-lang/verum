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

#[test]
fn listener_authenticates_the_rfc9001_client_initial_before_creating_a_session() {
    // RFC 9001 Appendix A.2 supplies the complete 1200-byte protected datagram.
    let packet = include_bytes!("fixtures/rfc9001_client_initial.bin");
    let bytes = packet.map(|byte| byte.to_string()).join(",");
    let probe = format!(
        "{}\nfn probe_first_initial() -> Int {{ check_first_initial([{bytes}]) }}",
        include_str!("fixtures/quic_first_initial.vr")
    );
    let manifest = concat!(
        include_str!("fixtures/tls13_record_vectors.symbols"),
        include_str!("fixtures/quic_retry.symbols"),
    );
    let module = joined_task::module_from_units(
        manifest,
        "net/quic/transport/listener.vr",
        &probe,
        &[
            ("net/quic/transport/listener.vr", "open_client_initial mount:InboundPacket mount:parse_long_packet"),
            ("net/quic/connection_sm/rx.vr", "InboundPacket InboundLongPacket InboundShortPacket RxError parse_long_packet parse_version_negotiation unprotect_header slice_of InboundLongPacket.packet_number InboundLongPacket.consumed InboundLongPacket.payload mount:ConnectionId mount:MAX_CID_LEN mount:List mount:LongPacketType mount:QuicSpaceKeys mount:quic_decode mount:decode_packet_number mount:qv"),
            ("net/quic/version.vr", "VERSION_NEGOTIATION VERSION_2 is_supported"),
            ("net/quic/packet.vr", "LongPacketType LongPacketType.from_bits decode_packet_number"),
            ("encoding/varint.vr", "VarintError VarintErrorKind VarintError.new quic_decode QUIC_VARINT_MAX"),
            ("net/quic/connection_sm/aead.vr", "QuicSpaceKeys.header_mask"),
            ("net/quic/crypto/header_protection.vr", "HpMask compute_hp_mask"),
            ("base/memory.vr", "Shared<T>.get"),
            ("intrinsics/arithmetic.vr", "normalize_wrapping_word"),
        ],
    );
    joined_task::check_both_images(module, "core.net.quic.transport.listener.probe_first_initial", 1);
}
