//! Compare both directions of the TLS record layer with independent AEAD vectors.
#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

#[test]
fn nested_tls_length_writers_propagate_the_checked_inner_length() {
    let probe = r#"
fn probe_length_writer() -> Int {
    let mut bytes: List<Byte> = [];
    let ok = vec_u16(&mut bytes, |outer| {
        vec_u8(outer, |inner| { put_u8(inner, 0x17_u8); Result.Ok(()) })?;
        Result.Ok(())
    });
    if !(ok is Result.Ok(_)) || bytes.len() != 4 || bytes[0] != 0 || bytes[1] != 2
        || bytes[2] != 1 || bytes[3] != 0x17_u8 { return 0; }
    let refused = vec_u16(&mut bytes, |outer| {
        vec_u8(outer, |inner| {
            let mut i = 0;
            while i < 256 { put_u8(inner, 0_u8); i = i + 1; }
            Result.Ok(())
        })?;
        Result.Ok(())
    });
    if refused is Result.Err(CodecError.Overflow) { 1 } else { 0 }
}
"#;
    let module = joined_task::module_from_units(
        include_str!("fixtures/tls13_record_vectors.symbols"),
        "net/tls13/handshake/codec.vr",
        probe,
        &[("net/tls13/handshake/codec.vr", "CodecError TlsVectorPrefix TlsVectorPrefix.u8 TlsVectorPrefix.u16 TlsVectorPrefix.finish vec_u8 vec_u16 put_u8 put_u16")],
    );
    joined_task::check_both_images(module, "core.net.tls13.handshake.codec.probe_length_writer", 1);
}

#[test]
fn snapshots_leave_both_running_tls_transcript_hashes_usable() {
    let module = joined_task::module_from_units(
        include_str!("fixtures/tls13_record_vectors.symbols"),
        "net/tls13/handshake/transcript.vr",
        include_str!("fixtures/tls13_transcript.vr"),
        &[
            ("net/tls13/handshake/transcript.vr", "Transcript Transcript.new Transcript.append Transcript.snapshot"),
            ("net/tls13/cipher_suite.vr", "Clone@HashKind.clone HashKind.output_len"),
            ("hash/crypto/sha256.vr", "Sha256.fork"),
        ],
    );
    for hash in ["sha256", "sha384"] {
        let function = format!("core.net.tls13.handshake.transcript.probe_{hash}_transcript");
        joined_task::check_both_images(module.clone(), &function, 1);
    }
}

#[test]
fn authenticated_records_match_two_sequence_numbers_and_refuse_modified_tags() {
    let module = joined_task::module_with_source_probes(
        include_str!("fixtures/tls13_record_vectors.symbols"),
        &[
            ("mod.vr", include_str!("fixtures/tls13_record_vectors.vr")),
            (
                "net/tls13/keyschedule/schedule.vr",
                include_str!("fixtures/tls13_application_traffic.vr"),
            ),
        ],
        &[],
    );
    for function in [
        "core.probe_aes128",
        "core.probe_aes256",
        "core.probe_chacha",
        "core.net.tls13.keyschedule.schedule.probe_application_keys",
        "core.net.tls13.keyschedule.schedule.probe_unusable_traffic",
        "core.net.tls13.keyschedule.schedule.probe_wide_keys",
    ] {
        joined_task::check_both_images(module.clone(), function, 1);
    }
}
