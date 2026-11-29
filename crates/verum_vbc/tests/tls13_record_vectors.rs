//! Compare both directions of the TLS record layer with independent AEAD vectors.
#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

#[test]
fn snapshots_leave_both_running_tls_transcript_hashes_usable() {
    let module = joined_task::module_from_units(
        include_str!("fixtures/tls13_record_vectors.symbols"),
        "net/tls13/handshake/transcript.vr",
        include_str!("fixtures/tls13_transcript.vr"),
        &[
            ("net/tls13/handshake/transcript.vr", "Transcript Transcript.new Transcript.append Transcript.snapshot"),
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
