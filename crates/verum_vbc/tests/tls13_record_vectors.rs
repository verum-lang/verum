//! Compare both directions of the TLS record layer with independent AEAD vectors.
#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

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
