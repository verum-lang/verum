#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

#[test]
fn tagged_frames_keep_the_consumed_length_and_leave_the_remainder() {
    let test = include_str!("../../../core-tests/database/postgres/wire/frame/unit_test.vr");
    let probe = format!(
        "{test}\nfn probe_frames() -> Int {{
        consumes_one_complete_frame_and_preserves_the_following_bytes(); 73
    }}"
    );
    let module = joined_task::module_with_units(
        "database/postgres/wire/frame.vr",
        &probe,
        &[(
            "database/postgres/wire/frame.vr",
            "try_parse_tagged PgFrameError TaggedReadOutcome TaggedReadOutcome.into_parts PgFrame PgFrame.tag PgFrame.payload",
        )],
    );
    joined_task::check_both_images(module, "core.database.postgres.wire.frame.probe_frames", 73);
}

#[test]
fn frontend_messages_preserve_their_complete_wire_representation() {
    let test = include_str!("../../../core-tests/database/postgres/wire/frontend/unit_test.vr");
    let probe = format!(
        "{test}\nfn probe_requests() -> Int {{
        ssl_and_cancel_requests_preserve_codes_and_keys_in_network_order();
        startup_preserves_default_and_optional_parameters();
        parse_and_bind_preserve_oids_formats_empty_values_and_null();
        control_messages_preserve_tags_and_payloads();
        73
    }}"
    );
    let module = joined_task::module_with_units(
        "database/postgres/wire/frontend.vr",
        &probe,
        &[
            ("collections/mod.vr", "List"),
            ("base/mod.vr", "Text"),
            ("text/text.vr", "Text Text.as_bytes"),
            ("intrinsics/runtime/text.vr", "text_as_bytes"),
            (
                "database/postgres/wire/frontend.vr",
                "StartupParams StartupParams.new StartupParams.with_database StartupParams.with_application_name \
                 StartupParams.with_replication startup ssl_request cancel_request parse bind put_formats \
                 describe_statement describe_portal close_statement close_portal named_object_frame execute \
                 simple_query flush sync terminate copy_done copy_fail sasl_initial_response",
            ),
            (
                "database/postgres/wire/frame.vr",
                "frame_payload",
            ),
            (
                "database/postgres/wire/types.vr",
                "PROTO_V3_0 FE_PARSE FE_BIND FE_DESCRIBE FE_CLOSE FE_EXECUTE FE_QUERY FE_FLUSH FE_SYNC \
                 FE_TERMINATE FE_COPY_DONE FE_COPY_FAIL FE_PASSWORD",
            ),
            (
                "database/common/types.vr",
                "WireBuf WireBuf.new WireBuf.as_bytes WireBuf.put_i32_be WireBuf.put_u32_be WireBuf.put_cstr \
                 WireBuf.put_u16_be WireBuf.put_u8 WireBuf.put_bytes WireBuf.put_lp_bytes",
            ),
        ],
    );
    joined_task::check_both_images(
        module,
        "core.database.postgres.wire.frontend.probe_requests",
        73,
    );
}

#[test]
fn each_postgres_mode_selects_its_transport_and_verification_policy() {
    let probes = [
        (
            "net/tls.vr",
            r#"
            public fn fixture_verifies(config: &TlsConfig) -> Bool {
                config.verify_mode is CertVerifyMode.Full && config.use_system_certs
            }
            public fn fixture_skips_verification(config: &TlsConfig) -> Bool {
                config.verify_mode is CertVerifyMode.None && !config.use_system_certs
            }"#,
        ),
        (
            "database/postgres/connection.vr",
            r#"
            mount core.net.tls.{fixture_verifies, fixture_skips_verification};
            fn check_mode(mode: PgTlsMode, encrypted: Bool, fallback: Bool, verified: Bool) {
                assert_eq(mode.is_encrypted(), encrypted);
                assert_eq(mode.permits_plaintext_fallback(), fallback);
                if !encrypted { return; }
                let pg = PgConfig.new("host", 5432, "user", "password", "db").with_tls(mode);
                let tls = build_tls_config(&pg);
                if verified { assert(fixture_verifies(&tls)); }
                else { assert(fixture_skips_verification(&tls)); }
            }
            fn probe_modes() -> Int {
                check_mode(PtmDisable, false, true, true);
                check_mode(PtmAllow, true, true, false);
                check_mode(PtmRequire, true, false, false);
                check_mode(PtmVerifyCa, true, false, true);
                check_mode(PtmVerifyFull, true, false, true);
                73
            }"#,
        ),
    ];
    let module = joined_task::module_with_source_probes(
        include_str!("fixtures/joined_task.symbols"),
        &probes,
        &[
            ("collections/mod.vr", "List"),
            ("base/mod.vr", "Text"),
            ("text/text.vr", "Text Clone@Text.clone Text.from"),
            ("intrinsics/runtime/text.vr", "text_copy"),
            (
                "security/x509/credential.vr",
                "Certificate PrivateKey KeyType",
            ),
            (
                "net/tls.vr",
                "TlsConfig TlsConfig.client TlsConfig.with_verify_mode TlsConfig.with_system_certs TlsVersion CertVerifyMode",
            ),
            (
                "database/postgres/config.vr",
                "PgConfig PgConfig.new PgConfig.with_tls PgTlsMode PgTlsMode.is_encrypted PgTlsMode.permits_plaintext_fallback",
            ),
            ("database/postgres/connection.vr", "build_tls_config"),
        ],
    );
    joined_task::check_both_images(module, "core.database.postgres.connection.probe_modes", 73);
}
