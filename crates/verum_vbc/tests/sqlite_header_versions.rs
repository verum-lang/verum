#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

#[test]
fn signed_header_words_preserve_sqlite_pragma_and_schema_semantics() {
    let public_client = concat!(
        include_str!("../../../vcs/specs/L2-standard/database/sqlite/schema_version_api/version_smoke.vr"),
        "\nfn probe_header_versions() -> Int { main(); 1 }",
    );
    let rollover = r#"
        fn probe_cookie_rollover() -> Int {
            let mut words = HeaderCounters {
                schema_version: 2147483647_i32,
                user_version: 17_i32,
                application_id: -9_i32,
            };
            if words.advance_schema() != -2147483648 { return 2; }
            if words.advance_schema() != -2147483647 { return 3; }
            if words.user_version() != 17 || words.application_id() != -9 { return 4; }
            1
        }
    "#;
    let module = joined_task::module_with_source_probes(
        concat!(include_str!("fixtures/joined_task.symbols"), "\n", include_str!("fixtures/sqlite_header_versions.symbols")),
        &[
            ("mod.vr", public_client),
            ("database/sqlite/native/schema_version_api/counters.vr", rollover),
        ],
        &[],
    );
    joined_task::check_both_images(module.clone(), "core.probe_header_versions", 1);
    joined_task::check_both_images(
        module,
        "core.database.sqlite.native.schema_version_api.counters.probe_cookie_rollover",
        1,
    );
}
