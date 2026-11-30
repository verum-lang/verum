#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

#[test]
fn external_object_store_options_and_metadata_preserve_their_constraints() {
    let module = joined_task::module_with_rosters(
        "mod.vr",
        include_str!("fixtures/storage_contracts.vr"),
        &["text_mutation.symbols", "map_mutable_cursor.symbols", "storage_contracts.symbols"],
    );
    joined_task::check_both_images(module.clone(), "core.probe_storage_options", 1);
    joined_task::check_both_images(module, "core.probe_storage_results", 1);
}

#[test]
fn s3_header_query_and_session_signatures_match_independent_vectors() {
    let module = joined_task::module_with_rosters(
        "mod.vr",
        include_str!("../../../core-tests/storage/s3/signing/unit_test.vr"),
        &["text_mutation.symbols", "map_mutable_cursor.symbols", "s3_signatures.symbols"],
    );
    for name in ["authorization", "presign", "session", "invalid"] {
        joined_task::check_both_images(module.clone(), &format!("core.probe_sigv4_{name}"), 1);
    }
}

#[test]
fn http_transport_receives_request_fields_and_the_optional_owned_body() {
    let module = joined_task::module_with_rosters(
        "mod.vr",
        include_str!("../../../core-tests/net/http/request_parts_test.vr"),
        &["text_mutation.symbols", "http_request_parts.symbols"],
    );
    joined_task::check_both_images(module, "core.probe_request", 1);
}

#[test]
fn s3_transport_receives_signed_targets_and_object_store_propagates_service_results() {
    let module = joined_task::module_with_rosters(
        "mod.vr",
        include_str!("../../../core-tests/storage/s3/client/unit_test.vr"),
        &[
            "text_mutation.symbols", "map_mutable_cursor.symbols", "storage_contracts.symbols",
            "s3_signatures.symbols", "http_request_parts.symbols", "s3_client.symbols",
        ],
    );
    for name in ["put", "read_and_list", "presigned_target"] {
        joined_task::check_both_images(module.clone(), &format!("core.probe_s3_{name}"), 1);
    }
}
