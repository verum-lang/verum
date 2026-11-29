//! Response payloads cross module and wire boundaries with their field policy.
#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

use verum_vbc::{types::DeclaredFieldVisibility as Policy, VbcModule};

fn check_visibility(module: &VbcModule, owner: &str, name: &str, field_name: &str, policy: Policy) {
    let record = module
        .types
        .iter()
        .find(|ty| {
            ty.origin_module.and_then(|id| module.get_string(id)) == Some(owner)
                && module
                    .get_string(ty.name)
                    .and_then(|name| name.rsplit('.').next())
                    == Some(name)
        })
        .unwrap_or_else(|| panic!("missing {owner}.{name}"));
    let field = record
        .fields
        .iter()
        .find(|field| module.get_string(field.name) == Some(field_name))
        .unwrap_or_else(|| panic!("missing {owner}.{name}.{field_name}"));
    assert_eq!(
        field.declared_visibility,
        Some(policy),
        "{owner}.{name}.{field_name}"
    );
}

#[test]
fn response_fields_and_trailers_round_trip_in_order() {
    let manifest = concat!(
        include_str!("fixtures/h3_settings.symbols"),
        include_str!("fixtures/h3_response.symbols")
    );
    let module = joined_task::module_from_units(
        manifest,
        "net/h3/connection.vr",
        include_str!("fixtures/h3_response.vr"),
        &[],
    );
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for image in [module, wire] {
        for field in ["status", "headers", "body", "trailers"] {
            check_visibility(
                &image,
                "core.net.h3.request",
                "H3Response",
                field,
                Policy::Public,
            );
        }
        for field in ["name", "value"] {
            check_visibility(
                &image,
                "core.net.h3.qpack.decoder",
                "QpackHeaderField",
                field,
                Policy::Public,
            );
        }
        check_visibility(
            &image,
            "core.net.h3.connection",
            "H3Connection",
            "next_bidi_stream_id",
            Policy::Private,
        );
        let functions = [
            "core.net.h3.connection.probe_response_frames",
            "core.net.h3.connection.probe_returned_response",
        ]
        .map(|name| image.find_function_by_name(name).unwrap());
        let mut vm = verum_vbc::interpreter::Interpreter::try_new_validated(image.into()).unwrap();
        vm.run_global_ctors().unwrap();
        for id in functions {
            assert_eq!(vm.execute_function(id).unwrap().try_as_i64(), Some(1));
        }
    }
}
