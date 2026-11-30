//! Source collection constructors allocate their declared backing storage.
#![cfg(feature = "codegen")]

use verum_fast_parser::Parser;
use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
use verum_vbc::module::VbcModule;
use verum_vbc::types::TypeId;

fn collection_declaration(owner: &str, name: &str) -> VbcModule {
    let source = format!("module {owner}; public type {name}<T> is {{ storage: *mut T }};");
    let ast = Parser::new(&source).parse_module().unwrap();
    let image = VbcCodegen::with_config(CodegenConfig::new(owner))
        .compile_module(&ast)
        .unwrap();
    verum_vbc::deserialize::deserialize_module(
        &verum_vbc::serialize::serialize_module(&image).unwrap(),
    )
    .unwrap()
}

fn storage_id(image: &VbcModule, owner: &str, name: &str) -> TypeId {
    image
        .types
        .iter()
        .find(|ty| {
            ty.origin_module.and_then(|id| image.get_string(id)) == Some(owner)
                && image.get_string(ty.name).and_then(|n| n.rsplit('.').next()) == Some(name)
        })
        .expect("archive retains the source declaration")
        .id
}

#[test]
fn separate_consumers_keep_source_storage_for_standard_and_shadowing_collections() {
    for (name, owner, reserved) in [
        ("List", "core.collections.list", TypeId::LIST),
        ("Map", "core.collections.map", TypeId::MAP),
        ("Set", "core.collections.set", TypeId::SET),
    ] {
        for declaring_owner in [owner, "example.collections"] {
            let library = collection_declaration(declaring_owner, name);
            assert_ne!(storage_id(&library, declaring_owner, name), reserved);
            let mut eager = VbcCodegen::with_config(CodegenConfig::new("app"));
            eager.import_archive_module_types(&library);
            let imported = eager.finalize_module_from_state().unwrap();
            assert_ne!(
                storage_id(&imported, declaring_owner, name),
                reserved,
                "bulk import of {declaring_owner}.{name}"
            );
            let source = format!(
                "module app; mount {declaring_owner}.{name}; type Holder is {{ values: {name}<Int> }};"
            );
            let consumer = Parser::new(&source).parse_module().unwrap();
            let mut bootstrap = VbcCodegen::with_config(CodegenConfig::new("app"));
            bootstrap
                .import_bootstrap_nominal_dependencies(&[&consumer], &[&library])
                .unwrap();
            let imported = bootstrap.finalize_module_from_state().unwrap();
            assert_ne!(
                storage_id(&imported, declaring_owner, name),
                reserved,
                "bootstrap import of {declaring_owner}.{name}"
            );
        }
    }
}
