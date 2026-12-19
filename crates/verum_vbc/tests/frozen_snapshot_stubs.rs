//! Regression tests for T5581 (M2B Step 1): frozen-snapshot Stage-1 stub
//! preservation (`drop_fn`/`clone_fn`, protocol slots, `impl_method_for_receiver`),
//! deterministic per-unit Stage-5 sub-bands, and `deserialize_archive_member_validated`
//! round-trip fidelity for `.vbcm` per-module caching.

#![cfg(feature = "codegen")]

use verum_fast_parser::FastParser;
use verum_vbc::{
    codegen::{CodegenConfig, FunctionInfo, ItemFailurePolicy, VbcCodegen},
    deserialize::{deserialize_archive_member_validated, deserialize_module_validated},
    module::{FunctionId, VbcModule},
    serialize::serialize_archive_member,
    stub_ranges::{STAGE1_BASE, STAGE5_UNIT_SLOTS, stage5_unit_base},
};

fn parse(source: &str) -> verum_ast::Module {
    FastParser::new()
        .parse_module_str(source, verum_ast::FileId::new(0))
        .expect("valid Verum source")
}

fn make_stub(id: FunctionId, param_count: usize) -> FunctionInfo {
    FunctionInfo {
        id,
        param_count,
        ..FunctionInfo::default()
    }
}

#[test]
fn t5581_stage5_unit_subbands_are_disjoint_and_deterministic() {
    let base0 = stage5_unit_base(0);
    let base1 = stage5_unit_base(1);
    let base586 = stage5_unit_base(586);
    assert_eq!(base0 - base1, STAGE5_UNIT_SLOTS);
    assert_eq!(base0 - base586, 586 * STAGE5_UNIT_SLOTS);
    assert!(verum_vbc::stub_ranges::in_stage5(base0));
    assert!(verum_vbc::stub_ranges::in_stage5(base586 - (STAGE5_UNIT_SLOTS - 1)));
}

#[test]
fn t5581_archive_member_validated_roundtrips_imported_externals_and_rejects_corruption() {
    // Compile a producer interface and a consumer calling a Stage-1 stub from
    // that producer, producing a module with an ExternalTarget::Imported call.
    let provider_src = parse(
        r#"
        module core.sample.provider;
        public type Boxed is { value: Int };
        implement Boxed {
            public fn make(v: Int) -> Boxed { Boxed { value: v } }
        }
        "#,
    );
    let consumer_src = parse(
        r#"
        module core.sample.consumer;
        mount core.sample.provider.Boxed;
        public fn build(v: Int) -> Boxed { Boxed.make(v) }
        "#,
    );

    let mut iface_cg = VbcCodegen::with_config(CodegenConfig::new("core"));
    let iface = iface_cg
        .collect_owned_declaration_interface_with_blankets(
            &[("core.sample.provider", &provider_src)],
            true,
        )
        .expect("declaration interface");

    // Pre-register a Stage-1 stub for Boxed.make in the consumer (simulating
    // frozen BootstrapDeclarationSnapshot before Step 4).
    let stub_id = FunctionId(STAGE1_BASE);
    let mut consumer_cg = VbcCodegen::with_config(
        CodegenConfig::new("core.sample.consumer").with_stage5_base(stage5_unit_base(7)),
    );
    let mut stub_info = make_stub(stub_id, 1);
    stub_info.has_source_body = true;
    stub_info.parent_type_name = Some("Boxed".into());
    stub_info.return_type_name = Some("Boxed".into());
    consumer_cg
        .ctx_mut()
        .functions
        .insert("core.sample.provider.Boxed.make".into(), stub_info.clone());
    consumer_cg
        .ctx_mut()
        .functions
        .insert("Boxed.make".into(), stub_info);
    consumer_cg
        .import_owned_bootstrap_nominal_dependencies_with_resolver(
            &[("core.sample.consumer", &consumer_src)],
            &[&iface],
            |_| None,
        )
        .expect("import nominal dependencies");
    consumer_cg
        .collect_owned_unit_declarations(&[("core.sample.consumer", &consumer_src)])
        .expect("declarations");
    consumer_cg.resolve_pending_imports();
    consumer_cg
        .compile_owned_unit_items(&[("core.sample.consumer", &consumer_src)], ItemFailurePolicy::Strict)
        .expect("compile bodies");
    let compiled: VbcModule = consumer_cg
        .finalize_module_from_state()
        .expect("finalize archive member");

    let bytes1 = serialize_archive_member(&compiled).expect("serialize archive member");
    // Executable validator must reject unresolved imported call targets.
    assert!(
        deserialize_module_validated(&bytes1).is_err(),
        "executable validator must reject archive member with imported call target"
    );
    // Archive-member validator must accept it and round-trip byte-for-byte.
    let reloaded =
        deserialize_archive_member_validated(&bytes1).expect("archive member validator accepts");
    let bytes2 = serialize_archive_member(&reloaded).expect("re-serialize archive member");
    assert_eq!(bytes1, bytes2, "archive member round-trip must be byte-for-byte identical");

    // Negative control: flipping 1 byte in bytecode/body must fail hash check.
    let mut corrupted = bytes1.clone();
    let mid = corrupted.len() / 2;
    corrupted[mid] ^= 0xFF;
    assert!(
        deserialize_archive_member_validated(&corrupted).is_err(),
        "corrupted archive member bytes must fail validation"
    );
}

#[test]
fn t5581_named_stage1_drop_and_clone_stubs_survive_build_module() {
    let protocols_src = parse(
        r#"
        module core.base.protocols;
        public type Drop is protocol {
            fn drop(&mut self);
        };
        public type Clone is protocol {
            fn clone(&self) -> Self;
        };
        "#,
    );
    let provider_src = parse(
        r#"
        module core.sample.resource;
        mount core.base.protocols.{Drop, Clone};
        public type Resource is { id: Int };
        implement Drop for Resource {
            fn drop(&mut self) {}
        }
        implement Clone for Resource {
            fn clone(&self) -> Resource { Resource { id: self.id } }
        }
        "#,
    );
    let consumer_src = parse(
        r#"
        module core.sample.user;
        mount core.sample.resource.Resource;
        public fn touch(r: Resource) -> Int { r.id }
        "#,
    );

    let mut iface_cg = VbcCodegen::with_config(CodegenConfig::new("core"));
    let iface = iface_cg
        .collect_owned_declaration_interface_with_blankets(
            &[
                ("core.base.protocols", &protocols_src),
                ("core.sample.resource", &provider_src),
            ],
            true,
        )
        .expect("declaration interface");

    // Seed frozen Stage-1 stubs for Resource.drop and Resource.clone.
    let drop_stub = FunctionId(STAGE1_BASE - 10);
    let clone_stub = FunctionId(STAGE1_BASE - 11);
    let mut consumer_cg = VbcCodegen::with_config(CodegenConfig::new("core.sample.user"));
    let mut drop_info = make_stub(drop_stub, 1);
    drop_info.has_source_body = true;
    drop_info.param_names = vec!["self".into()];
    drop_info.parent_type_name = Some("Resource".into());
    drop_info.takes_self_mut_ref = true;
    let mut clone_info = make_stub(clone_stub, 1);
    clone_info.has_source_body = true;
    clone_info.param_names = vec!["self".into()];
    clone_info.parent_type_name = Some("Resource".into());
    clone_info.return_type_name = Some("Resource".into());
    consumer_cg
        .ctx_mut()
        .functions
        .insert("core.sample.resource.Resource.drop".into(), drop_info);
    consumer_cg
        .ctx_mut()
        .functions
        .insert("core.sample.resource.Resource.clone".into(), clone_info);

    consumer_cg
        .import_owned_bootstrap_nominal_dependencies_with_resolver(
            &[("core.sample.user", &consumer_src)],
            &[&iface],
            |_| None,
        )
        .expect("import nominal dependencies");
    consumer_cg
        .collect_owned_unit_declarations(&[("core.sample.user", &consumer_src)])
        .expect("declarations");
    consumer_cg.resolve_pending_imports();
    consumer_cg
        .compile_owned_unit_items(&[("core.sample.user", &consumer_src)], ItemFailurePolicy::Strict)
        .expect("compile bodies");
    let compiled = consumer_cg
        .finalize_module_from_state()
        .expect("finalize user module");

    let resource = compiled
        .types
        .iter()
        .find(|t| compiled.strings.get(t.name) == Some("Resource"))
        .expect("Resource type descriptor imported");
    assert_eq!(
        resource.drop_fn,
        Some(drop_stub.0),
        "named Stage-1 drop_fn stub must survive build_module"
    );
    assert_eq!(
        resource.clone_fn,
        Some(clone_stub.0),
        "named Stage-1 clone_fn stub must survive build_module"
    );
    assert!(
        compiled
            .external_function_names
            .iter()
            .any(|(fid, _)| *fid == drop_stub),
        "external_function_names must carry drop_fn stub name"
    );
    assert!(
        compiled
            .external_function_names
            .iter()
            .any(|(fid, _)| *fid == clone_stub),
        "external_function_names must carry clone_fn stub name"
    );
}
