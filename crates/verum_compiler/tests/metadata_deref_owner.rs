//! The embedded metadata must preserve the nominal owner of Shared's Deref implementation.
use std::sync::Arc;
use verum_common::{Maybe, Text};
use verum_compiler::{
    CompilationPipeline, CompilerOptions, Session,
    embedded_stdlib_metadata::{decode_metadata, runtime_metadata_bytes},
};
use verum_types::core_metadata::CoreMetadata;

fn check_client(metadata: &Arc<CoreMetadata>, source: &str, missing_method: Maybe<&str>) {
    let dir = tempfile::tempdir().unwrap();
    let input = dir.path().join("client.vr");
    std::fs::write(&input, source).unwrap();
    let mut session = Session::new(CompilerOptions {
        input,
        ..Default::default()
    });
    let mut pipeline = CompilationPipeline::new(&mut session);
    pipeline.set_stdlib_metadata(Arc::clone(metadata));
    let checked = pipeline.run_check_only();
    let session = pipeline.session();
    let diagnostics = session.diagnostics();

    // Imports must use projected declarations from this archive in both cases.
    let registry = session.module_registry();
    let registry = registry.read();
    for path in ["core.base.memory", "core.sync.atomic"] {
        let module = registry
            .get_by_path(path)
            .unwrap_or_else(|| panic!("missing {path}"));
        assert!(module.file_id.is_dummy(), "{path} resolved from source");
    }
    if let Some(method) = missing_method {
        assert!(
            session.has_errors(),
            "nonexistent method {method} was accepted"
        );
        assert!(
            diagnostics
                .iter()
                .any(|d| d.is_error() && d.message().contains(method)),
            "expected rejection of {method}, got {diagnostics:?}"
        );
    } else {
        checked.expect("check client against the embedded stdlib");
        assert!(!session.has_errors(), "{diagnostics:?}");
    }
}

#[test]
fn shared_atomic_methods_resolve_from_the_embedded_metadata() {
    let metadata =
        Arc::new(decode_metadata(runtime_metadata_bytes()).expect("coherent embedded metadata"));
    let shared = metadata
        .types
        .get(&Text::from("core.base.memory.Shared"))
        .expect("declaration of core.base.memory.Shared");
    let owner = shared
        .origin_module_path
        .as_ref()
        .unwrap_or(&shared.module_path);
    assert_eq!(owner.as_str(), "core.base.memory");
    assert!(shared.is_public);
    assert!(
        metadata.implementations.iter().any(|implementation| {
            implementation.protocol.as_str() == "Deref"
                && implementation.target_type.as_str() == "Shared"
                && implementation
                    .source_implementation
                    .as_ref()
                    .is_some_and(|source| source.origin_module() == owner.as_str())
        }),
        "Shared lost its declaration-owned Deref implementation"
    );

    let source = r#"
        mount core.base.memory.{Shared};
        mount core.sync.atomic.{AtomicBool, MemoryOrdering};
        fn probe() -> Bool {
            let shared = Shared.new(AtomicBool.new(true));
            let old: Bool = shared.swap(false, MemoryOrdering.SeqCst);
            let value: Bool = shared.load(MemoryOrdering.SeqCst);
            value
        }
    "#;
    check_client(&metadata, source, None);
    let invalid = source.replace(".swap(", ".missing_swap(");
    check_client(&metadata, &invalid, Some("missing_swap"));
}
