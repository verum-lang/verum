//! T4579 declaration-reader round-trip: verify that checked
//! `SharedReceiverMappers` (both indexed comprehensions and genuine `List.push`)
//! and `PayloadOnlyInputs` (selected named callbacks) survive VBC serialization
//! and archive publication with stripped bodies, and behave identically in
//! eager and lazy consumers.
use super::*;

pub(super) const LIST_SOURCE: &str = r#"
    module core.collections.list;
    public type List<T> is { ptr: &unsafe T, len: Int, cap: Int };
    implement<T> List<T> {
        public fn new() -> List<T> { panic("stub") }
        public fn with_capacity(cap: Int) -> List<T> { panic("stub") }
        public fn len(&self) -> Int { self.len }
        public fn as_slice(&self) -> &[T] { &self[..] }
        public fn push(&mut self, value: T) { panic("stub") }
    }
"#;

const MESH_SOURCE: &str = r#"
    module archive.equalities;
    mount core.collections.list.List;

    public type ActorState is {
        public value: Int,
        public external: &Int,
    };

    public type ActorHandle<A> is {
        public rank: Int,
        public state: A,
    };

    public type ActorMesh<A> is {
        public tag: Int,
        public handles: List<ActorHandle<A>>,
    };

    implement<A> ActorMesh<A> {
        public fn map_comprehension<R, F: fn(&A) -> R>(&self, f: F) -> List<R> {
            [f(&self.handles[i].state) for i in 0..self.handles.len()]
        }

        public fn map_slice_comprehension<R, F: fn(&A) -> R>(&self, f: F) -> List<R> {
            let handles: &[ActorHandle<A>] = self.handles.as_slice();
            [f(&handles[i].state) for i in 0..handles.len()]
        }

        public fn map_push<R, F: fn(&A) -> R>(&self, f: F) -> List<R> {
            let mut out: List<R> = List.new();
            for i in 0..self.handles.len() {
                out.push(f(&self.handles[i].state));
            }
            out
        }

        public fn map_slice_push<R, F: fn(&A) -> R>(&self, f: F) -> List<R> {
            let handles: &[ActorHandle<A>] = self.handles.as_slice();
            let mut out: List<R> = List.with_capacity(handles.len());
            for i in 0..handles.len() {
                out.push(f(&handles[i].state));
            }
            out
        }

        public fn map_leaking_self<F: fn(&A) -> &Int>(&self, f: F) -> List<&Int> {
            let mut out: List<&Int> = List.new();
            out.push(&self.tag);
            for i in 0..self.handles.len() {
                out.push(f(&self.handles[i].state));
            }
            out
        }
    }

    public fn borrow_value(s: &ActorState) -> &Int { &s.value }
    public fn read_external(s: &ActorState) -> &Int { s.external }
"#;

const CLIENT_PREFIX: &str = "module archive.client;
    mount core.collections.list.List;
    mount archive.equalities.{ActorState, ActorHandle, ActorMesh, borrow_value, read_external};";

#[test]
fn indexed_mapper_and_callback_origins_survive_archived_declaration_reader() {
    use verum_ast::source_signature::{
        SharedReceiverMapper, capture_source_signature, checked_payload_only_inputs,
        checked_shared_receiver_mappers, set_checked_payload_only_inputs,
        validate_source_signature,
    };
    use verum_modules::{
        ModuleId, ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module,
    };

    let list_ast = parse(LIST_SOURCE);
    let mut mesh_ast = parse(MESH_SOURCE);

    // Check `mesh_ast` against `core.collections.list` in source so
    // `commit_resolved_call_targets` attaches checked evidence predicates.
    let mut registry = ModuleRegistry::new();
    let list_id = ModuleId::new(1);
    let list_path = ModulePath::from_str("core.collections.list");
    let mut list_info = ModuleInfo::new(
        list_id,
        list_path.clone(),
        list_ast.clone(),
        list_ast.file_id,
        LIST_SOURCE.into(),
    );
    list_info.exports = extract_exports_from_module(&list_ast, list_id, &list_path).unwrap();
    registry.register(list_info);

    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_module_registry_direct(registry);
    checker.set_current_module_path(OWNER);
    let mut failed = List::new();
    let prepared = checker.with_prepared_module(&mesh_ast, |checker| {
        for item in &mesh_ast.items {
            if let Err(error) = checker.check_item(item) {
                failed.push(error);
            }
        }
    });
    failed.extend(prepared);
    failed.extend(checker.take_deferred_errors());
    assert!(
        failed.is_empty()
            && checker.diagnostic_sources().is_empty()
            && checker.diagnostics().iter().all(|d| !d.is_error()),
        "provider check failed: {failed:?} {:?}",
        checker.diagnostics()
    );
    checker.commit_resolved_call_targets(&mut mesh_ast);

    let expected_mapper = SharedReceiverMapper {
        callback: 0,
        argument: 0,
    };
    let mut verified_methods = 0usize;
    let mut verified_fns = 0usize;
    for item in &mesh_ast.items {
        match &item.kind {
            verum_ast::ItemKind::Impl(block) => {
                for impl_item in &block.items {
                    let verum_ast::decl::ImplItemKind::Function(func) = &impl_item.kind else {
                        continue;
                    };
                    match func.name.as_str() {
                        "map_comprehension"
                        | "map_slice_comprehension"
                        | "map_push"
                        | "map_slice_push" => {
                            assert_eq!(
                                checked_shared_receiver_mappers(func),
                                Some(std::slice::from_ref(&expected_mapper)),
                                "method {} missing SharedReceiverMappers",
                                func.name.name
                            );
                            // Malformed predicates (including wire-tampered empty/duplicate/out-of-range
                            // entries) must be rejected by signature validation.
                            for bad in [
                                List::new(),
                                List::from_iter([expected_mapper, expected_mapper]),
                                List::from_single(SharedReceiverMapper {
                                    callback: 1,
                                    argument: 0,
                                }),
                                List::from_single(SharedReceiverMapper {
                                    callback: 0,
                                    argument: 2,
                                }),
                            ] {
                                let mut malformed = capture_source_signature(func, true).unwrap();
                                let clause = malformed.generic_where_clause.as_mut().unwrap();
                                let pred = clause
                                    .predicates
                                    .iter_mut()
                                    .find(|p| {
                                        matches!(
                                            p.kind,
                                            verum_ast::ty::WherePredicateKind::SharedReceiverMappers(_)
                                        )
                                    })
                                    .unwrap();
                                pred.kind =
                                    verum_ast::ty::WherePredicateKind::SharedReceiverMappers(bad);
                                assert!(
                                    validate_source_signature(&malformed, true).is_err(),
                                    "malformed SharedReceiverMappers accepted for {}",
                                    func.name.name
                                );
                            }
                            verified_methods += 1;
                        }
                        "map_leaking_self" => {
                            assert_eq!(
                                checked_shared_receiver_mappers(func),
                                None,
                                "map_leaking_self must NOT publish SharedReceiverMappers"
                            );
                            verified_methods += 1;
                        }
                        _ => {}
                    }
                }
            }
            verum_ast::ItemKind::Function(func) => match func.name.as_str() {
                "read_external" => {
                    assert_eq!(checked_payload_only_inputs(func), Some(&[0u16][..]));
                    let mut malformed = capture_source_signature(func, false).unwrap();
                    set_checked_payload_only_inputs(&mut malformed, &[1]);
                    assert!(validate_source_signature(&malformed, false).is_err());
                    verified_fns += 1;
                }
                "borrow_value" => {
                    assert_eq!(checked_payload_only_inputs(func), None);
                    verified_fns += 1;
                }
                _ => {}
            },
            _ => {}
        }
    }
    assert_eq!(verified_methods, 5);
    assert_eq!(verified_fns, 2);

    // Build archive containing BOTH `core.collections.list` and `archive.equalities`.
    let list_module = VbcCodegen::with_config(CodegenConfig::new("core.collections.list"))
        .collect_declaration_interface(&[&list_ast])
        .unwrap();
    let mut list_archive_builder = ArchiveBuilder::new();
    list_archive_builder
        .add_module("core.collections.list", &list_module, &[])
        .unwrap();
    let list_archive = list_archive_builder.finish();

    for interface in [true, false] {
        let mut generator = VbcCodegen::with_config(CodegenConfig::new(OWNER));
        verum_compiler::archive_ctx_loader::ArchiveCtxCache::new(&list_archive)
            .apply_lazy_with_types(&mut generator, &mesh_ast, &[])
            .unwrap();
        let mesh_image = if interface {
            generator.collect_declaration_interface(&[&mesh_ast])
        } else {
            generator.collect_unit_declarations(&[&mesh_ast]).unwrap();
            generator
                .compile_unit_items(&[&mesh_ast], verum_vbc::codegen::ItemFailurePolicy::Strict)
                .unwrap();
            generator.finalize_module_from_state()
        }
        .unwrap();

        let wire = verum_vbc::serialize::serialize_module(&mesh_image).unwrap();
        let decoded = verum_vbc::deserialize::deserialize_module_validated(&wire).unwrap();

        // Version gating: older readers (< 2.150) reject the new predicates.
        for mut bytes in [
            wire,
            verum_vbc::serialize::serialize_archive_member(&mesh_image).unwrap(),
        ] {
            let previous = verum_vbc::format::SHARED_RECEIVER_MAPPERS_VERSION - 1;
            bytes[6..8].copy_from_slice(&previous.to_le_bytes());
            let error = verum_vbc::deserialize::deserialize_module(&bytes).unwrap_err();
            assert!(
                error.to_string().contains("2.150"),
                "expected 2.150 version rejection, got: {error}"
            );
        }

        let mut builder = ArchiveBuilder::new();
        builder
            .add_module("core.collections.list", &list_module, &[])
            .unwrap();
        builder.add_module(OWNER, &decoded, &[]).unwrap();
        let mut archive_bytes = List::new();
        write_archive(&builder.finish(), &mut archive_bytes).unwrap();
        let archive = read_archive(std::io::Cursor::new(archive_bytes.as_slice())).unwrap();
        let metadata = archive_to_core_metadata(&archive).unwrap();
        let metadata = verum_types::core_metadata::decode_metadata(
            &verum_types::core_metadata::encode_metadata(&metadata).unwrap(),
        )
        .unwrap();

        for eager in [false, true] {
            for collector in [
                "map_comprehension",
                "map_slice_comprehension",
                "map_push",
                "map_slice_push",
            ] {
                let mut cases: Vec<(&str, String, Option<&str>)> = vec![
                    (
                        "escape closure",
                        format!(
                            "fn escape(ext: &Int) -> &Int {{
                                let mesh = ActorMesh {{ tag: 1, handles: [ActorHandle {{ rank: 0, state: ActorState {{ value: 7, external: ext }} }}] }};
                                let refs = mesh.{collector}(|s| &s.value);
                                refs[0]
                            }}"
                        ),
                        Some("E312"),
                    ),
                    (
                        "escape opaque callback",
                        format!(
                            "fn escape(ext: &Int, f: fn(&ActorState) -> &Int) -> &Int {{
                                let mesh = ActorMesh {{ tag: 1, handles: [ActorHandle {{ rank: 0, state: ActorState {{ value: 7, external: ext }} }}] }};
                                let refs = mesh.{collector}(f);
                                refs[0]
                            }}"
                        ),
                        Some("E312"),
                    ),
                    (
                        "live read",
                        format!(
                            "fn read_live(ext: &Int) -> Int {{
                                let mesh = ActorMesh {{ tag: 1, handles: [ActorHandle {{ rank: 0, state: ActorState {{ value: 7, external: ext }} }}] }};
                                let refs = mesh.{collector}(|s| &s.value);
                                *refs[0]
                            }}"
                        ),
                        None,
                    ),
                    (
                        "external closure",
                        format!(
                            "fn keep_ext(ext: &Int) -> &Int {{
                                let mesh = ActorMesh {{ tag: 1, handles: [ActorHandle {{ rank: 0, state: ActorState {{ value: 7, external: ext }} }}] }};
                                let refs = mesh.{collector}(|s| s.external);
                                refs[0]
                            }}"
                        ),
                        None,
                    ),
                    (
                        "local stored ref rejected via closure",
                        format!(
                            "fn escape_local() -> &Int {{
                                let local = 42;
                                let mesh = ActorMesh {{ tag: 1, handles: [ActorHandle {{ rank: 0, state: ActorState {{ value: 7, external: &local }} }}] }};
                                let refs = mesh.{collector}(|s| s.external);
                                refs[0]
                            }}"
                        ),
                        Some("E312"),
                    ),
                ];
                // Body-free interface archives carry no executable bytecode, so
                // `CoreMetadata.synchronous_bodies` certifies archived free
                // callbacks (`read_external`, `borrow_value`) when compiled
                // bytecode is present (`interface=false`).
                if !interface {
                    cases.push((
                        "escape archived borrow_value",
                        format!(
                            "fn escape(ext: &Int) -> &Int {{
                                let mesh = ActorMesh {{ tag: 1, handles: [ActorHandle {{ rank: 0, state: ActorState {{ value: 7, external: ext }} }}] }};
                                let refs = mesh.{collector}(borrow_value);
                                refs[0]
                            }}"
                        ),
                        Some("E312"),
                    ));
                    cases.push((
                        "external archived read_external",
                        format!(
                            "fn keep_ext_named(ext: &Int) -> &Int {{
                                let mesh = ActorMesh {{ tag: 1, handles: [ActorHandle {{ rank: 0, state: ActorState {{ value: 7, external: ext }} }}] }};
                                let refs = mesh.{collector}(read_external);
                                refs[0]
                            }}"
                        ),
                        None,
                    ));
                    cases.push((
                        "local stored ref rejected via archived read_external",
                        format!(
                            "fn escape_local() -> &Int {{
                                let local = 42;
                                let mesh = ActorMesh {{ tag: 1, handles: [ActorHandle {{ rank: 0, state: ActorState {{ value: 7, external: &local }} }}] }};
                                let refs = mesh.{collector}(read_external);
                                refs[0]
                            }}"
                        ),
                        Some("E312"),
                    ));
                }
                for (case, client, expected_code) in cases {
                    let failures = consumer_errors(
                        &metadata,
                        &format!("{CLIENT_PREFIX} {client}"),
                        eager,
                    );
                    match expected_code {
                        None => assert!(
                            failures.is_empty(),
                            "{collector} / {case} (interface={interface} eager={eager}): {failures:#?}"
                        ),
                        Some(code) => assert!(
                            failures.iter().any(|e| e.starts_with(code))
                                && failures.iter().all(|e| !e.starts_with("E400")),
                            "{collector} / {case} (interface={interface} eager={eager}) expected pure {code}, got: {failures:#?}"
                        ),
                    }
                }
            }

            // Negative control: archived `map_leaking_self` MUST still reject E312 even with an external callback.
            for cb in if interface { vec!["|s| s.external"] } else { vec!["|s| s.external", "read_external"] } {
                let leaking = consumer_errors(
                    &metadata,
                    &format!(
                        "{CLIENT_PREFIX} fn escape(ext: &Int) -> &Int {{
                            let mesh = ActorMesh {{ tag: 1, handles: [ActorHandle {{ rank: 0, state: ActorState {{ value: 7, external: ext }} }}] }};
                            let refs = mesh.map_leaking_self({cb});
                            refs[0]
                        }}"
                    ),
                    eager,
                );
                assert!(
                    leaking.iter().any(|e| e.starts_with("E312"))
                        && leaking.iter().all(|e| !e.starts_with("E400")),
                    "map_leaking_self({cb}) (interface={interface} eager={eager}) must reject pure E312; got: {leaking:#?}"
                );
            }
        }
    }
}
