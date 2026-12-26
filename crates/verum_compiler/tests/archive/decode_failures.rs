//! T2178: an unreadable module cannot become a successful partial import.
use super::{ArchiveCtxCache, CtxLoadError, SymbolGraph, populate_ctx_from_archive};
use verum_fast_parser::Parser;
use verum_vbc::{
    VbcError, VbcModule,
    archive::{ArchiveBuilder, VbcArchive},
    codegen::{CodegenConfig, CodegenContext, VbcCodegen},
    module::FunctionDescriptor,
    serialize::serialize_module,
    types::{TypeParamId, TypeRef},
};

#[derive(Clone, Copy, Debug)]
enum Damage {
    LegacyRank2,
    Truncated,
}

fn good_module(name: &str) -> VbcModule {
    let ast = Parser::new("public type Token is { value: Int }; public fn value()->Int { 7 }")
        .parse_module()
        .unwrap();
    VbcCodegen::with_config(CodegenConfig::new(name))
        .compile_module(&ast)
        .unwrap()
}

fn archive(damage: Option<Damage>, compressed: bool, broken_first: bool) -> VbcArchive {
    let mut builder = ArchiveBuilder::new();
    if compressed {
        builder = builder.with_compression();
    }
    let mut broken = VbcModule::new("broken".into());
    let mut callable = FunctionDescriptor::new(broken.intern_string("value"));
    callable.return_type = TypeRef::Rank2Function {
        is_async: false,
        type_param_count: 1,
        params: vec![TypeRef::Generic(TypeParamId(0))],
        return_type: Box::new(TypeRef::Generic(TypeParamId(0))),
        contexts: Default::default(),
    };
    broken.add_function(callable);
    let mut bytes = serialize_module(&broken).unwrap();
    if let Some(damage) = damage {
        // Keep a current header so the reader reaches the damaged payload.
        match damage {
            Damage::LegacyRank2 => {
                let prefix = [0x0c, 1, 0, 1, 0x02, 0, 0];
                let positions: Vec<_> = bytes
                    .windows(prefix.len())
                    .enumerate()
                    .filter_map(|(i, window)| (window == prefix).then_some(i))
                    .collect();
                assert_eq!(positions.len(), 1);
                bytes[positions[0]] = 0x09;
            }
            Damage::Truncated => bytes.truncate(8),
        }
    }
    if !broken_first {
        builder
            .add_module("good", &good_module("good"), &[])
            .unwrap();
    }
    builder.add_module_data("broken", bytes, &[]).unwrap();
    if broken_first {
        builder
            .add_module("good", &good_module("good"), &[])
            .unwrap();
    }
    builder.finish()
}

fn check_error(error: CtxLoadError, damage: Damage) {
    let CtxLoadError::ModuleDecode {
        ref module,
        archive_schema,
        module_schema,
        ref source,
    } = error else {
        panic!("expected a decode failure, got {error}");
    };
    assert_eq!(module, "broken");
    assert_eq!(archive_schema, (1, 0));
    assert_eq!(module_schema, Some((verum_vbc::format::VERSION_MAJOR, verum_vbc::format::VERSION_MINOR)));
    if matches!(damage, Damage::LegacyRank2) {
        assert!(matches!(source.as_ref(), VbcError::InvalidTypeRefTag(0x09)));
    }
    let diagnostic = error.to_string();
    assert!(diagnostic.contains("broken"));
    assert!(diagnostic.contains("VBCA 1.0"));
    assert!(diagnostic.contains(&format!("VBC {}.{}", verum_vbc::format::VERSION_MAJOR, verum_vbc::format::VERSION_MINOR)));
    assert!(std::error::Error::source(&error).is_some());
}

fn consumer() -> verum_ast::Module {
    Parser::new(
        "mount good.value; mount broken.value; fn main()->Int { good.value() + broken.value() }",
    )
    .parse_module()
    .unwrap()
}

#[test]
fn every_import_route_propagates_the_actual_module_decode_failure() {
    for damage in [Damage::LegacyRank2, Damage::Truncated] {
        for compressed in [false, true] {
            for broken_first in [false, true] {
                let archive = archive(Some(damage), compressed, broken_first);
                let ast = consumer();
                let cache = ArchiveCtxCache::new(&archive);
                let mut ctx = CodegenContext::new();
                let mut next_id = 41;
                check_error(
                    populate_ctx_from_archive(&archive, &mut ctx, &mut next_id).unwrap_err(),
                    damage,
                );
                // Direct preload owns a disposable compilation context. The
                // shared cache below must not publish its partial state.
                let mut ctx = CodegenContext::new();
                check_error(cache.get_or_build().unwrap_err(), damage);
                check_error(cache.apply(&mut ctx).unwrap_err(), damage);
                check_error(
                    cache.apply_lazy(&mut ctx, &ast, &mut next_id).unwrap_err(),
                    damage,
                );
                let mut codegen = VbcCodegen::new();
                check_error(
                    cache
                        .import_types_for_module(&mut codegen, &ast)
                        .unwrap_err(),
                    damage,
                );
                check_error(
                    cache
                        .apply_lazy_with_types(&mut codegen, &ast, &[])
                        .unwrap_err(),
                    damage,
                );
                check_error(
                    cache
                        .apply_lazy_supplemental(
                            &mut codegen,
                            ["broken.value".to_owned()].into_iter().collect(),
                        )
                        .unwrap_err(),
                    damage,
                );
                check_error(
                    SymbolGraph::scan_and_encode(&archive)
                        .err()
                        .expect("graph must refuse"),
                    damage,
                );
            }
        }
    }
}

#[test]
fn failed_cache_initialization_never_publishes_a_partial_table_or_graph() {
    let archive = archive(Some(Damage::LegacyRank2), false, false);
    let cache = ArchiveCtxCache::new(&archive);
    for _ in 0..2 {
        check_error(cache.get_or_build().unwrap_err(), Damage::LegacyRank2);
        check_error(
            cache.graph().err().expect("no partial graph"),
            Damage::LegacyRank2,
        );
        assert!(matches!(cache.table.get(), Some(Err(_))));
        assert!(matches!(cache.graph.get(), Some(Err(_))));
        let mut ctx = CodegenContext::new();
        check_error(cache.apply(&mut ctx).unwrap_err(), Damage::LegacyRank2);
        assert!(ctx.lookup_function("good.value").is_none());
    }
}

#[test]
fn valid_scoped_modules_keep_the_cached_fast_path() {
    for compressed in [false, true] {
        let archive = archive(None, compressed, false);
        let cache = ArchiveCtxCache::new(&archive);
        let table = cache.get_or_build().unwrap();
        assert!(table.contains_key("good.value"));
        assert!(table.contains_key("broken.value"));
        assert!(std::ptr::eq(table, cache.get_or_build().unwrap()));
        let graph = cache.graph().unwrap();
        assert!(std::ptr::eq(graph, cache.graph().unwrap()));
    }
}

#[test]
fn a_declaration_conflict_is_an_import_failure_in_every_typed_route() {
    let mut builder = ArchiveBuilder::new();
    builder.add_module("good", &good_module("good"), &[]).unwrap();
    let archive = builder.finish();
    let cache = ArchiveCtxCache::new(&archive);
    let user = Parser::new("mount good.value; fn main()->Int { good.value() }")
        .parse_module()
        .unwrap();
    let ast = Parser::new("public type Token is { text: Text };")
        .parse_module()
        .unwrap();
    let conflicting = VbcCodegen::with_config(CodegenConfig::new("good"))
        .compile_module(&ast)
        .unwrap();
    for route in ["types", "combined", "supplemental"] {
        let mut codegen = VbcCodegen::new();
        codegen.import_archive_module_types(&conflicting);
        codegen.check_source_declaration_error().unwrap();
        let error = match route {
            "types" => cache.import_types_for_module(&mut codegen, &user).unwrap_err(),
            "combined" => cache.apply_lazy_with_types(&mut codegen, &user, &[]).unwrap_err(),
            _ => cache.apply_lazy_supplemental(
                &mut codegen,
                ["good.value".to_owned()].into_iter().collect(),
            ).unwrap_err(),
        };
        let CtxLoadError::ModuleImport { module, source } = &error else {
            panic!("{route}: expected an import failure, got {error}");
        };
        assert_eq!(module, "good");
        let primary = codegen.check_source_declaration_error().unwrap_err();
        assert_eq!(source.to_string(), primary.to_string());
        assert!(source.to_string().contains("good.Token"), "{route}: {error}");
        assert!(std::error::Error::source(&error).unwrap()
            .is::<verum_vbc::codegen::CodegenError>());
        assert_eq!(codegen.function_count(), 0);
    }

    // Only the rejected consumer failed. A fresh consumer of the same cache
    // must be able to import the actual owner and its definitions.
    let mut clean = VbcCodegen::new();
    assert_eq!(cache.import_types_for_module(&mut clean, &user).unwrap(), 1);
    clean.check_source_declaration_error().unwrap();
}

#[test]
fn a_failed_body_import_keeps_the_callable_error_at_its_producing_entry() {
    let mut entry = good_module("publisher");
    let mut codegen = VbcCodegen::new();
    codegen.import_archive_module_types(&entry);
    codegen.check_source_declaration_error().unwrap();
    // Invalidate only the source owner between type registration and merge.
    let f = entry.functions.iter_mut().find(|f| f.source_signature.is_some()).unwrap();
    f.origin_module = Some(verum_vbc::types::StringId(u32::MAX));
    let remap = [(f.id.0, verum_vbc::module::FunctionId(91))].into_iter().collect();
    let error = super::merge_module_bodies(&mut codegen, &entry, &remap).unwrap_err();
    let CtxLoadError::ModuleImport { module, source } = &error else {
        panic!("expected a body import failure, got {error}");
    };
    assert_eq!(module, "publisher");
    assert!(source.to_string().contains("owner"), "{error}");
    assert_eq!(source.to_string(), codegen.finalize_module_from_state().unwrap_err().to_string());
    assert_eq!(codegen.function_count(), 0);
}
