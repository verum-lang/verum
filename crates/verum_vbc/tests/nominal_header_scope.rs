#![cfg(feature = "codegen")]
//! Nominal parameter diagnostics retain the selected header before layout exists.
use verum_fast_parser::Parser;
use verum_vbc::codegen::{CodegenConfig, CodegenErrorKind, VbcCodegen};

#[test]
fn forward_arity_refusal_names_the_declaring_owner() {
    for first in [false, true] {
        let declaration = "type Closed is ();";
        let field = "type Container is { value: Closed<Int> };";
        let source = if first {
            format!("module headers; {declaration} {field}")
        } else {
            format!("module headers; {field} {declaration}")
        };
        let ast = Parser::new(&source).parse_module().unwrap();
        let error = VbcCodegen::with_config(CodegenConfig::new("headers"))
            .compile_module(&ast)
            .unwrap_err();
        assert!(
            matches!(error.kind, CodegenErrorKind::InvalidSourceSignature(ref message)
            if message.contains("1 arguments for 0 declared parameters")),
            "{error:?}"
        );
        assert!(
            error
                .context
                .as_ref()
                .is_some_and(|context| context.contains("nominal application of 'headers.Closed'")),
            "first={first}: {error:?}"
        );
    }
}

#[test]
fn an_imported_header_does_not_report_a_same_leaf_local_owner() {
    let directory = tempfile::tempdir().unwrap();
    let core = directory.path().join("core");
    std::fs::create_dir(&core).unwrap();
    std::fs::write(core.join("mod.vr"), "module core;").unwrap();
    std::fs::write(
        core.join("provider.vr"),
        "module core.provider; public type Cell is ();",
    )
    .unwrap();
    let source = r#"
        module core.consumer;
        mount core.provider.Cell as ImportedCell;
        type Cell<T> is { value: T };
        type Container is { value: ImportedCell<Int> };
    "#;
    let path = core.join("consumer.vr");
    std::fs::write(&path, source).unwrap();
    let ast = Parser::new(source).parse_module().unwrap();
    let error = VbcCodegen::with_config(CodegenConfig::new("core.consumer"))
        .compile_module_with_mounts(&ast, path.to_str().unwrap(), core.to_str().unwrap())
        .unwrap_err();
    assert!(
        matches!(error.kind, CodegenErrorKind::InvalidSourceSignature(ref message)
        if message.contains("1 arguments for 0 declared parameters")),
        "{error:?}"
    );
    assert!(
        error
            .context
            .as_ref()
            .is_some_and(|context| context.contains("nominal application of 'core.provider.Cell'")),
        "{error:?}"
    );
}

#[test]
fn source_unit_mounts_share_the_selected_file_across_consumers() {
    use verum_ast::{FileId, SourceFile};
    use verum_common::Shared;
    use verum_vbc::codegen::{CodegenError, ItemFailurePolicy, SourceMountSession};
    let directory = tempfile::tempdir().unwrap();
    let core = directory.path().join("core");
    std::fs::create_dir(&core).unwrap();
    let root = core.join("mod.vr");
    let provider = core.join("provider.vr");
    std::fs::write(&root, "module changed;").unwrap();
    std::fs::write(&provider, "module core.provider; public type DiskDecoy is ();").unwrap();
    let root_source = "module core; public module provider;";
    let provider_source = "module core.provider; public type Carried is { public value: Int };";
    let open = |path: &std::path::Path| {
        let (id, source) = if path.ends_with("core/mod.vr") { (31, root_source) }
            else if path.ends_with("core/provider.vr") { (41, provider_source) }
            else { return Err(CodegenError::internal(format!("unexpected source {path:?}"))); };
        Ok(Shared::new(SourceFile::new(FileId::new(id), path.display().to_string(), source.to_owned())))
    };
    let entry = verum_fast_parser::FastParser::new().parse_module_str(
        "module app.entry; mount core.provider.Carried; mount app.reader.read; fn main() -> Int { read(Carried { value: 73 }) }",
        FileId::new(3),
    ).unwrap();
    let reader = verum_fast_parser::FastParser::new().parse_module_str(
        "module app.reader; mount core.provider.Carried; public fn read(value: Carried) -> Int { value.value }",
        FileId::new(4),
    ).unwrap();
    let fresh = std::cell::Cell::new(80);
    let next = || { let id = fresh.get(); fresh.set(id + 1); FileId::new(id) };
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("app"));
    cg.initialize();
    cg.resolve_unit_mounts(&[(&entry, "entry.vr"), (&reader, "reader.vr")],
        core.to_str().unwrap(), Some(SourceMountSession { open: &open, allocate_id: &next })).unwrap();
    cg.collect_unit_declarations(&[&entry, &reader]).unwrap();
    cg.compile_unit_items(&[&entry, &reader], ItemFailurePolicy::Strict).unwrap();
    let module = cg.finalize_module_from_state().unwrap();
    let wire = verum_vbc::deserialize::deserialize_module(
        &verum_vbc::serialize::serialize_module(&module).unwrap()).unwrap();
    for value in [module, wire] {
        let declarations: Vec<_> = value.types.iter().filter_map(|ty| ty.source_declaration.as_ref())
            .filter(|declaration| declaration.name.name == "Carried").collect();
        assert_eq!(declarations.len(), 1);
        assert_eq!(declarations[0].span.file_id, FileId::new(41));
        let function = value.find_function_by_name("app.entry.main").unwrap();
        let result = verum_vbc::interpreter::Interpreter::new(value.into()).execute_function(function).unwrap();
        assert_eq!(result.try_as_i64(), Some(73));
    }
}

#[test]
fn inline_globs_borrow_a_single_header_before_during_and_after_the_file_scan() {
    use std::cell::Cell;
    use verum_ast::{FileId, SourceFile};
    use verum_common::Shared;
    use verum_vbc::codegen::{CodegenError, ItemFailurePolicy, SourceMountSession};
    use verum_vbc::types::TypeRef;

    let root = tempfile::tempdir().unwrap();
    let core = root.path().join("core");
    std::fs::create_dir(&core).unwrap();
    for name in ["mod.vr", "inner.vr", "storage.vr"] {
        // Only the session snapshots below authorize the declarations.
        std::fs::write(core.join(name), "module disk_decoy;").unwrap();
    }
    let parse = |source, id| verum_fast_parser::FastParser::new()
        .parse_module_str(source, FileId::new(id)).unwrap();
    let ordinary = parse("module app.entry; mount core;", 3);
    let inline = parse(
        "module app.reader; mount core.api.*;
         public fn carry<T>(x: Parcel<T>) -> Parcel<T> { x }", 4,
    );

    for inline_first in [false, true] {
        for restricted in [false, true] {
            let root_opens = Cell::new(0);
            let fresh = Cell::new(80);
            let allocate_id = || {
                let id = fresh.get();
                fresh.set(id + 1);
                FileId::new(id)
            };
            let visibility = if restricted { "public(cog)" } else { "public" };
            let header = format!(
                "module core; mount core.inner;
                 {visibility} module api {{ public mount core.storage.Parcel; }}"
            );
            let open = |path: &std::path::Path| {
                let (id, source) = if path.ends_with("core/mod.vr") {
                    root_opens.set(root_opens.get() + 1);
                    (31, header.as_str())
                } else if path.ends_with("core/inner.vr") {
                    // While core is still on the DFS stack, the same inline
                    // scope is visible here even in the restricted case.
                    (32, "module core.inner; mount core.api.*;")
                } else if path.ends_with("core/storage.vr") {
                    (33, "module core.storage; public type Parcel<T> is { value: T };")
                } else {
                    return Err(CodegenError::internal(format!("unexpected source {path:?}")));
                };
                Ok(Shared::new(SourceFile::new(
                    FileId::new(id), path.display().to_string(), source.to_owned(),
                )))
            };
            let mut roots = [(&ordinary, "entry.vr"), (&inline, "reader.vr")];
            if inline_first { roots.reverse(); }
            let mut cg = VbcCodegen::with_config(CodegenConfig::new("app"));
            cg.initialize();
            let resolution = cg.resolve_unit_mounts(
                &roots, core.to_str().unwrap(),
                Some(SourceMountSession { open: &open, allocate_id: &allocate_id }),
            );
            assert_eq!(root_opens.get(), 1, "inline first: {inline_first}, visibility: {visibility}");
            if restricted {
                let error = resolution.unwrap_err();
                assert!(matches!(&error.kind, CodegenErrorKind::InvalidSourceMount(messages)
                    if messages.iter().any(|m| m.contains("core.api") && m.contains("app.reader"))),
                    "{error:?}");
                assert_eq!(error.span.unwrap().file_id, FileId::new(31));
                // Even after an authorized consumer, a duplicate must check visibility.
                assert_eq!(fresh.get(), if inline_first { 80 } else { 81 });
                continue;
            }
            resolution.unwrap();
            assert_eq!(fresh.get(), 81, "one synthetic scope, distinct from the header");
            let entries = roots.map(|(module, _)| module);
            cg.collect_unit_declarations(&entries).unwrap();
            cg.compile_unit_items(&entries, ItemFailurePolicy::Strict).unwrap();
            let image = cg.finalize_module_from_state().unwrap();
            let id = image.find_function_by_name("app.reader.carry").unwrap();
            let function = image.get_function(id).unwrap();
            let Some(TypeRef::Instantiated { base, .. }) = &function.semantic_parameter_types().unwrap()[0] else {
                panic!("expected the declaration from core.storage");
            };
            let ty = image.get_type(*base).unwrap();
            assert_eq!(ty.origin_module.and_then(|s| image.get_string(s)), Some("core.storage"));
        }
    }
}

#[test]
fn mounted_program_keeps_exact_transitive_bodies_and_rejects_an_unlinked_forward() {
    use std::sync::Arc;
    let directory = tempfile::tempdir().unwrap();
    let core = directory.path().join("core");
    std::fs::create_dir(&core).unwrap();
    std::fs::write(core.join("mod.vr"), "module core; public module provider; public module math;").unwrap();
    std::fs::write(core.join("math.vr"), "module core.math; public fn step(value: Int) -> Int { value + 1 }").unwrap();
    std::fs::write(core.join("provider.vr"), "module core.provider; mount core.math.step; public fn run(value: Int) -> Int { step(value) }").unwrap();
    let path = core.join("consumer.vr");
    let source = "module core.consumer; mount core.provider.run; public fn probe() -> Int { run(41) }";
    std::fs::write(&path, source).unwrap();
    let entry = Parser::new(source).parse_module().unwrap();
    let build = || VbcCodegen::with_config(CodegenConfig::new("core.consumer"));
    let mut declaration_only = build();
    declaration_only.compile_module_with_mounts(&entry, path.to_str().unwrap(), core.to_str().unwrap()).unwrap();
    let error = declaration_only.finalize_module().expect_err("a mounted declaration is not code");
    assert!(error.to_string().contains("no loaded implementation"), "{error}");
    let program = build().compile_mounted_program(
        &entry, path.to_str().unwrap(), core.to_str().unwrap(),
        |_, _| Ok(()), |_, _, _| Ok(()),
    ).unwrap();
    let bytes = verum_vbc::serialize::serialize_module(&program).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for image in [program, wire] {
        for qualified in ["core.provider.run", "core.math.step"] {
            let target = image.find_function_by_name(qualified).unwrap();
            let body = image.get_function(target).unwrap();
            assert!(body.has_source_body && body.bytecode_length > 1);
        }
        let id = image.find_function_by_name("core.consumer.probe").unwrap();
        let mut vm = verum_vbc::interpreter::Interpreter::try_new_validated(Arc::new(image)).unwrap();
        assert_eq!(vm.execute_function(id).unwrap().try_as_i64(), Some(42));
    }
}
