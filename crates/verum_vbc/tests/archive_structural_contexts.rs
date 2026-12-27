//! A structural context has method headers instead of a TypeDecl. Lazy
//! loading must retain their order and relocate their signature types.
#![cfg(feature = "codegen")]

use verum_common::Map;
use verum_fast_parser::Parser;
use verum_types::infer::TypeChecker;
use verum_vbc::{
    FunctionId, Instruction, TypeRef, VbcModule,
    archive::ArchiveBuilder,
    codegen::{CodegenConfig, VbcCodegen},
    deserialize::deserialize_module_validated,
    interpreter::Interpreter,
    serialize::serialize_module,
};

fn compile(owner: &str, source: &str) -> VbcModule {
    let mut ast = Parser::new(source).parse_module().unwrap();
    let mut checker = TypeChecker::new();
    checker.set_current_module_path(owner);
    checker.register_primitives();
    assert!(checker.prepare_module_declarations(&ast).is_empty());
    for item in &ast.items {
        checker.check_item(item).unwrap();
    }
    checker.commit_resolved_call_targets(&mut ast);
    VbcCodegen::with_config(CodegenConfig::new(owner))
        .compile_module(&ast)
        .unwrap()
}

fn library() -> VbcModule {
    let module = compile(
        "library.storage",
        "
        type Key is { index: Int };
        context Storage { fn ready() -> Bool; fn read(key: Key) -> Int; }
        type Cache is { base: Int };
        implement Cache {
            fn ready(&self) -> Bool { true }
            fn read(&self, key: Key) -> Int { self.base + key.index }
        }
        fn lookup() -> Int using [Storage] { Storage.read(Key { index: 3 }) }
        fn probe() -> Int { provide Storage = Cache { base: 40 }; lookup() }
    ",
    );
    let mut builder = ArchiveBuilder::new().with_compression();
    let index = builder
        .add_module_unstripped("library.storage", &module, &[])
        .unwrap();
    builder.finish().load_module_by_index(index).unwrap()
}

fn import(module: &VbcModule) -> VbcModule {
    let foreign = compile(
        "foreign.storage",
        "type Key is { raw: Bool }; context Storage { fn live() -> Bool; }",
    );
    let mut client = VbcCodegen::new();
    client.import_archive_module_types(&foreign);
    client.import_archive_module_types(module);
    client.import_archive_module_types(module);
    let ids: Map<_, _> = module
        .functions
        .iter()
        .map(|f| (f.id.0, FunctionId(4000 + f.id.0)))
        .collect();
    assert!(client.merge_archive_function_bodies(module, &ids.into()) > 0);
    client.finalize_module_from_state().unwrap()
}

fn execute(module: VbcModule) {
    let entry = module
        .find_function_by_name("library.storage.probe")
        .unwrap();
    let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
    assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(43));
}

#[test]
fn lazy_import_relocates_context_operations_and_dispatches_the_provider() {
    let library = library();
    let client = import(&library);
    let key = |m: &VbcModule| {
        m.types
            .iter()
            .find(|t| {
                m.get_string(t.name) == Some("Key")
                    && t.origin_module.and_then(|id| m.get_string(id)) == Some("library.storage")
            })
            .unwrap()
            .id
    };
    assert_ne!(key(&library), key(&client));
    let storage = client
        .structural_context(client.strings.lookup("library.storage.Storage").unwrap().0)
        .unwrap();
    let foreign = client
        .types
        .iter()
        .find(|t| {
            client.get_string(t.name) == Some("Storage")
                && t.origin_module.and_then(|id| client.get_string(id)) == Some("foreign.storage")
        })
        .unwrap();
    assert!(foreign.structural_context_methods.is_some());
    assert_ne!(storage.id, foreign.id);
    assert_eq!(foreign.variants.len(), 1);
    assert_eq!(client.get_string(foreign.variants[0].name), Some("live"));
    assert_eq!(storage.variants.len(), 2);
    assert_eq!(client.get_string(storage.variants[1].name), Some("read"));
    let Some(TypeRef::Function { params, .. }) = &storage.variants[1].payload else {
        panic!("missing operation signature");
    };
    assert_eq!(params.as_slice(), &[TypeRef::Concrete(key(&client))]);
    let wire = deserialize_module_validated(&serialize_module(&client).unwrap()).unwrap();
    execute(client);
    execute(wire);
}

#[test]
fn compact_script_retains_the_imported_context_and_the_provider() {
    let mut script = import(&library());
    script.strip_compile_only_metadata();
    let bytes = verum_vbc::serialize::serialize_module_compressed(
        &script,
        verum_vbc::compression::CompressionOptions::lz4(),
    )
    .unwrap();
    let mut decoded = deserialize_module_validated(&bytes).unwrap();
    execute(decoded.clone());

    let provider = decoded
        .functions
        .iter_mut()
        .find(|f| {
            f.source_signature
                .as_ref()
                .is_some_and(|decl| decl.name.name == "read")
        })
        .expect("the provider signature must survive script compaction");
    provider.source_signature = None;
    let error = verum_vbc::validate::validate_module(&decoded).unwrap_err();
    assert!(
        error
            .to_string()
            .contains("incompatible provider declaration"),
        "{error}"
    );

    let mut missing = deserialize_module_validated(&bytes).unwrap();
    for ty in &mut missing.types {
        ty.structural_context_methods = None;
    }
    let error = verum_vbc::validate::validate_module(&missing).unwrap_err();
    assert!(
        error.to_string().contains("structural context call lacks"),
        "{error}"
    );
}

#[test]
fn interpreter_cache_preserves_provider_ownership_even_without_instruction_trees() {
    use verum_ast::source_implementation::AssociatedImplementationSource as Source;
    use verum_vbc::{interpreter::InterpreterImage, serialize::serialize_interpreter_cache};

    let full = serialize_module(&import(&library())).unwrap();
    let mut script = deserialize_module_validated(&full).unwrap();
    let receiver = script
        .functions
        .iter()
        .find_map(|f| {
            let decl = f.source_signature.as_ref()?;
            (decl.name.as_str() == "read").then_some(f.parent_type?)
        })
        .unwrap();
    let rows = &mut script
        .types
        .iter_mut()
        .find(|ty| ty.id == receiver)
        .unwrap()
        .source_inherent_implementations;
    // An unrelated inherent block on the *same* owner can be omitted.
    let empty = Source::new_with_items(
        "library.storage".into(),
        rows[0].declaration_ref().unwrap(),
        &[],
    )
    .unwrap();
    rows.push(empty.clone());
    let cache = serialize_interpreter_cache(&mut script).unwrap();
    let mut image = InterpreterImage::decode(&cache).unwrap();
    let retained = &image
        .module()
        .get_type(receiver)
        .unwrap()
        .source_inherent_implementations;
    assert!(!retained.is_empty() && !retained.contains(&empty));
    let entry = image
        .module()
        .find_function_by_name("library.storage.probe")
        .unwrap();
    image.prepare_dispatch();
    let mut vm = image.instantiate(Default::default()).unwrap();
    assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(43));

    for change_owner in [false, true] {
        let mut wrong = InterpreterImage::decode_cache(&cache).unwrap().module().as_ref().clone();
        for ty in &mut wrong.types {
            for row in &mut ty.source_inherent_implementations {
                let mut decl = row.declaration().unwrap();
                let owner = if change_owner {
                    "foreign.storage"
                } else {
                    for item in &mut decl.items {
                        if let verum_ast::decl::ImplItemKind::Function(method) = &mut item.kind {
                            method.span.start += 1;
                            method.span.end += 1;
                        }
                    }
                    row.origin_module()
                };
                *row = Source::new(owner.into(), &decl).unwrap();
            }
        }
        // Both serializations rebuild the fingerprints. Only the actual
        // source owner and span can justify the installation.
        for wire in [
            serialize_module(&wrong).unwrap(),
            serialize_interpreter_cache(&mut wrong).unwrap().into(),
        ] {
            let error = InterpreterImage::decode(&wire)
                .err()
                .expect("forged provider");
            assert!(
                error
                    .to_string()
                    .contains("structural context target does not belong"),
                "{error}"
            );
        }
    }
}

#[test]
fn wrong_context_ordinal_is_rejected_after_import() {
    let mut image = import(&library());
    let bytes = serialize_module(&image).unwrap();
    deserialize_module_validated(&bytes).unwrap();
    let mut pos = 0;
    let mut changed = 0;
    while pos < image.bytecode.len() {
        let start = pos;
        let mut op = verum_vbc::bytecode::decode_instruction(&image.bytecode, &mut pos).unwrap();
        if let Instruction::CallContextMethod { member, args, .. } = &mut op {
            assert_eq!((*member, args.count), (1, 1));
            *member = 0;
            let mut encoding = Default::default();
            verum_vbc::bytecode::encode_instruction(&op, &mut encoding);
            assert_eq!(encoding.len(), pos - start);
            image.bytecode[start..pos].copy_from_slice(&encoding);
            changed += 1;
        }
    }
    assert_eq!(changed, 1);
    let error = deserialize_module_validated(&serialize_module(&image).unwrap()).unwrap_err();
    assert!(
        error
            .to_string()
            .contains("structural context call lacks its declared operation or arguments"),
        "{error}"
    );
}

// Change one source carrier without moving sections. A valid fingerprint
// makes the source or descriptor check, rather than the hash, decisive.
fn reject_source_change<T: serde::Serialize>(
    bytes: &[u8],
    select: impl FnOnce(&mut VbcModule) -> &mut T,
    change: impl FnOnce(&mut T),
    expected: &str,
) {
    let mut module = deserialize_module_validated(bytes).unwrap();
    let source = select(&mut module);
    let original = serde_json::to_vec(source).unwrap();
    change(source);
    let mut replacement = serde_json::to_vec(source).unwrap();
    assert!(replacement.len() <= original.len());
    replacement.resize(original.len(), b' ');

    let mut wire = bytes.to_owned();
    let start = wire
        .windows(original.len())
        .position(|window| window == original)
        .expect("source declaration in the descriptor table");
    wire[start..start + original.len()].copy_from_slice(&replacement);
    let hash = blake3::hash(&wire[verum_vbc::format::HEADER_SIZE..]);
    wire[72..80].copy_from_slice(&hash.as_bytes()[..8]);

    for error in [
        verum_vbc::deserialize::deserialize_module(&wire).unwrap_err(),
        deserialize_module_validated(&wire).unwrap_err(),
        verum_vbc::deserialize::deserialize_archive_member_validated(&wire).unwrap_err(),
        verum_vbc::validate::validate_module(&module).unwrap_err(),
        serialize_module(&module).unwrap_err(),
    ] {
        assert!(error.to_string().contains(expected), "{error}");
    }
}

#[test]
fn descriptor_source_checks_are_bound_to_the_exact_decode() {
    fn key(module: &mut VbcModule) -> &mut verum_ast::TypeDecl {
        module
            .types
            .iter_mut()
            .filter_map(|ty| ty.source_declaration.as_mut())
            .find(|source| source.name.as_str() == "Key")
            .unwrap()
    }
    fn read(module: &mut VbcModule) -> &mut verum_ast::FunctionDecl {
        module
            .types
            .iter_mut()
            .filter_map(|ty| ty.structural_context_methods.as_mut())
            .flatten()
            .find(|method| method.name.as_str() == "read")
            .unwrap()
    }

    let bytes = serialize_module(&library()).unwrap();
    verum_vbc::deserialize::deserialize_archive_member_validated(&bytes).unwrap();
    reject_source_change(
        &bytes,
        key,
        |source| source.name.name = "K.y".into(),
        "nonempty unqualified source identifier",
    );
    reject_source_change(
        &bytes,
        key,
        |source| source.name.name = "Kez".into(),
        "declaration does not belong to its descriptor",
    );
    reject_source_change(
        &bytes,
        read,
        |method| {
            // Free enough space in the encoded header for an illicit method body.
            method.params.clear();
            method.body = Some(verum_ast::decl::FunctionBody::Block(
                verum_ast::expr::Block::empty(method.span),
            ));
        },
        "source signature must not contain a function body",
    );
    reject_source_change(
        &bytes,
        read,
        |method| method.name.name = "next".into(),
        "structural context operation differs from its declaration",
    );
}
