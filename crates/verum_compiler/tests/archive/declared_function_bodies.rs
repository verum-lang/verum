//! Parsed declarations retain body presence through real archive registration.
use super::{CodegenContext, populate_ctx_from_archive, register_module_filtered};
use verum_fast_parser::Parser;
use verum_vbc::{
    archive::ArchiveBuilder,
    codegen::{CodegenConfig, VbcCodegen},
    deserialize::deserialize_module,
    serialize::serialize_module,
};

#[path = "../../../verum_vbc/tests/fixtures/body_presence_v223.rs"]
mod legacy;
#[path = "../../../verum_vbc/tests/support/wire_version.rs"]
mod wire_version;

#[test]
fn retired_body_descriptors_cannot_be_registered() {
    wire_version::assert_retired(&legacy::module_bytes());
}

#[test]
fn full_and_filtered_archive_imports_preserve_body_presence_without_inferring_it_from_code() {
    let ast = Parser::new(
        "public fn empty() -> Unit {} public fn forward() -> Unit; \
         implement USize { public fn empty(self) -> Unit {} \
         public fn forward(self) -> List<Byte>; }",
    )
    .parse_module()
    .expect("body declaration syntax");
    let source = VbcCodegen::with_config(CodegenConfig::new("body_archive"))
        .compile_module(&ast)
        .expect("body declaration compilation");
    for explicit in [true, false] {
        let mut input = source.clone();
        if !explicit {
            // A synthetic function can have executable bytes without an AST body.
            for function in &mut input.functions {
                function.has_source_body = false;
                function.owned_value_parameters = false;
                function.source_definition = None;
            }
        }
        let bytes = serialize_module(&input).expect("encode current descriptors");
        let module = deserialize_module(&bytes).expect("decode current descriptors");
        assert_eq!(
            module
                .functions
                .iter()
                .filter(|function| function.has_source_body)
                .count(),
            if explicit { 2 } else { 0 }
        );
        let mut builder = ArchiveBuilder::new();
        builder.add_module_data("body_archive", bytes, &[]).unwrap();
        let archive = builder.finish();
        let loaded = archive
            .load_module("body_archive")
            .expect("decode archived module");
        let mut full = CodegenContext::new();
        populate_ctx_from_archive(&archive, &mut full, &mut 0).unwrap();
        let mut filtered = CodegenContext::new();
        let wanted = ["empty", "forward", "USize", "USize.empty", "USize.forward"]
            .into_iter()
            .map(str::to_owned)
            .collect();
        register_module_filtered(&loaded, "body_archive", &mut filtered, &wanted, &mut 0).unwrap();
        for (name, has_body) in [
            ("body_archive.empty", true),
            ("body_archive.forward", false),
            ("body_archive.USize.empty", true),
            ("body_archive.USize.forward", false),
        ] {
            for context in [&full, &filtered] {
                let info = context.lookup_qualified_function(name).expect(name);
                assert_eq!(
                    info.has_source_body,
                    explicit && has_body,
                    "{name}, explicit={explicit}"
                );
            }
        }
    }
}

#[test]
fn changing_the_version_label_does_not_migrate_function_descriptors() {
    let ast = Parser::new("fn first() -> Unit {} fn second() -> Unit {}")
        .parse_module()
        .unwrap();
    let module = VbcCodegen::with_config(CodegenConfig::new("body_archive"))
        .compile_module(&ast)
        .unwrap();
    let mut bytes = serialize_module(&module).unwrap();
    deserialize_module(&bytes).expect("current descriptors are valid");
    bytes[6..8].copy_from_slice(&23u16.to_le_bytes());
    assert!(
        deserialize_module(&bytes).is_err(),
        "a version label cannot remove newer fields"
    );
}

#[test]
fn archived_borrowed_constants_require_the_source_return_declaration() {
    use verum_vbc::types::{CbgrTier, Mutability, TypeId, TypeRef};

    let ast = Parser::new(r#"public const MARKER: &[Byte] = b"AB";"#)
        .parse_module()
        .unwrap();
    let mut module = VbcCodegen::with_config(CodegenConfig::new("bytes_archive"))
        .compile_module(&ast)
        .unwrap();
    let name = "bytes_archive.MARKER";
    let id = module.find_function_by_name(name).unwrap();
    let slice = TypeRef::Slice(verum_common::Heap::new(TypeRef::Concrete(TypeId::U8)));
    let borrowed = TypeRef::reference(slice.clone(), Mutability::Immutable, CbgrTier::Tier0);
    for preserved in [true, false] {
        let marker = module.get_function_mut(id).unwrap();
        assert_eq!(marker.return_type, slice);
        if !preserved {
            // Keep the identical ABI and name. Neither can recreate a borrow.
            assert_eq!(marker.semantic_return.take(), Some(borrowed.clone()));
        }
        let mut builder = ArchiveBuilder::new();
        builder.add_module_data("bytes_archive", serialize_module(&module).unwrap(), &[]).unwrap();
        let archive = builder.finish();
        let loaded = archive.load_module("bytes_archive").unwrap();
        let mut full = CodegenContext::new();
        populate_ctx_from_archive(&archive, &mut full, &mut 0).unwrap();
        let mut filtered = CodegenContext::new();
        let wanted = ["MARKER", name].into_iter().map(str::to_owned).collect();
        register_module_filtered(&loaded, "bytes_archive", &mut filtered, &wanted, &mut 0).unwrap();
        // The executable import refreshes every alias after relocating the bodies.
        // That second write must retain the same declaration as the index.
        let mut merged = VbcCodegen::new();
        let (ids, _) = register_module_filtered(
            &loaded, "bytes_archive", merged.ctx_mut(), &wanted, &mut 0,
        ).unwrap();
        super::import_module_types(&mut merged, &loaded).unwrap();
        assert!(super::merge_module_bodies(&mut merged, &loaded, &ids).unwrap() > 0);
        for context in [&full, &filtered, &*merged.ctx_mut()] {
            let info = context.lookup_qualified_function(name).unwrap();
            assert!(info.is_const);
            let actual = info.return_type.as_ref().unwrap();
            assert_eq!(actual, if preserved { &borrowed } else { &slice });
            assert_eq!(verum_vbc::drop_plan::build(&loaded, actual).is_ok(), preserved);
        }
    }
}

#[test]
fn archived_integer_constants_require_the_source_width_and_signedness() {
    use verum_vbc::{TypeId, TypeRef, copy_plan};

    let ast = Parser::new(r#"
        implement ISize { public const MIN: ISize = -9223372036854775808; }
        implement USize { public const MIN: USize = 0; }
    "#).parse_module().unwrap();
    let mut module = VbcCodegen::with_config(CodegenConfig::new("widths"))
        .compile_module(&ast)
        .unwrap();
    let names = [("widths.ISize.MIN", TypeId::INT), ("widths.USize.MIN", TypeId::U64)];
    let abi = TypeRef::Concrete(TypeId::PTR);
    for preserved in [true, false] {
        if !preserved {
            for (name, scalar) in names {
                let id = module.find_function_by_name(name).unwrap();
                let constant = module.get_function_mut(id).unwrap();
                assert_eq!(constant.return_type, abi);
                assert_eq!(constant.semantic_return.take(), Some(TypeRef::Concrete(scalar)));
            }
        }
        let mut builder = ArchiveBuilder::new();
        builder.add_module_data("widths", serialize_module(&module).unwrap(), &[]).unwrap();
        let archive = builder.finish();
        let loaded = archive.load_module("widths").unwrap();
        let mut full = CodegenContext::new();
        populate_ctx_from_archive(&archive, &mut full, &mut 0).unwrap();
        let mut filtered = CodegenContext::new();
        let wanted = ["ISize", "USize", "MIN", "ISize.MIN", "USize.MIN"]
            .into_iter().map(str::to_owned).collect();
        register_module_filtered(&loaded, "widths", &mut filtered, &wanted, &mut 0).unwrap();
        // The executable import refreshes every alias after relocating the bodies.
        // That second write must retain the same declaration as the index.
        let mut merged = VbcCodegen::new();
        let (ids, _) = register_module_filtered(
            &loaded, "widths", merged.ctx_mut(), &wanted, &mut 0,
        ).unwrap();
        super::import_module_types(&mut merged, &loaded).unwrap();
        assert!(super::merge_module_bodies(&mut merged, &loaded, &ids).unwrap() > 0);
        for context in [&full, &filtered, &*merged.ctx_mut()] {
            for (name, scalar) in names {
                let info = context.lookup_qualified_function(name).unwrap();
                let actual = info.return_type.as_ref().unwrap();
                let declared = TypeRef::Concrete(scalar);
                assert_eq!(actual, if preserved { &declared } else { &abi });
                assert_eq!(copy_plan::build(&loaded, actual).is_ok(), preserved);
            }
        }
    }
}

fn contextual_library() -> verum_vbc::archive::VbcArchive {
    let ast = Parser::new(
        r#"
        module instruments;
        public context Clock { fn tick() -> Int; }
        public context Sensor { fn read() -> Int; }
        public fn observe(value: Int) -> Int using [Clock, Sensor] {
            value + Clock.tick() + Sensor.read()
        }
        public fn keep<T>(value: T) -> T using [Sensor, Clock] { value }
        public fn plain(value: Int) -> Int { value }
        "#,
    )
    .parse_module()
    .expect("parse named requirements");
    let module = VbcCodegen::with_config(CodegenConfig::new("instruments"))
        .compile_module(&ast)
        .expect("compile contextual declarations");
    let mut builder = ArchiveBuilder::new();
    builder
        .add_module_data("instruments", serialize_module(&module).unwrap(), &[])
        .unwrap();
    builder.finish()
}

#[test]
fn full_and_filtered_archive_imports_keep_ordered_context_owners() {
    let archive = contextual_library();
    let module = archive.load_module("instruments").unwrap();
    let mut full = CodegenContext::new();
    let mut filtered = CodegenContext::new();
    let wanted = ["observe", "keep", "plain"]
        .into_iter()
        .map(str::to_owned)
        .collect();
    populate_ctx_from_archive(&archive, &mut full, &mut 100).unwrap();
    register_module_filtered(&module, "instruments", &mut filtered, &wanted, &mut 200)
        .expect("import selected contextual functions");
    // The two declarations use the very same context IDs in opposite order.
    // A table scan or a lookup by local spelling would give the wrong owners.
    for (ctx, first) in [(&full, 100), (&filtered, 200)] {
        for (name, required) in [
            (
                "instruments.observe",
                ["instruments.Clock", "instruments.Sensor"],
            ),
            (
                "instruments.keep",
                ["instruments.Sensor", "instruments.Clock"],
            ),
        ] {
            let info = ctx.lookup_qualified_function(name).expect(name);
            assert!(info.id.0 >= first, "{name}");
            assert_eq!(info.contexts, required, "{name}");
            assert!(
                info.callable_signature.is_none(),
                "{name} lost its requirements"
            );
        }
        let plain = ctx.lookup_qualified_function("instruments.plain").unwrap();
        assert!(plain.contexts.is_empty());
        assert!(matches!(
            &plain.callable_signature,
            Some(verum_vbc::TypeRef::Function { contexts, .. }) if contexts.is_empty()
        ));
    }
}

#[test]
fn invalid_second_context_cannot_register_a_partially_typed_function() {
    use super::{CtxLoadError, LoadStats, register_module};

    let mut module = contextual_library().load_module("instruments").unwrap();
    let id = module.find_function_by_name("instruments.keep").unwrap();
    let past_end = module.context_names.len() as u32;
    module.get_function_mut(id).unwrap().contexts[1].0 = past_end;

    let mut full = CodegenContext::new();
    let mut filtered = CodegenContext::new();
    let wanted = ["keep".to_owned()].into_iter().collect();
    let full_error = register_module(
        &module,
        "instruments",
        &mut full,
        &mut LoadStats::default(),
        &mut 0,
    )
    .expect_err("full registration must reject a missing context");
    let filtered_error =
        register_module_filtered(&module, "instruments", &mut filtered, &wanted, &mut 0)
            .expect_err("selected registration must reject a missing context");
    for (ctx, error) in [(&full, full_error), (&filtered, filtered_error)] {
        assert!(
            matches!(&error, CtxLoadError::ModuleImport { module, .. } if module == "instruments"),
            "{error}"
        );
        assert!(ctx.lookup_qualified_function("instruments.keep").is_none());
    }
}
