//! T1536: lazy archive replay preserves declarations and genuine reexports.
use verum_common::List;
use verum_fast_parser::Parser;
use verum_vbc::codegen::{CodegenConfig, VbcCodegen};

#[test]
fn imported_sum_copies_cannot_replace_the_owning_declaration() {
    use verum_common::Text;
    use verum_types::core_metadata::{TypeDescriptorKind, VariantPayload};
    use verum_vbc::types::{TypeId, TypeRef};

    for reverse in [false, true] {
      for declaring_module in ["owner", "owner.errors"] {
        let ast = Parser::new("public type Slot<T> is Empty | Value(T); public type Fault is Failed { position: Slot<Int> };")
            .parse_module().unwrap();
        let mut owner = VbcCodegen::with_config(CodegenConfig::new("owner"))
            .compile_module(&ast).unwrap();
        let source = owner.intern_string(declaring_module);
        let index = owner.types.iter().position(|ty| owner.get_string(ty.name) == Some("Fault")).unwrap();
        owner.types[index].origin_module = Some(source);
        let mut imported = owner.types[index].clone();
        imported.id = TypeId(4096);
        imported.name = owner.intern_string(&format!("{declaring_module}.Fault"));
        // A historical bootstrap copy recorded an unresolved constructor as
        // its pointer carrier. Both copies have complete, non-Unit payloads;
        // structural richness cannot identify the source declaration.
        imported.variants[0].fields[0].type_ref = TypeRef::Instantiated {
            base: TypeId::PTR, args: vec![TypeRef::Concrete(TypeId::INT)],
        };
        imported.variants[0].fields[0].declaration_type = None;
        let mut consumer = owner.clone();
        consumer.name = "aaa".into();
        let mut transitive = imported.clone();
        transitive.name = consumer.intern_string("Fault");
        consumer.types = vec![transitive].into();
        owner.types.insert(if reverse { owner.types.len() } else { 0 }, imported);

        let foreign_ast = Parser::new("public type Fault is Failed { position: Text };")
            .parse_module().unwrap();
        let foreign = VbcCodegen::with_config(CodegenConfig::new("foreign"))
            .compile_module(&foreign_ast).unwrap();
        let mut builder = verum_vbc::archive::ArchiveBuilder::new();
        let modules = if reverse { [&owner, &foreign, &consumer] } else { [&consumer, &foreign, &owner] };
        for module in modules { builder.add_module(&module.name, module, &[]).unwrap(); }
        let metadata = verum_compiler::archive_metadata::archive_to_core_metadata(&builder.finish()).expect("valid archive metadata");
        let declaration = |key: &str| {
            let descriptor = metadata.types.get(&Text::from(key)).unwrap_or_else(|| {
                panic!("missing {key} for {declaring_module} (reverse={reverse})")
            });
            let origin = descriptor.origin_module_path.as_ref().unwrap_or(&descriptor.module_path);
            let TypeDescriptorKind::Variant { cases } = &descriptor.kind else { panic!("expected sum") };
            let Some(VariantPayload::Record(fields)) = &cases[0].payload else { panic!("expected record payload") };
            (origin.as_str(), fields[0].ty.as_str())
        };
        let expected = (declaring_module, "Slot<Int>");
        assert_eq!(declaration("owner.Fault"), expected);
        assert_eq!(declaration(&format!("{declaring_module}.Fault")), expected);
        assert_eq!(declaration("Fault"), expected, "ambient binding lost its source declaration");
        assert_eq!(declaration("foreign.Fault"), ("foreign", "Text"));
        // The consumer carries a transitive copy for its local type table.
        // No declaration or public mount gives aaa a Fault of its own.
        assert!(
            !metadata.types.contains_key(&Text::from("aaa.Fault")),
            "an imported copy manufactured an export for aaa"
        );
      }
    }
}

#[test]
fn lazy_replay_keeps_exact_declaration_owner_in_both_entry_orders() {
    for reverse in [false, true] {
        let ast = Parser::new("public fn original()->Int {7} public fn choose()->Int {37}")
            .parse_module()
            .unwrap();
        let mut alpha = VbcCodegen::with_config(CodegenConfig::new("alpha"))
            .compile_module(&ast)
            .unwrap();
        let original = alpha
            .functions
            .iter()
            .find(|f| alpha.get_string(f.name) == Some("alpha.original"))
            .unwrap()
            .id;
        let target = alpha.intern_string("alpha.original");
        for alias in ["alpha.choose", "alpha.renamed"] {
            let name = alpha.intern_string(alias);
            // Historical stale row and genuine reexport share the same target.
            alpha.mount_aliases.push((name, original, target));
        }
        let ast = Parser::new("public fn choose()->Int {99}")
            .parse_module()
            .unwrap();
        let beta = VbcCodegen::with_config(CodegenConfig::new("beta"))
            .compile_module(&ast)
            .unwrap();
        let mut modules = List::from_iter([("alpha", alpha), ("beta", beta)]);
        if reverse {
            modules.reverse();
        }
        let mut builder = verum_vbc::archive::ArchiveBuilder::new();
        for (name, module) in &modules {
            builder.add_module(name, module, &[]).unwrap();
        }
        let archive = builder.finish();
        let ast = Parser::new("fn main()->Int { alpha.choose()+alpha.renamed()+beta.choose() }")
            .parse_module()
            .unwrap();
        let mut codegen = VbcCodegen::new();
        let cache = verum_compiler::archive_ctx_loader::ArchiveCtxCache::new(&archive);
        let (functions, _) = cache.apply_lazy_with_types(&mut codegen, &ast, &[]).expect("valid archive");
        assert!(
            functions >= 2,
            "both source entries must reach the public loader"
        );
        let ctx = codegen.ctx_mut();
        let chosen = ctx.lookup_function("alpha.choose").unwrap().id;
        let original = ctx.lookup_function("alpha.original").unwrap().id;
        assert_ne!(chosen, original, "stale alias replaced the declared body");
        assert_eq!(ctx.lookup_function("alpha.renamed").unwrap().id, original);
        assert_ne!(ctx.lookup_function("beta.choose").unwrap().id, chosen);
    }
}

#[test]
fn foreign_reexport_cannot_select_an_unrelated_same_number_local_function() {
    for reverse in [false, true] {
        let mut modules = List::new();
        for (owner, source) in [
            ("alpha", "public fn unrelated()->Int {99}"),
            ("beta", "public fn chosen()->Int {7}"),
        ] {
            let ast = Parser::new(source).parse_module().unwrap();
            modules.push(
                VbcCodegen::with_config(CodegenConfig::new(owner))
                    .compile_module(&ast)
                    .unwrap(),
            );
        }
        let foreign_id = modules[1].functions[0].id;
        assert_eq!(
            modules[0].functions[0].id, foreign_id,
            "control needs a real per-entry ID collision"
        );
        let alias = modules[0].intern_string("alpha.reexport");
        let target = modules[0].intern_string("beta.chosen");
        modules[0].mount_aliases.push((alias, foreign_id, target));
        let mut builder = verum_vbc::archive::ArchiveBuilder::new();
        for i in if reverse { [1, 0] } else { [0, 1] } {
            builder
                .add_module(if i == 0 { "alpha" } else { "beta" }, &modules[i], &[])
                .unwrap();
        }
        let ast =
            Parser::new("fn main()->Int { alpha.unrelated()+alpha.reexport()+beta.chosen() }")
                .parse_module()
                .unwrap();
        let mut codegen = VbcCodegen::new();
        let archive = builder.finish();
        verum_compiler::archive_ctx_loader::ArchiveCtxCache::new(&archive).apply_lazy_with_types(
            &mut codegen,
            &ast,
            &[],
        ).expect("valid archive");
        let ctx = codegen.ctx_mut();
        let actual = ctx.lookup_function("alpha.reexport").unwrap().id;
        assert_eq!(actual, ctx.lookup_function("beta.chosen").unwrap().id);
        assert_ne!(actual, ctx.lookup_function("alpha.unrelated").unwrap().id);
    }
}
