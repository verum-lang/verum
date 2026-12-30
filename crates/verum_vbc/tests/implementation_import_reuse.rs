#![cfg(feature = "codegen")]
use verum_common::Map;
use verum_fast_parser::Parser;
use verum_vbc::{
    FunctionId, VbcModule,
    codegen::{CodegenConfig, CodegenResult, VbcCodegen},
};

fn producer(count: usize, separate: bool) -> (VbcCodegen, VbcModule) {
    let mut source = verum_common::Text::from(
        "module api; public type Packet<T> is { value: T }; implement<T> Packet<T> {",
    );
    for index in 0..count {
        if separate && index > 0 {
            source.push_str(" } implement<T> Packet<T> {");
        }
        source.push_str(&format!(
            " public fn transfer{index}(value: T) -> T {{ value }}"
        ));
    }
    source.push_str(" }");
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("api"));
    let module = cg
        .compile_module(&Parser::new(&source).parse_module().unwrap())
        .unwrap();
    (cg, module)
}

fn consumer() -> VbcCodegen {
    VbcCodegen::with_config(CodegenConfig::new("consumer"))
}

fn bootstrap(cg: &VbcCodegen, module: &VbcModule) -> CodegenResult<VbcModule> {
    let ast=Parser::new("module consumer; mount api.Packet; public fn read_packet(p: Packet<Int>) -> Int { p.value }").parse_module().unwrap();
    let mut target = consumer();
    target.import_functions(&cg.export_functions());
    target.import_owned_bootstrap_nominal_dependencies_with_resolver(
        &[("consumer", &ast)],
        &[module],
        |_| None,
    )?;
    target.finalize_module_from_state()
}

fn archive(module: &VbcModule) -> CodegenResult<VbcModule> {
    let mut target = consumer();
    target.import_archive_module_types(module);
    let remap: Map<_, _> = module
        .functions
        .iter()
        .enumerate()
        .map(|(index, method)| (method.id.0, FunctionId(7000 + index as u32)))
        .collect();
    target.merge_archive_function_bodies(module, &remap.into());
    target.finalize_module_from_state()
}

fn wire(module: &VbcModule) -> VbcModule {
    let bytes = verum_vbc::serialize::serialize_module(module).unwrap();
    verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap()
}

fn replace_header(module: &mut VbcModule, owner: &str, lose_last_method: bool) {
    use verum_ast::source_implementation::AssociatedImplementationSource;
    let header = module
        .types
        .iter_mut()
        .flat_map(|ty| &mut ty.source_inherent_implementations)
        .last()
        .expect("Packet implementation");
    let mut declaration = header.declaration().unwrap();
    if lose_last_method {
        declaration.items.pop().unwrap();
    }
    *header = AssociatedImplementationSource::new(owner.into(), &declaration).unwrap();
}

fn rejects_missing_member(cg: &VbcCodegen, image: &VbcModule) {
    for result in [bootstrap(cg, image), archive(image)] {
        let error = result.expect_err("each method requires its own implementation evidence");
        assert!(
            matches!(
                error.kind,
                verum_vbc::codegen::CodegenErrorKind::InvalidSourceSignature(_)
            ),
            "{error}"
        );
        assert!(
            error
                .to_string()
                .contains("selected method requires one exact retained implementation"),
            "{error}"
        );
    }
}

#[test]
fn each_member_requires_its_own_signature_after_an_earlier_member_matched() {
    let (cg, source) = producer(8, false);
    for mut image in [source.clone(), wire(&source)] {
        bootstrap(&cg, &image).unwrap();
        assert_eq!(archive(&image).unwrap().functions.len(), 8);
        // Only the last signature disappears. Earlier members still have
        // genuine matches in this same, independently valid header.
        replace_header(&mut image, "api", true);
        rejects_missing_member(&cg, &image);
    }
}

#[test]
fn a_previous_wire_image_cannot_authorize_replaced_owner_evidence() {
    let (cg, source) = producer(3, false);
    let mut image = wire(&source);
    for owner in ["api", "foreign", "api"] {
        replace_header(&mut image, owner, false);
        if owner == "api" {
            bootstrap(&cg, &image).unwrap();
            archive(&image).unwrap();
        } else {
            rejects_missing_member(&cg, &image);
        }
    }
}

#[test]
fn distinct_same_owner_headers_keep_their_own_members() {
    let (cg, source) = producer(12, true);
    let mut image = wire(&source);
    let owner = image
        .types
        .iter()
        .find(|ty| !ty.source_inherent_implementations.is_empty())
        .unwrap();
    assert_eq!(owner.source_inherent_implementations.len(), 12);
    bootstrap(&cg, &image).unwrap();
    assert_eq!(archive(&image).unwrap().functions.len(), 12);
    replace_header(&mut image, "foreign", false);
    rejects_missing_member(&cg, &image);
}

#[test]
fn a_shared_image_edit_cannot_change_or_authorize_the_original() {
    let (cg, source) = producer(12, true);
    let original = wire(&source);
    let snapshot = verum_vbc::serialize::serialize_module(&original).unwrap();
    let mut edited = original.clone();
    let syntax = |module: &VbcModule| {
        module.types.iter()
            .flat_map(|owner| &owner.source_inherent_implementations)
            .last().unwrap().declaration_arc().unwrap()
    };
    let original_tree = syntax(&original);
    assert!(std::sync::Arc::ptr_eq(&original_tree, &syntax(&edited)));
    bootstrap(&cg, &edited).unwrap();
    assert_eq!(archive(&edited).unwrap().functions.len(), 12);

    replace_header(&mut edited, "foreign", false);
    rejects_missing_member(&cg, &edited);
    bootstrap(&cg, &original).unwrap();
    assert_eq!(archive(&original).unwrap().functions.len(), 12);
    assert!(std::sync::Arc::ptr_eq(&original_tree, &syntax(&original)));
    assert_eq!(verum_vbc::serialize::serialize_module(&original).unwrap(), snapshot);
}

#[test]
fn wire_constructors_bind_in_each_consumers_local_type_space() {
    use verum_vbc::TypeRef;

    let source = Parser::new(
        "module api;
         public type Extra is { code: Int };
         public type Packet<T> is { value: T };
         public type TokenId is (Int);
         public type TokenPair is (Int, Bool);
         public type TokenReady is ();",
    )
    .parse_module()
    .unwrap();
    let mut provider = VbcCodegen::with_config(CodegenConfig::new("api"));
    let image = wire(&provider.compile_module(&source).unwrap());
    let frozen = verum_vbc::serialize::serialize_module(&image).unwrap();
    let mut first_id = None;
    for index in 0..96 {
        // Alternate a preceding dependency. Caching the first consumer's bindings
        // would return the wrong numeric type even with identical source bytes.
        let (mount, param) = if index % 2 == 0 {
            ("", "")
        } else {
            ("mount api.Extra;", "extra: Extra, ")
        };
        let owner = format!("consumer{index}");
        let text = format!(
            "module {owner}; {mount}
             mount api.{{Packet, TokenId, TokenPair, TokenReady}};
             public fn read_packet({param}p: Packet<Int>, t: TokenId, q: TokenPair, s: TokenReady) -> Int {{ p.value }}"
        );
        let ast = Parser::new(&text).parse_module().unwrap();
        let mut target = VbcCodegen::with_config(CodegenConfig::new(owner.as_str()));
        // No function registry is seeded. Constructor evidence comes from the wire.
        target
            .import_owned_bootstrap_nominal_dependencies_with_resolver(
                &[(owner.as_str(), &ast)],
                &[&image],
                |_| None,
            )
            .unwrap();
        let bindings = target.export_functions();
        let imported = target.finalize_module_from_state().unwrap();
        assert!(imported.types.iter().any(|ty| imported.get_string(ty.name) == Some("Packet")));
        assert!(!bindings.contains_key("api.Packet"));
        assert!(!bindings.contains_key("Packet"));
        for (name, arity, transparent) in [
            ("TokenId", 1, true),
            ("TokenPair", 2, false),
            ("TokenReady", 0, false),
        ] {
            let ty = imported
                .types
                .iter()
                .find(|ty| imported.get_string(ty.name) == Some(name))
                .expect("the provider's declaration must be imported");
            let canonical = format!("api.{name}");
            for key in [canonical.as_str(), name] {
                let constructor = &bindings[key];
                assert_eq!(constructor.param_count, arity);
                assert_eq!(constructor.is_transparent_wrapper, transparent);
                assert_eq!(constructor.return_type, Some(TypeRef::Concrete(ty.id)));
            }
            if name == "TokenId" {
                let baseline = *first_id.get_or_insert(ty.id);
                assert_eq!(ty.id == baseline, index % 2 == 0);
            }
        }
    }
    assert_eq!(verum_vbc::serialize::serialize_module(&image).unwrap(), frozen);
}
