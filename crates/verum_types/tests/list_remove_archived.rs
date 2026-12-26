//! A published List method has a declaration and no AST body. Its exact
//! implementation must still select the indexed storage operation.
use std::sync::Arc;
use verum_ast::{
    FileId, ItemKind, decl::ImplItemKind, source_implementation::AssociatedImplementationSource,
};
use verum_common::{List, ResourceDiscipline, Text};
use verum_fast_parser::FastParser;
use verum_types::{
    CoreMetadataIndex, TypeChecker, core_metadata::*, core_metadata_index::encode_metadata_v2,
};

const TWO: &str = r#"
fn update(params: List<&mut Int>) {
    let mut refs = params;
    let first = refs.remove(0);
    *first = 4;
    let second = refs.remove(0);
    *second = 5;
}
"#;

fn check(index: &Arc<CoreMetadataIndex>, source: &str) -> List<Text> {
    let owner = &index.get_type("List").unwrap().module_path;
    let module = FastParser::new()
        .parse_module_str(&format!("mount {owner}.List;\n{source}"), FileId::new(2))
        .unwrap();
    let mut checker = TypeChecker::new_with_core_index(index.clone());
    checker.register_primitives();
    checker.set_current_module_path("client");
    checker.register_stdlib_types_for_module(&module);
    let mut errors: List<verum_types::TypeError> = List::new();
    let declarations = checker.with_prepared_module(&module, |checker| {
        errors.extend(checker.check_prepared_module_bodies(&module));
    });
    errors.extend(declarations);
    errors.extend(checker.take_deferred_errors());
    let mut diagnostics: List<Text> = errors
        .iter()
        .map(|e| format!("{:?} {e}", e.to_diagnostic().code()).into())
        .collect();
    diagnostics.extend(
        checker
            .diagnostics()
            .iter()
            .filter(|d| d.is_error())
            .map(|d| Text::from(format!("{:?} {d:?}", d.code()))),
    );
    diagnostics
}

// Publish only the actual List header and its remove member. Keep the same
// receiver spelling and signature in a second, unrelated namespace.
fn published(owner: &str, signature: bool, duplicate: bool) -> Arc<CoreMetadataIndex> {
    let ast = FastParser::new()
        .parse_module_str(
            include_str!("../../../core/collections/list.vr"),
            FileId::new(1),
        )
        .unwrap();
    let ty = ast
        .items
        .iter()
        .find_map(|i| match &i.kind {
            ItemKind::Type(t) if t.name.name == "List" => Some(t),
            _ => None,
        })
        .unwrap();
    let source = ast
        .items
        .iter()
        .find_map(|i| {
            let ItemKind::Impl(block) = &i.kind else {
                return None;
            };
            let item = block.items.iter().find(
                |m| matches!(&m.kind, ImplItemKind::Function(f) if f.name.name == "remove"),
            )?;
            Some(
                AssociatedImplementationSource::new_with_items(owner.into(), block, &[item])
                    .unwrap(),
            )
        })
        .unwrap();
    let ImplItemKind::Function(function) = &source.declaration_ref().unwrap().items[0].kind else {
        panic!("remove")
    };
    assert!(function.body.is_none());
    let key: Text = format!("{owner}.List").into();
    let member: Text = format!("{key}.remove").into();
    let mut meta = CoreMetadata {
        version: CORE_METADATA_VERSION,
        ..Default::default()
    };
    let desc = TypeDescriptor {
        name: "List".into(),
        module_path: owner.into(),
        origin_module_path: None,
        source_declaration: verum_ast::source_signature::source_type_declaration(ty).unwrap(),
        generic_params: List::from_single(GenericParam {
            name: "T".into(),
            pid: Some(0),
            bounds: List::new(),
            type_bounds: List::new(),
            default: None,
        }),
        // The retained type declaration supplies the actual field types.
        kind: TypeDescriptorKind::Record {
            fields: List::new(),
        },
        methods: List::from_single("remove".into()),
        implements: List::new(),
        size: None,
        alignment: None,
        decl_span: None,
        is_transparent_wrapper: false,
        is_public: true,
        resource_discipline: ResourceDiscipline::Unrestricted,
    };
    let method = FunctionDescriptor {
        name: member.clone(),
        module_path: owner.into(),
        origin_module_path: None,
        source_signature: signature.then(|| function.clone().into()),
        generic_params: List::new(),
        parent_type: Some(key.clone()),
        impl_generic_names: List::from_single("T".into()),
        params: [
            ("self", format!("&mut {key}<__generic_0>")),
            ("idx", "Int".into()),
        ]
        .into_iter()
        .map(|(name, ty)| ParamDescriptor {
            name: name.into(),
            ty: ty.clone().into(),
            declared_ty: ty.into(),
            has_default: false,
            default_literal: None,
        })
        .collect(),
        return_type: "__generic_0".into(),
        contexts: List::new(),
        is_async: false,
        is_unsafe: false,
        intrinsic_id: None,
        is_const: false,
        decl_span: None,
        is_public: true,
        explicit_type_param_ids: None,
    };
    meta.types.insert(key.clone(), desc.clone());
    meta.types.insert("List".into(), desc);
    meta.type_declaration_order.push(key.clone());
    meta.declaration_type_bindings
        .entry(owner.into())
        .or_default()
        .insert("List".into(), Some(key.clone()));
    let mut records = List::from_single(source.clone());
    if duplicate {
        records.push(source);
    }
    meta.inherent_implementations.insert(key, records);
    meta.functions.insert(member, method.clone());
    meta.functions.insert("List.remove".into(), method);
    let bytes = encode_metadata_v2(&meta).unwrap();
    Arc::new(CoreMetadataIndex::open_owned(Arc::from(bytes.into_boxed_slice())).unwrap())
}

fn assert_transfers(index: &Arc<CoreMetadataIndex>) {
    let errors = check(index, TWO);
    assert!(errors.is_empty(), "{errors:?}");
    let bad = check(
        index,
        r#"
        fn escape() -> &mut Int {
            let mut local: Int = 1;
            let mut refs: List<&mut Int> = [&mut local];
            refs.remove(0)
        }
    "#,
    );
    assert!(
        bad.iter()
            .any(|e| e.contains("E312") && e.contains("local")),
        "{bad:?}"
    );
}

#[test]
fn only_the_registered_list_can_transfer_existing_loans() {
    let runtime = published("core.collections.list", true, false);
    assert_transfers(&runtime);
    for (owner, signature, duplicate) in [
        ("fixture.collections.list", true, false),
        ("core.collections.list", false, false),
        ("core.collections.list", true, true),
    ] {
        let other = published(owner, signature, duplicate);
        let errors = check(&other, TWO);
        assert!(
            errors
                .iter()
                .any(|e| e.contains("E312") || e.contains("E310")),
            "{owner}, signature={signature}, duplicate={duplicate}: {errors:?}"
        );
    }
    // Also exercise the shipped index when running against a release build.
    if let Some(path) = std::env::var_os("VERUM_TEST_LIBRARY_METADATA") {
        let bytes = std::fs::read(path).unwrap();
        let index =
            Arc::new(CoreMetadataIndex::open_owned(Arc::from(bytes.into_boxed_slice())).unwrap());
        assert_transfers(&index);
    }
}
