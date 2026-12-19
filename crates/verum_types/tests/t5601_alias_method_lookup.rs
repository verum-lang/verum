//! Regression tests for T5601: canonicalizing bare nominal heads in stdlib
//! type aliases (`IoResult<T> -> core.base.result.Result<T, core.io.protocols.IoError>`)
//! so inherent method lookup (`File.open("x").unwrap()`, `.is_ok()`) resolves
//! identically under BOTH in-memory `CoreMetadata` and sharded `VRMETA2\0`
//! `CoreMetadataIndex`, while failing closed on nonexistent methods.

use std::sync::Arc;
use verum_ast::FileId;
use verum_common::{List, Maybe, OrderedMap, ResourceDiscipline, Text};
use verum_fast_parser::VerumParser;
use verum_types::{
    CoreMetadataIndex, TypeChecker,
    core_metadata::{
        CORE_METADATA_VERSION, CoreMetadata, FunctionDescriptor, GenericParam, ParamDescriptor,
        TypeDescriptor, TypeDescriptorKind, VariantCase, VariantPayload,
    },
    core_metadata_index::encode_metadata_v2,
};

fn make_generic_param(name: &str) -> GenericParam {
    GenericParam {
        name: name.into(),
        bounds: List::new(),
        default: Maybe::None,
        type_bounds: List::new(),
        pid: Maybe::None,
    }
}

fn make_param(name: &str, ty: &str) -> ParamDescriptor {
    ParamDescriptor {
        name: name.into(),
        ty: ty.into(),
        has_default: false,
        default_literal: None,
        declared_ty: ty.into(),
    }
}

fn make_fn(
    name: &str,
    module_path: &str,
    parent_type: Option<&str>,
    impl_generics: &[&str],
    params: Vec<ParamDescriptor>,
    return_type: &str,
) -> FunctionDescriptor {
    FunctionDescriptor {
        name: name.into(),
        module_path: module_path.into(),
        origin_module_path: Some(module_path.into()),
        generic_params: List::new(),
        params: params.into_iter().collect(),
        return_type: return_type.into(),
        contexts: List::new(),
        is_async: false,
        is_unsafe: false,
        intrinsic_id: None,
        parent_type: parent_type.map(Text::from),
        impl_generic_names: impl_generics.iter().map(|s| Text::from(*s)).collect(),
        is_const: false,
        decl_span: None,
        is_public: true,
        source_signature: None,
        explicit_type_param_ids: None,
    }
}

fn make_type(
    name: &str,
    module_path: &str,
    generic_params: List<GenericParam>,
    kind: TypeDescriptorKind,
    methods: &[&str],
) -> TypeDescriptor {
    TypeDescriptor {
        source_declaration: Maybe::None,
        name: name.into(),
        module_path: module_path.into(),
        origin_module_path: Maybe::Some(module_path.into()),
        generic_params,
        kind,
        size: Maybe::None,
        alignment: Maybe::None,
        methods: methods.iter().map(|m| Text::from(*m)).collect(),
        implements: List::new(),
        decl_span: Maybe::None,
        is_transparent_wrapper: false,
        resource_discipline: ResourceDiscipline::Unrestricted,
        is_public: true,
    }
}

fn synthetic_io_result_metadata() -> CoreMetadata {
    let mut meta = CoreMetadata {
        version: CORE_METADATA_VERSION,
        ..Default::default()
    };

    // 1. core.base.result.Result<T, E> with inherent methods `unwrap` and `is_ok`
    let result_td = make_type(
        "Result",
        "core.base.result",
        [make_generic_param("T"), make_generic_param("E")]
            .into_iter()
            .collect(),
        TypeDescriptorKind::Variant {
            cases: [
                VariantCase {
                    name: "Ok".into(),
                    payload: Maybe::Some(VariantPayload::Tuple(
                        [Text::from("T")].into_iter().collect(),
                    )),
                },
                VariantCase {
                    name: "Err".into(),
                    payload: Maybe::Some(VariantPayload::Tuple(
                        [Text::from("E")].into_iter().collect(),
                    )),
                },
            ]
            .into_iter()
            .collect(),
        },
        &["unwrap", "is_ok"],
    );
    meta.types
        .insert("core.base.result.Result".into(), result_td.clone());
    meta.types.insert("Result".into(), result_td);

    let unwrap_fn = make_fn(
        "unwrap",
        "core.base.result",
        Some("core.base.result.Result"),
        &["T", "E"],
        vec![make_param("self", "Result<T, E>")],
        "T",
    );
    meta.functions
        .insert("core.base.result.Result.unwrap".into(), unwrap_fn.clone());
    meta.functions.insert("Result.unwrap".into(), unwrap_fn);

    let is_ok_fn = make_fn(
        "is_ok",
        "core.base.result",
        Some("core.base.result.Result"),
        &["T", "E"],
        vec![make_param("self", "&Result<T, E>")],
        "Bool",
    );
    meta.functions
        .insert("core.base.result.Result.is_ok".into(), is_ok_fn.clone());
    meta.functions.insert("Result.is_ok".into(), is_ok_fn);

    // 2. core.io.protocols.IoError
    let io_error_td = make_type(
        "IoError",
        "core.io.protocols",
        List::new(),
        TypeDescriptorKind::Record {
            fields: List::new(),
        },
        &[],
    );
    meta.types
        .insert("core.io.protocols.IoError".into(), io_error_td.clone());
    meta.types.insert("IoError".into(), io_error_td);

    // 3. core.io.protocols.IoResult<T> = Result<T, IoError> (bare nominal heads!)
    let io_result_td = make_type(
        "IoResult",
        "core.io.protocols",
        [make_generic_param("T")].into_iter().collect(),
        TypeDescriptorKind::Alias {
            target: "Result<T, IoError>".into(),
        },
        &[],
    );
    meta.types
        .insert("core.io.protocols.IoResult".into(), io_result_td.clone());
    meta.types.insert("IoResult".into(), io_result_td);

    // 4. core.io.file.File with static `open(&Text) -> IoResult<File>` and `close(&self) -> Bool`
    let file_td = make_type(
        "File",
        "core.io.file",
        List::new(),
        TypeDescriptorKind::Record {
            fields: List::new(),
        },
        &["open", "close"],
    );
    meta.types
        .insert("core.io.file.File".into(), file_td.clone());
    meta.types.insert("File".into(), file_td);

    let open_fn = make_fn(
        "open",
        "core.io.file",
        Some("core.io.file.File"),
        &[],
        vec![make_param("path", "&Text")],
        "IoResult<File>",
    );
    meta.functions
        .insert("core.io.file.File.open".into(), open_fn.clone());
    meta.functions.insert("File.open".into(), open_fn);

    let close_fn = make_fn(
        "close",
        "core.io.file",
        Some("core.io.file.File"),
        &[],
        vec![make_param("self", "&File")],
        "Bool",
    );
    meta.functions
        .insert("core.io.file.File.close".into(), close_fn.clone());
    meta.functions.insert("File.close".into(), close_fn);

    meta.declaration_type_bindings
        .insert("core.io.file".into(), OrderedMap::new());
    meta
}

fn check_source(index: Arc<CoreMetadataIndex>, source: &str) -> Result<(), String> {
    let parser = VerumParser::new();
    let module = parser
        .parse_module_str(source, FileId::new(1))
        .map_err(|e| format!("parse error: {e:?}"))?;
    let mut checker = TypeChecker::new_with_core_index(index);
    for item in &module.items {
        checker.check_item(item).map_err(|e| format!("{e:?}"))?;
    }
    Ok(())
}

#[test]
fn t5601_alias_inherent_methods_resolve_in_memory_and_sharded_vrmeta2() {
    let meta = synthetic_io_result_metadata();
    let v2_bytes = encode_metadata_v2(&meta).expect("encode VRMETA2");
    let in_memory = Arc::new(CoreMetadataIndex::from_metadata(Arc::new(meta)));
    let sharded = Arc::new(
        CoreMetadataIndex::open_owned(Arc::from(v2_bytes.into_boxed_slice()))
            .expect("open VRMETA2"),
    );
    assert!(sharded.is_sharded());

    let positive = r#"
fn check_ok(p: &Text) -> Bool {
    let r = File.open(p);
    let ok: Bool = r.is_ok();
    let f: File = File.open(p).unwrap();
    let closed: Bool = f.close();
    ok && closed
}
"#;
    let negative = r#"
fn check_bad(p: &Text) -> Int {
    File.open(p).no_such_method()
}
"#;

    for (label, index) in [("in-memory", in_memory), ("sharded-VRMETA2", sharded)] {
        check_source(index.clone(), positive).unwrap_or_else(|e| {
            panic!("[{label}] T5601 positive IoResult<File>.is_ok/.unwrap failed: {e}")
        });
        let err = check_source(index, negative).expect_err(&format!(
            "[{label}] T5601 negative control: .no_such_method() must fail"
        ));
        assert!(
            err.contains("no_such_method") || err.contains("MethodNotFound"),
            "[{label}] expected MethodNotFound for no_such_method, got: {err}"
        );
    }
}
