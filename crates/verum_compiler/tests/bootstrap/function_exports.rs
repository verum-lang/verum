//! Runs the actual bootstrap publication boundary on a small in-memory source unit.
use super::*;
use crate::Session;
use verum_common::List;
use verum_fast_parser::Parser;
use verum_vbc::codegen::FunctionInfo;
use verum_vbc::module::FunctionId;

#[test]
fn source_publication_replaces_stubs_and_keeps_existing_real_entries() {
    let mut session = Session::new(Default::default());
    let config = CoreConfig::new(".");
    let mut pipeline = CompilationPipeline::new_core(&mut session, config.clone());
    let preserved = FunctionInfo {
        id: FunctionId(50000),
        param_count: 1,
        param_names: List::from_iter(["original_binding".into()]).into(),
        ..Default::default()
    };
    pipeline
        .global_function_registry
        .insert("select".into(), preserved.clone());
    pipeline
        .global_function_registry
        .insert("prior.untouched".into(), preserved.clone());
    pipeline.global_function_registry.insert(
        "bundle.alpha.select".into(),
        FunctionInfo {
            id: FunctionId(verum_vbc::stub_ranges::STAGE1_BASE),
            param_count: 1,
            ..Default::default()
        },
    );
    let module = StdlibModule {
        name: "bundle".into(),
        source_files: List::new().into(),
        dependencies: List::new().into(),
    };
    let alpha = Parser::new("module alpha; public fn select<T>(value: T)->T {value}")
        .parse_module()
        .unwrap();
    let beta = Parser::new(
        "module beta; public fn apply<T,F:fn(T)->T>(value:T, callback:F)->T {callback(value)}",
    )
    .parse_module()
    .unwrap();
    let (artifact, count, unavailable) = pipeline
        .compile_core_module_from_ast(
            &module,
            &[("bundle.alpha", &alpha), ("bundle.beta", &beta)],
            &config,
            &verum_ast::cfg::TargetConfig::host(),
            &[],
        )
        .expect("small source-driven bootstrap unit");
    assert!(unavailable.is_empty(), "unexpected operations: {unavailable:?}");
    assert!(count >= 2);
    let selected = &pipeline.global_function_registry["bundle.alpha.select"];
    assert!(!verum_vbc::stub_ranges::is_stub_id(selected.id.0));
    assert_eq!(selected.param_names.as_slice(), &["value"]);
    assert_eq!(selected.explicit_type_param_ids.len(), 1);
    assert_eq!(
        format!("{:?}", pipeline.global_function_registry["select"]),
        format!("{preserved:?}")
    );
    assert_eq!(
        format!("{:?}", pipeline.global_function_registry["prior.untouched"]),
        format!("{preserved:?}")
    );
    let callable = &pipeline.global_function_registry["bundle.beta.apply"];
    assert_eq!(callable.param_count, 2);
    assert_eq!(callable.explicit_type_param_ids.len(), 2);
    let bytes = verum_vbc::serialize::serialize_module(&artifact).unwrap();
    let decoded = verum_vbc::deserialize::deserialize_module(&bytes).unwrap();
    assert!(decoded.functions.iter().any(|function| {
        decoded
            .get_string(function.name)
            .is_some_and(|name| name.ends_with("select"))
    }));
}

#[test]
fn source_publication_strips_producer_pool_nominal_types_from_global_registry() {
    use verum_vbc::types::{TypeId, TypeRef};

    let mut session = Session::new(Default::default());
    let config = CoreConfig::new(".");
    let mut pipeline = CompilationPipeline::new_core(&mut session, config.clone());
    let module = StdlibModule {
        name: "bundle".into(),
        source_files: List::new().into(),
        dependencies: List::new().into(),
    };
    let bag = Parser::new(
        r#"
module bag;
public type Bag<T> is { n: Int };
implement<T> Bag<T> {
    public fn make() -> Bag<T> { Bag { n: 0 } }
    public fn push(&mut self, value: T) { let _ = value; self.n = self.n + 1; }
    public fn count(&self) -> Int { self.n }
}
"#,
    )
    .parse_module()
    .unwrap();
    let (_artifact, count, unavailable) = pipeline
        .compile_core_module_from_ast(
            &module,
            &[("bundle.bag", &bag)],
            &config,
            &verum_ast::cfg::TargetConfig::host(),
            &[],
        )
        .expect("compile bag");
    assert!(unavailable.is_empty(), "unexpected operations: {unavailable:?}");
    assert!(count >= 3);

    let push = &pipeline.global_function_registry["bundle.bag.Bag.push"];
    assert!(
        push.callable_signature.is_none(),
        "global_function_registry must not retain producer-pool callable_signature: {:?}",
        push.callable_signature
    );
    let make = &pipeline.global_function_registry["bundle.bag.Bag.make"];
    assert!(
        make.callable_signature.is_none(),
        "global_function_registry must not retain producer-pool callable_signature"
    );
    assert!(
        make.return_type.is_none(),
        "global_function_registry must not retain producer-pool nominal return_type: {:?}",
        make.return_type
    );
    let count_fn = &pipeline.global_function_registry["bundle.bag.Bag.count"];
    assert!(count_fn.callable_signature.is_none());
    assert_eq!(
        count_fn.return_type,
        Some(TypeRef::Concrete(TypeId::INT)),
        "pool-independent builtin return_type (Int) should be preserved"
    );
}

#[test]
fn source_publication_skips_synthetic_nominal_constructors_in_global_registry() {
    let mut session = Session::new(Default::default());
    let config = CoreConfig::new(".");
    let mut pipeline = CompilationPipeline::new_core(&mut session, config.clone());
    let module = StdlibModule {
        name: "bundle".into(),
        source_files: List::new().into(),
        dependencies: List::new().into(),
    };
    let sys = Parser::new(
        r#"
module sys;
public type FileDesc is (Int32);
implement FileDesc {
    public fn make(raw: Int32) -> FileDesc { FileDesc(raw) }
    public fn raw(&self) -> Int32 { self.0 }
}
"#,
    )
    .parse_module()
    .unwrap();
    let (_artifact, count, unavailable) = pipeline
        .compile_core_module_from_ast(
            &module,
            &[("bundle.sys", &sys)],
            &config,
            &verum_ast::cfg::TargetConfig::host(),
            &[],
        )
        .expect("compile sys");
    assert!(unavailable.is_empty(), "unexpected operations: {unavailable:?}");
    assert!(count >= 2);
    assert!(
        !pipeline.global_function_registry.contains_key("FileDesc"),
        "synthetic nominal constructor bare alias must not leak into global_function_registry"
    );
    assert!(
        !pipeline.global_function_registry.contains_key("bundle.sys.FileDesc"),
        "synthetic nominal constructor must not leak into global_function_registry"
    );
    assert!(
        pipeline
            .global_function_registry
            .contains_key("bundle.sys.FileDesc.raw"),
        "real methods on the newtype must still be published"
    );
}

#[test]
fn unavailable_operation_keeps_the_file_owner_and_byte_offset_in_a_group() {
    let mut session = Session::new(Default::default());
    let config = CoreConfig::new(".");
    let mut pipeline = CompilationPipeline::new_core(&mut session, config.clone());
    let module = StdlibModule {
        name: "bundle".into(),
        source_files: List::new().into(),
        dependencies: List::new().into(),
    };
    let other = Parser::new("module other; public fn answer() -> Int { 42 }")
        .parse_module()
        .unwrap();
    let source = r#"module nested;
        // Кириллица puts the byte offset beyond the character offset.
        public fn probe(n: Int) -> Int { @intrinsic("unregistered.bootstrap_probe", n) }
    "#;
    let nested = Parser::new(source).parse_module().unwrap();
    let (_, _, unavailable) = pipeline
        .compile_core_module_from_ast(
            &module,
            &[("bundle.other", &other), ("bundle.nested", &nested)],
            &config,
            &verum_ast::cfg::TargetConfig::host(),
            &[],
        )
        .expect("record a trap for an unavailable operation");
    assert_eq!(unavailable.len(), 1);
    let site = &unavailable[0];
    assert_eq!(site.module.as_str(), "bundle.nested");
    assert_eq!(site.offset as usize, source.find("@intrinsic").unwrap());
    assert_eq!(site.operation.as_str(), r#"@intrinsic("unregistered.bootstrap_probe")"#);
    assert_eq!(site.function.as_str().rsplit('.').next(), Some("probe"));
}
