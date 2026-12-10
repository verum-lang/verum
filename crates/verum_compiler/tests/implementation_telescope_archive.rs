//! Implementation quantifiers survive actual source, VBC, archive and sidecar boundaries.
use std::sync::Arc;
use verum_common::{List, Text};
use verum_compiler::archive_metadata::archive_to_core_metadata;
use verum_fast_parser::Parser;
use verum_types::{TypeChecker, core_metadata::CoreMetadata};
use verum_vbc::{
    archive::{ArchiveBuilder, read_archive, write_archive},
    codegen::{CodegenConfig, VbcCodegen},
    deserialize::deserialize_module,
    module::VbcModule,
    serialize::serialize_module,
};

const OWNER: &str = "core.impl_telescope";
const GENERIC: &str = r#"
module core.impl_telescope;
public type Evidence is protocol { type Carrier; fn index(&self) -> Int; };
public type Cell<N: meta Int> is { value: () };
implement<N: meta Int{>=0}> Evidence for Cell<N> { type Carrier = Cell<N>; fn index(&self) -> Int { N } }
"#;

fn diagnostics(checker: &mut TypeChecker, source: &str) -> Vec<String> {
    let ast = Parser::new(source)
        .parse_module()
        .expect("actual source grammar");
    checker.register_stdlib_types_for_module(&ast);
    let mut errors = checker
        .prepare_module_declarations(&ast)
        .iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>();
    for item in &ast.items {
        if let Err(error) = checker.check_item(item) {
            errors.push(error.to_string());
        }
    }
    errors.extend(
        checker
            .take_deferred_errors()
            .iter()
            .map(ToString::to_string),
    );
    errors.extend(
        checker
            .diagnostics()
            .iter()
            .filter(|d| d.is_error())
            .map(|d| format!("{d:?}")),
    );
    errors
}

fn source_module(source: &str) -> VbcModule {
    let mut checker = TypeChecker::new();
    checker.register_primitives();
    checker.set_current_module_path(OWNER);
    let errors = diagnostics(&mut checker, source);
    assert!(
        errors.is_empty(),
        "source producer must typecheck: {errors:?}"
    );
    let ast = Parser::new(source).parse_module().unwrap();
    VbcCodegen::with_config(CodegenConfig::new(OWNER))
        .compile_module(&ast)
        .expect("actual declarations compile")
}

fn publish(module: &VbcModule) -> Result<CoreMetadata, String> {
    let wire = serialize_module(module).map_err(|e| e.to_string())?;
    let restored = deserialize_module(&wire).map_err(|e| e.to_string())?;
    let mut builder = ArchiveBuilder::new();
    builder
        .add_module(OWNER, &restored, &[])
        .map_err(|e| e.to_string())?;
    let mut bytes = List::new();
    write_archive(&builder.finish(), &mut bytes).map_err(|e| e.to_string())?;
    let archive =
        read_archive(std::io::Cursor::new(bytes.as_slice())).map_err(|e| e.to_string())?;
    let metadata = archive_to_core_metadata(&archive).map_err(|e| e.to_string())?;
    let sidecar =
        verum_types::core_metadata::encode_metadata(&metadata).map_err(|e| e.to_string())?;
    verum_types::core_metadata::decode_metadata(&sidecar).map_err(|e| e.to_string())
}

fn consumer_errors(metadata: &CoreMetadata, source: &str, eager: bool) -> Vec<String> {
    let mut registry = verum_modules::ModuleRegistry::new();
    registry.register(verum_modules::ModuleInfo::new(
        verum_modules::ModuleId::new(0),
        verum_modules::ModulePath::from_str(OWNER),
        Parser::new("").parse_module().unwrap(),
        verum_ast::FileId::new(0),
        Text::new(),
    ));
    let metadata = Arc::new(metadata.clone());
    let mut checker = if eager {
        TypeChecker::with_minimal_context()
    } else {
        TypeChecker::new_with_core(metadata.clone())
    };
    checker.register_primitives();
    checker.set_current_module_path("consumer");
    checker.set_module_registry_direct(registry);
    if eager {
        checker.load_core_eager(metadata);
    }
    diagnostics(&mut checker, source)
}

#[test]
fn value_implementation_telescope_survives_publication_and_both_consumers() {
    let module = source_module(GENERIC);
    let original = module
        .types
        .iter()
        .flat_map(|ty| &ty.protocols)
        .find_map(|implementation| implementation.source_implementation.clone())
        .expect("ordinary generic implementation retains its declaration");
    let metadata = publish(&module).expect("actual generic implementation archive");
    assert!(
        metadata
            .implementations
            .iter()
            .any(|implementation| implementation.source_implementation.as_ref() == Some(&original))
    );
    for eager in [false, true] {
        let good = consumer_errors(
            &metadata,
            "mount core.impl_telescope.{Cell,Evidence}; fn require<T:Evidence>(x:T)->T{x} fn probe(x:Cell<7>)->Cell<7>{require(x)}",
            eager,
        );
        assert!(good.is_empty(), "eager={eager}: {good:?}");
        let bad = consumer_errors(
            &metadata,
            "mount core.impl_telescope.{Cell,Evidence}; fn require<T:Evidence>(x:T)->T{x} fn probe(x:Cell<-1>)->Cell<-1>{require(x)}",
            eager,
        );
        assert!(
            bad.iter().any(|error| error.contains("Evidence")
                && (error.contains("bound")
                    || error.contains("Bound")
                    || error.contains("implement"))),
            "actual domain refusal, eager={eager}: {bad:?}"
        );
        let method = consumer_errors(
            &metadata,
            "mount core.impl_telescope.Cell; fn probe(x:Cell<7>)->Int{x.index()}",
            eager,
        );
        assert!(
            method.is_empty(),
            "owned method consumer, eager={eager}: {method:?}"
        );
        let wrong_method = consumer_errors(
            &metadata,
            "mount core.impl_telescope.Cell; fn probe(x:Cell<7>)->Bool{x.index()}",
            eager,
        );
        assert!(
            wrong_method
                .iter()
                .any(|error| error.contains("Int") && error.contains("Bool")),
            "actual method result mismatch, eager={eager}: {wrong_method:?}"
        );
        let associated = consumer_errors(
            &metadata,
            "mount core.impl_telescope.Cell; type Selected is Cell<7>; fn probe(x:Selected.Carrier)->Cell<7>{x}",
            eager,
        );
        assert!(
            associated.is_empty(),
            "exact associated owner, eager={eager}: {associated:?}"
        );
    }
}

#[test]
fn erased_implementation_telescope_is_rejected_by_archive_and_sidecar_admission() {
    let mut module = source_module(GENERIC);
    let mut metadata = publish(&module).expect("positive archive control");
    for implementation in module.types.iter_mut().flat_map(|ty| &mut ty.protocols) {
        implementation.source_implementation = None;
    }
    let error = publish(&module).expect_err("archive may not guess a lost telescope");
    assert!(
        error.contains("declaration-owned source telescope"),
        "{error}"
    );
    for implementation in &mut metadata.implementations {
        implementation.source_implementation = None;
    }
    let error = verum_types::core_metadata::encode_metadata(&metadata)
        .expect_err("sidecar may not certify erased implementation authority");
    assert!(
        error.contains("declaration-owned source telescope"),
        "{error}"
    );
}

#[test]
fn concrete_source_implementation_also_retains_its_declared_header() {
    let mut module = source_module(
        r#"
        module core.impl_telescope;
        public type Evidence is protocol {};
        public type Owner is { value: Int };
        implement Evidence for Owner {}
    "#,
    );
    publish(&module).expect("actual concrete implementation archive");
    let mut count = 0;
    for implementation in module.types.iter_mut().flat_map(|ty| &mut ty.protocols) {
        if implementation.source_implementation.take().is_some() {
            count += 1;
        }
    }
    assert_eq!(count, 1);
    let error = publish(&module)
        .expect_err("concrete runtime owner is not a replacement for its declaration");
    assert!(
        error.contains("declaration-owned source telescope"),
        "{error}"
    );
}

#[test]
fn declaration_carrier_preserves_constants_and_proof_obligations_without_certifying_them() {
    let module = Parser::new(
        r#"implement<T> Evidence for Owner<T> {
        const count: Int = 7;
        proof law by assumption;
        fn observe(&self)->Int { 7 }
    }"#,
    )
    .parse_module()
    .expect("actual implementation grammar");
    let verum_ast::ItemKind::Impl(original) = &module.items[0].kind else {
        panic!("implementation")
    };
    let carrier = verum_ast::source_implementation::AssociatedImplementationSource::new(
        OWNER.into(),
        original,
    )
    .expect("bounded retained declarations");
    let restored = carrier.declaration().unwrap();
    assert_eq!(restored.generics, original.generics);
    assert_eq!(restored.kind, original.kind);
    assert_eq!(restored.items[0], original.items[0]);
    assert_eq!(restored.items[1], original.items[1]);
    let verum_ast::decl::ImplItemKind::Function(function) = &restored.items[2].kind else {
        panic!("method")
    };
    assert!(
        function.body.is_none(),
        "runtime bodies are not part of declaration authority"
    );
}

#[test]
fn borrowed_receiver_keeps_its_shape_under_the_nominal_attachment_owner() {
    let module = source_module(
        r#"module core.impl_telescope;
        public type Evidence is protocol { type Carrier; };
        public type Owner<T> is { value: T };
        implement<T> Evidence for &Owner<T> { type Carrier = T; }
    "#,
    );
    let metadata =
        publish(&module).expect("borrowed target remains attached to its real nominal owner");
    for eager in [false, true] {
        let good = consumer_errors(
            &metadata,
            "mount core.impl_telescope.{Owner,Evidence}; fn require<T:Evidence>(x:T)->T{x} fn probe(x:&Owner<Int>)->&Owner<Int>{require(x)}",
            eager,
        );
        assert!(good.is_empty(), "borrowed receiver eager={eager}: {good:?}");
        let bad = consumer_errors(
            &metadata,
            "mount core.impl_telescope.{Owner,Evidence}; fn require<T:Evidence>(x:T)->T{x} fn probe(x:Owner<Int>)->Owner<Int>{require(x)}",
            eager,
        );
        assert!(
            bad.iter().any(|error| error.contains("Evidence")
                && (error.contains("bound")
                    || error.contains("Bound")
                    || error.contains("implement"))),
            "the attachment owner alone does not implement Evidence, eager={eager}: {bad:?}"
        );
    }
}

#[test]
fn open_static_implementation_keeps_its_receiver_and_member_across_publication() {
    let mut module = source_module(r#"
        module core.impl_telescope;
        public type Build<A> is protocol { fn build(input:A)->Self; };
        implement<T> Build<T> for T { fn build(input:T)->T { input } }
        public type Number is { value:Int };
        public type Label is { value:Int };
        implement Build<Number> for Label { fn build(input:Number)->Label { Label { value: input.value } } }
    "#);
    let metadata = publish(&module).expect("generic static implementation archive and sidecar");
    let row = metadata.implementations.iter().find(|row| row.target_type == "T"
        && row.protocol == "Build").expect("published receiver is the declaration's own parameter");
    assert_eq!(row.protocol_args.as_slice(), [Text::from("T")]);
    assert!(!metadata.functions.keys().any(|name| name.ends_with(".T.build")));
    let client = "mount core.impl_telescope.{Build,Number,Label}; fn bind<A,B:Build<A>>(input:A)->B{B.build(input)}";
    for eager in [false, true] {
        for target in ["Number", "Label"] {
            let good = consumer_errors(&metadata, &format!("{client} fn probe(x:Number)->{target}{{bind<Number,{target}>(x)}}"), eager);
            assert!(good.is_empty(), "eager={eager} target={target}: {good:?}");
        }
        let bad = consumer_errors(&metadata, &format!("{client} fn probe(x:Label)->Number{{bind<Label,Number>(x)}}"), eager);
        assert!(bad.iter().any(|error| error.contains("Build")), "eager={eager}: {bad:?}");
    }

    let mut mislabeled = metadata;
    let row = mislabeled.implementations.iter_mut().find(|row| row.target_type == "T").unwrap();
    row.target_type = "Number".into();
    let error = TypeChecker::validate_source_implementation_metadata(Arc::new(mislabeled)).unwrap_err();
    assert!(error.to_string().contains("open implementation target differs"), "{error}");

    let concrete_method = module.types.iter().flat_map(|ty| &ty.protocols)
        .find_map(|row| row.methods.first().copied()).unwrap();
    let open = module.types.iter_mut().flat_map(|ty| &mut ty.blanket_implementations).next().unwrap();
    open.methods[0] = concrete_method;
    let error = publish(&module).expect_err("a concrete method cannot supply the generic body's slot");
    assert!(error.contains("receiver") || error.contains("implementation"), "{error}");
}

#[test]
fn materialized_blanket_impl_on_concrete_receiver_publishes_and_rejects_forged_slots() {
    let source = r#"
        module core.impl_telescope;
        public type Display is protocol {
            fn fmt(&self) -> Int;
        };
        public type ToString is protocol {
            fn to_string(&self) -> Int;
            fn to_string_twice(&self) -> Int { self.to_string() + self.to_string() }
        };
        implement<T: Display> ToString for T {
            fn to_string(&self) -> Int { self.fmt() }
        }
        public type ParseError is { public code: Int };
        public type OtherError is { public code: Int };
        public type PlainNoDisplay is { public code: Int };
        implement ParseError {
            public fn to_string_other(&self) -> Int { self.code + 1 }
        }
        implement Display for ParseError {
            fn fmt(&self) -> Int { self.code }
        }
        implement Display for OtherError {
            fn fmt(&self) -> Int { self.code + 10 }
        }
    "#;
    let module = source_module(source);
    let to_string_proto_id = module
        .types
        .iter()
        .find(|ty| module.get_string(ty.name) == Some("ToString"))
        .expect("ToString protocol")
        .id
        .0;
    let parse_error = module
        .types
        .iter()
        .find(|ty| module.get_string(ty.name) == Some("ParseError"))
        .expect("ParseError descriptor");
    let blanket_row_idx = parse_error
        .protocols
        .iter()
        .position(|row| row.protocol.0 == to_string_proto_id && !row.methods.is_empty())
        .expect("materialized ToString blanket row on ParseError");
    let blanket_method_id = parse_error.protocols[blanket_row_idx].methods[0];
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let decoded = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    let metadata =
        publish(&decoded).unwrap_or_else(|e| panic!("same-module materialized blanket should publish: {e}"));

    // Multiple concrete Display receivers deduplicate into one canonical blanket descriptor
    // owned by the blanket's type parameter under the declaring protocol, and concrete
    // runtime specializations stay out of metadata.functions.
    let blanket_rows: Vec<_> = metadata
        .implementations
        .iter()
        .filter(|row| row.protocol == "ToString")
        .collect();
    assert_eq!(blanket_rows.len(), 1, "expected 1 canonical ToString blanket descriptor: {blanket_rows:?}");
    assert_eq!(blanket_rows[0].target_type.as_str(), "T");
    assert!(!metadata.functions.keys().any(|name| name.ends_with(".ParseError.to_string")));
    assert!(!metadata.functions.keys().any(|name| name.ends_with(".OtherError.to_string")));

    // Eager consumer resolves ToString for Display types and rejects non-Display types.
    let good = consumer_errors(
        &metadata,
        "mount core.impl_telescope.{Display,ToString,ParseError,OtherError}; fn show<X:ToString>(x:X)->Int{x.to_string()} fn probe(a:ParseError,b:OtherError)->Int{show(a)+show(b)}",
        true,
    );
    assert!(good.is_empty(), "eager blanket consumer: {good:?}");
    let bad = consumer_errors(
        &metadata,
        "mount core.impl_telescope.{ToString,PlainNoDisplay}; fn show<X:ToString>(x:X)->Int{x.to_string()} fn probe(x:PlainNoDisplay)->Int{show(x)}",
        true,
    );
    assert!(
        bad.iter().any(|error| error.contains("ToString") || error.contains("Display")),
        "PlainNoDisplay must not satisfy ToString without Display: {bad:?}"
    );

    // Cross-submodule materialized blanket: the trigger `implement Display for ParseError`
    // lives in a sibling submodule (`core.impl_telescope.errors`) while the blanket
    // `implement<T: Display> ToString for T` lives in `core.impl_telescope`.
    let mut cross_sub = decoded.clone();
    let sub_owner = cross_sub.intern_string("core.impl_telescope.errors");
    cross_sub
        .functions
        .iter_mut()
        .find(|f| f.id.0 == blanket_method_id)
        .unwrap()
        .origin_module = Some(sub_owner);
    let _metadata_cross = publish(&cross_sub)
        .unwrap_or_else(|e| panic!("cross-submodule materialized blanket should publish: {e}"));

    // Negative control: forging a different method from ParseError into the
    // materialized blanket slot must be rejected (implementation_scope disagrees).
    let other_method = decoded
        .functions
        .iter()
        .find(|f| {
            f.source_signature
                .as_ref()
                .is_some_and(|s| s.name.name == "to_string_other")
        })
        .expect("inherent to_string_other")
        .id
        .0;
    let mut forged = decoded.clone();
    let pe = forged
        .types
        .iter_mut()
        .find(|ty| decoded.get_string(ty.name) == Some("ParseError"))
        .unwrap();
    pe.protocols[blanket_row_idx].methods[0] = other_method;
    let f = forged
        .functions
        .iter_mut()
        .find(|f| f.id.0 == other_method)
        .unwrap();
    f.source_signature.as_mut().unwrap().name.name = "to_string".into();
    f.declaration_identity.as_mut().unwrap().source_name = decoded
        .functions
        .iter()
        .find(|func| {
            func.source_signature
                .as_ref()
                .is_some_and(|s| s.name.name == "to_string")
        })
        .unwrap()
        .declaration_identity
        .as_ref()
        .unwrap()
        .source_name;
    let err = publish(&forged).expect_err("forged inherent method in materialized blanket slot must fail");
    assert!(
        err.contains("disagrees") || err.contains("signature"),
        "unexpected error: {err}"
    );
}
