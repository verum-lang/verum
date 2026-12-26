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
fn eager_member_signatures_require_the_completed_receiver_implementations() {
    let source = r#"
        module core.impl_telescope;
        public type Peer is protocol { fn peek(&self) -> Int; };
        public type StreamProtocol is protocol { fn poll_next(&self) -> Int; };
        public type StreamNext<S: StreamProtocol> is { public stream: S };
        public type AsyncEventStream is { public value: Int };
        implement Peer for AsyncEventStream {
            fn peek(&self) -> Int { self.value }
        }
        implement StreamProtocol for AsyncEventStream {
            fn poll_next(&self) -> Int { self.value }
        }
        implement AsyncEventStream {
            public fn next_event(self) -> StreamNext<AsyncEventStream> {
                StreamNext { stream: self }
            }
        }
    "#;
    let mut metadata = publish(&source_module(source)).expect("bounded member archive");
    let load = |snapshot: &CoreMetadata| {
        let mut registry = verum_modules::ModuleRegistry::new();
        let modules = verum_types::module_projection::project_modules(snapshot, None, |_| {
            registry.allocate_id()
        })
        .unwrap();
        for module in modules {
            registry.register(module);
        }
        let mut checker = TypeChecker::with_minimal_context();
        checker.set_current_module_path("outside");
        checker.set_module_registry_direct(registry);
        checker.register_builtins();
        checker.load_core_eager(Arc::new(snapshot.clone()));
        checker
    };

    // Both positions of the required implementation must work, including
    // when an unrelated sibling first resolves the common receiver.
    assert_eq!(metadata.implementations.len(), 2);
    for _ in 0..2 {
        let mut checker = load(&metadata);
        let errors = diagnostics(&mut checker, "fn main() {}");
        assert!(errors.is_empty(), "eager registration: {errors:?}");
        let errors = diagnostics(
            &mut checker,
            "mount core.impl_telescope.{AsyncEventStream, StreamNext};
             fn use_next(s: AsyncEventStream) -> StreamNext<AsyncEventStream> { s.next_event() }",
        );
        assert!(errors.is_empty(), "bounded method: {errors:?}");
        metadata.implementations.reverse();
    }

    // Keep Peer, the receiver and the method intact. Its result type must
    // still be checked even when the consumer never references the receiver.
    metadata.implementations.retain(|implementation| {
        !matches!(
            implementation.protocol.as_str(),
            "StreamProtocol" | "core.impl_telescope.StreamProtocol"
        )
    });
    assert_eq!(metadata.implementations.len(), 1);
    let errors = diagnostics(&mut load(&metadata), "fn main() {}");
    assert!(
        errors.iter().any(|error| error.contains("no implementation proves")
            && error.contains("AsyncEventStream:")
            && error.contains("StreamProtocol under its declared assumptions")),
        "missing StreamProtocol evidence: {errors:?}"
    );
}

#[test]
fn cyclic_member_signatures_load_on_an_ordinary_stack_and_reject_a_missing_owner() {
    const COUNT: usize = 48;
    let mut source = Text::from("module core.impl_telescope;\n");
    for i in 0..COUNT {
        source.push_str(&format!("public type Link{i} is {{ public value: Int }};\n"));
    }
    for i in 0..COUNT {
        let next = (i + 1) % COUNT;
        source.push_str(&format!(
            "implement Link{i} {{ public fn read(&self, x: Link{next}) -> Int {{ x.value }} }}\n"
        ));
    }
    let mut metadata = publish(&source_module(source.as_str())).expect("cyclic signatures");
    let client = "mount core.impl_telescope.{Link0, Link1, Link2};";
    for eager in [false, true] {
        let good = format!("{client} fn test(a: Link0, b: Link1) -> Int {{ a.read(b) }}");
        let errors = consumer_errors(&metadata, &good, eager);
        assert!(errors.is_empty(), "eager={eager}: {errors:?}");
        let bad = format!("{client} fn test(a: Link0, b: Link2) -> Int {{ a.read(b) }}");
        assert!(!consumer_errors(&metadata, &bad, eager).is_empty());
    }

    // The last member must be admitted, even though its parameter closes
    // the cycle. Removing its owned method cannot silently cut the walk.
    let method = format!("Link{}.read", COUNT - 1);
    let qualified = format!("{OWNER}.{method}");
    let removed = metadata.functions.remove(&Text::from(qualified.as_str()));
    let alias = metadata.functions.remove(&Text::from(method.as_str()));
    assert!(removed.is_some() || alias.is_some());
    let error = TypeChecker::validate_source_implementation_metadata(Arc::new(metadata))
        .expect_err("missing owned descriptor must fail");
    assert!(error.to_string().contains(&qualified), "{error}");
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
    std::sync::Arc::make_mut(f.source_signature.as_mut().unwrap()).name.name = "to_string".into();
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

#[test]
fn reference_receiver_protocol_impl_retains_nominal_parent_type() {
    let source = r#"
        module core.impl_telescope;
        public type Combine<Rhs> is protocol {
            type Output;
            fn combine(self, rhs: Rhs) -> Self.Output;
        };
        public type Bucket<T> is { item: T };
        implement<T> Combine<&Bucket<T>> for &Bucket<T> {
            type Output = Int;
            fn combine(self, _rhs: &Bucket<T>) -> Int { 7 }
        }
    "#;
    let module = source_module(source);
    let bucket_id = module
        .types
        .iter()
        .find(|t| module.get_string(t.name) == Some("Bucket"))
        .expect("Bucket descriptor")
        .id;
    let combine = module
        .functions
        .iter()
        .find(|f| {
            f.source_signature
                .as_ref()
                .is_some_and(|s| s.name.name == "combine")
        })
        .expect("combine method");
    assert_eq!(
        combine.parent_type,
        Some(bucket_id),
        "reference-receiver impl `for &Bucket<T>` must resolve parent_type to Bucket"
    );
    publish(&module).unwrap_or_else(|e| panic!("reference-receiver impl should publish: {e}"));
}

#[test]
fn non_unconstrained_blanket_templates_do_not_emit_orphan_method_bodies() {
    let source = r#"
        module core.impl_telescope;
        public type FromProto<T> is protocol { fn from_val(v: T) -> Self; };
        public type IntoProto<U> is protocol { fn into_val(self) -> U; };
        public type ShowProto is protocol { fn show(&self) -> Int; };
        implement<T> FromProto<T> for T {
            fn from_val(v: T) -> T { v }
        }
        implement<T, U: FromProto<T>> IntoProto<U> for T {
            fn into_val(self) -> U { U.from_val(self) }
        }
        implement<T: ShowProto> ShowProto for &T {
            fn show(&self) -> Int { (*self).show() }
        }
        implement<T: ShowProto> ShowProto for &mut T {
            fn show(&self) -> Int { (*self).show() }
        }
    "#;
    let module = source_module(source);
    for orphan in ["into_val", "show"] {
        assert!(
            !module.functions.iter().any(|f| {
                f.source_signature
                    .as_ref()
                    .is_some_and(|s| s.name.name == orphan)
            }),
            "constrained blanket template must not emit orphan `{orphan}` body"
        );
    }
    let from_proto = module
        .types
        .iter()
        .find(|t| module.get_string(t.name) == Some("FromProto"))
        .expect("FromProto descriptor");
    assert!(
        !from_proto.blanket_implementations.is_empty(),
        "unconstrained open blanket `implement<T> FromProto<T> for T` must still publish on FromProto"
    );
    publish(&module).unwrap_or_else(|e| panic!("blanket module should publish cleanly: {e}"));
}

#[test]
fn imported_type_protocol_slots_rehome_into_xmod_band_without_local_collision() {
    use verum_compiler::{CompilationPipeline, CompilerOptions, CoreConfig, Session};
    use verum_vbc::module::XMOD_CALL_ID_BAND_BASE;
    use verum_vbc::stub_ranges::{STAGE1_BASE, STUB_RANGE_WIDTH, in_stage1, in_xmod_call_band};

    const FRAME_METHOD: &str = "core.mod_a.FrameA.fmt_a";
    // Forward methods retain their named stage-1 ID in an archive member.
    // The linker relocates them into the same XMOD band as ordinary imports.
    let symbolic_method = |id| in_stage1(id) || in_xmod_call_band(id);
    for (first, last) in [
        (STAGE1_BASE - STUB_RANGE_WIDTH, STAGE1_BASE),
        (XMOD_CALL_ID_BAND_BASE, XMOD_CALL_ID_BAND_BASE + 0x07ff_ffff),
    ] {
        assert!(symbolic_method(first) && symbolic_method(last));
        assert!(!symbolic_method(first - 1) && !symbolic_method(last + 1));
    }

    let root = tempfile::tempdir().unwrap();
    let core_dir = root.path().join("core");
    std::fs::create_dir_all(core_dir.join("mod_a")).unwrap();
    std::fs::create_dir_all(core_dir.join("mod_b")).unwrap();
    std::fs::write(
        core_dir.join("mod.vr"),
        "module core; public module mod_a; public module mod_b;",
    )
    .unwrap();
    std::fs::write(
        core_dir.join("mod_a/mod.vr"),
        r#"
        module core.mod_a;
        public type DebugA is protocol { fn fmt_a(&self) -> Int; };
        public type FrameA is { code: Int };
        implement DebugA for FrameA { fn fmt_a(&self) -> Int { self.code } }
        "#,
    )
    .unwrap();
    std::fs::write(
        core_dir.join("mod_b/mod.vr"),
        r#"
        module core.mod_b;
        mount core.mod_a.{DebugA, FrameA};
        public type TaskB is { id: Int };
        implement DebugA for TaskB { fn fmt_a(&self) -> Int { self.id } }
        public fn helper0() -> Int { 0 }
        public fn helper1() -> Int { 1 }
        public fn helper2() -> Int { 2 }
        public fn touch(frame: FrameA, task: TaskB) -> Int { frame.fmt_a() + task.fmt_a() }
        "#,
    )
    .unwrap();
    let output = root.path().join("xmod_slots.vbca");
    let mut session = Session::new(CompilerOptions {
        input: core_dir.join("mod.vr"),
        ..Default::default()
    });
    let result = CompilationPipeline::new_core(
        &mut session,
        CoreConfig::new(&core_dir).with_output(&output),
    )
    .compile_core()
    .expect("compile two-module core archive");
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    let archive = verum_vbc::archive::read_archive_from_file(&output).unwrap();
    let mut imported = false;
    for entry in &archive.index {
        let m = archive.load_module(&entry.name).unwrap();
        if let Some(frame) = m
            .types
            .iter()
            .find(|t| m.get_string(t.name) == Some("FrameA") && m.name != "core.mod_a")
        {
            for row in &frame.protocols {
                for &slot in &row.methods {
                    if slot == u32::MAX {
                        continue;
                    }
                    assert!(
                        symbolic_method(slot) && !m.functions.iter().any(|f| f.id.0 == slot),
                        "imported FrameA slot {slot} in {} must be symbolic and disjoint from local IDs",
                        m.name
                    );
                    let mut names = m
                        .external_function_names
                        .iter()
                        .filter(|(id, _)| id.0 == slot);
                    assert_eq!(
                        names.next().and_then(|(_, name)| m.get_string(*name)),
                        Some(FRAME_METHOD),
                        "wrong or missing linkage for slot {slot} in {}",
                        m.name
                    );
                    assert!(names.next().is_none(), "duplicate linkage for slot {slot}");
                    imported |= m.name == "core.mod_b";
                }
            }
        }
    }
    assert!(imported, "core.mod_b must retain FrameA.fmt_a");
    archive_to_core_metadata(&archive).unwrap_or_else(|e| {
        panic!("two-module imported protocol slots should publish cleanly: {e}")
    });

    let mut linker = verum_vbc::linker::VbcLinker::new("aarch64-apple-darwin");
    linker
        .add_archive(&archive)
        .expect("linked archive must resolve xmod protocol slots");
    let linked = linker.finalize();
    let (band, _) = linked
        .external_function_names
        .iter()
        .find(|(_, name)| linked.get_string(*name) == Some(FRAME_METHOD))
        .expect("linked FrameA.fmt_a name");
    assert!(in_xmod_call_band(band.0));
    let target = linked.resolve_band_id(band.0).expect("FrameA.fmt_a body");
    assert!(linked.get_function(target).unwrap().has_definition());
    let frame = linked
        .types
        .iter()
        .find(|ty| linked.get_string(ty.name) == Some("FrameA"))
        .expect("linked FrameA");
    assert!(frame.protocols.iter().any(|row| row.methods == [target.0]));
}

#[test]
fn homonym_nominal_types_keep_distinct_protocol_implementation_owners() {
    use verum_compiler::{CompilationPipeline, CompilerOptions, CoreConfig, Session};
    // Module `aaa` declares a `Database` protocol (sorts first and claims the
    // bare `Database` slot in `meta.types`), while `zzz` declares a record
    // homonym `Database` implementing `Render` — AND a second colliding
    // protocol `Render` in `zzz` vs `aaa`. Both target and protocol homonyms
    // must keep their exact declaration owners through publication, validation,
    // and lazy/eager consumption.
    let root = tempfile::tempdir().unwrap();
    let core_dir = root.path().join("core");
    std::fs::create_dir_all(core_dir.join("aaa")).unwrap();
    std::fs::create_dir_all(core_dir.join("zzz")).unwrap();
    std::fs::write(
        core_dir.join("mod.vr"),
        "module core; public module aaa; public module zzz;",
    )
    .unwrap();
    std::fs::write(
        core_dir.join("aaa/mod.vr"),
        r#"
        module core.aaa;
        public type Render is protocol { fn render(&self) -> Int; };
        public type Database is protocol { fn ping(&self) -> Int; };
        "#,
    )
    .unwrap();
    std::fs::write(
        core_dir.join("zzz/mod.vr"),
        r#"
        module core.zzz;
        mount core.aaa.Render as BaseRender;
        public type Render is protocol { fn alt_render(&self) -> Int; };
        public type Database is { handle: Int };
        implement BaseRender for Database {
            fn render(&self) -> Int { self.handle }
        }
        implement Render for Database {
            fn alt_render(&self) -> Int { self.handle + 1 }
        }
        "#,
    )
    .unwrap();
    let output = root.path().join("homonyms.vbca");
    let mut session = Session::new(CompilerOptions {
        input: core_dir.join("mod.vr"),
        ..Default::default()
    });
    let result = CompilationPipeline::new_core(
        &mut session,
        CoreConfig::new(&core_dir).with_output(&output),
    )
    .compile_core()
    .expect("compile homonym two-module core archive");
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    let archive = verum_vbc::archive::read_archive_from_file(&output).unwrap();
    let metadata = std::sync::Arc::new(
        archive_to_core_metadata(&archive)
            .unwrap_or_else(|e| panic!("homonym nominal impls must publish cleanly: {e}")),
    );
    assert!(
        metadata
            .implementations
            .iter()
            .any(|imp| imp.target_type == "core.zzz.Database" && imp.protocol == "core.aaa.Render"),
        "expected core.zzz.Database impl of core.aaa.Render, got {:?}",
        metadata
            .implementations
            .iter()
            .map(|imp| (imp.target_type.as_str(), imp.protocol.as_str()))
            .collect::<Vec<_>>()
    );
    assert!(
        metadata
            .implementations
            .iter()
            .any(|imp| imp.target_type == "core.zzz.Database" && imp.protocol == "core.zzz.Render"),
        "expected core.zzz.Database impl of colliding core.zzz.Render, got {:?}",
        metadata
            .implementations
            .iter()
            .map(|imp| (imp.target_type.as_str(), imp.protocol.as_str()))
            .collect::<Vec<_>>()
    );
    let encoded = verum_types::core_metadata::encode_metadata(&metadata)
        .expect("encode homonym metadata");
    let decoded = std::sync::Arc::new(
        verum_types::core_metadata::decode_metadata(&encoded)
            .expect("decode homonym metadata"),
    );
    for eager in [false, true] {
        let mut registry = verum_modules::ModuleRegistry::new();
        for (id, path) in [(0, "core.aaa"), (1, "core.zzz")] {
            registry.register(verum_modules::ModuleInfo::new(
                verum_modules::ModuleId::new(id),
                verum_modules::ModulePath::from_str(path),
                Parser::new("").parse_module().unwrap(),
                verum_ast::FileId::new(id),
                Text::new(),
            ));
        }
        let mut checker = if eager {
            TypeChecker::with_minimal_context()
        } else {
            TypeChecker::new_with_core(decoded.clone())
        };
        checker.register_primitives();
        checker.set_current_module_path("consumer");
        checker.set_module_registry_direct(registry);
        if eager {
            checker.load_core_eager(decoded.clone());
        }
        let errors = diagnostics(
            &mut checker,
            r#"
            mount core.aaa.Render as BaseRender;
            mount core.zzz.{Database, Render};
            fn use_homonym(db: Database) -> Int {
                db.render() + db.alt_render()
            }
            "#,
        );
        assert!(errors.is_empty(), "eager={eager}: homonym consumer failed: {errors:?}");
    }
}

#[test]
fn dependent_record_symbolic_array_field_publishes_erased_abi_and_keeps_source_extent() {
    let source = r#"
    module core.impl_telescope;
    public type VecLike<T, N: meta Int> is {
        public lanes: [T; N],
        public fixed: [Byte; 2 + 2],
        public nested: [[T; N]; 4],
    };
    "#;
    let module = source_module(source);
    let metadata = publish(&module)
        .unwrap_or_else(|e| panic!("symbolic array field in dependent record must publish cleanly: {e}"));
    let key = Text::from("core.impl_telescope.VecLike");
    let desc = metadata
        .types
        .get(&key)
        .expect("VecLike descriptor");
    assert!(desc.source_declaration.is_some());
    let verum_types::core_metadata::TypeDescriptorKind::Record { fields } = &desc.kind else {
        panic!("expected Record kind");
    };
    let field_ty = |name: &str| {
        fields
            .iter()
            .find(|f| f.name == name)
            .map(|f| f.ty.as_str())
            .unwrap()
    };
    assert_eq!(field_ty("lanes"), "[T]");
    assert_eq!(field_ty("fixed"), "[Byte; 4]");
    assert_eq!(field_ty("nested"), "[[T]; 4]");
    // Negative controls: raw symbolic extent or disagreeing concrete extent on ABI channel must be rejected.
    let mut bad_symbolic = metadata.clone();
    if let verum_types::core_metadata::TypeDescriptorKind::Record { fields } =
        &mut bad_symbolic.types.get_mut(&key).unwrap().kind
    {
        fields[0].ty = Text::from("[T; N]");
    }
    assert!(
        verum_types::core_metadata::encode_metadata(&bad_symbolic).is_err(),
        "forged symbolic array extent on ABI field must be rejected"
    );
    let mut bad_mismatch = metadata.clone();
    if let verum_types::core_metadata::TypeDescriptorKind::Record { fields } =
        &mut bad_mismatch.types.get_mut(&key).unwrap().kind
    {
        fields[1].ty = Text::from("[Byte; 5]");
    }
    assert!(
        verum_types::core_metadata::encode_metadata(&bad_mismatch).is_err(),
        "disagreeing concrete array extent on ABI field must be rejected"
    );
}

#[test]
fn pure_variant_inherent_and_borrowed_protocol_impls_retain_declared_identity() {
    let source = r#"
    module core.impl_telescope;
    public type Status is Idle | Failed(Int);
    public type Describe is protocol { fn code(self) -> Int; };
    implement Status {
        public fn is_idle(&self) -> Bool {
            match self {
                Idle => true,
                Failed(_) => false,
            }
        }
    }
    implement Describe for &Status {
        fn code(self) -> Int {
            match *self {
                Idle => 0,
                Failed(n) => n,
            }
        }
    }
    "#;
    let module = source_module(source);
    let metadata = publish(&module).unwrap_or_else(|e| {
        panic!("pure Variant inherent and borrowed protocol impls must publish cleanly: {e}")
    });
    for eager in [false, true] {
        let good = consumer_errors(
            &metadata,
            r#"
            mount core.impl_telescope.{Describe, Status};
            fn require_describe<T: Describe>(x: T) -> Int { x.code() }
            fn probe(s: &Status) -> Int {
                if s.is_idle() { 0 } else { require_describe(s) }
            }
            "#,
            eager,
        );
        assert!(good.is_empty(), "eager={eager}: {good:?}");
        let bad = consumer_errors(
            &metadata,
            r#"
            mount core.impl_telescope.{Describe, Status};
            fn require_describe<T: Describe>(x: T) -> Int { x.code() }
            fn probe(s: Status) -> Int { require_describe(s) }
            "#,
            eager,
        );
        assert!(
            !bad.is_empty(),
            "owned Status must not satisfy borrowed-only `implement Describe for &Status`, eager={eager}"
        );
    }
}

#[test]
fn mutually_recursive_protocols_defer_blanket_impl_until_declaration_commits() {
    let source = r#"
    module core.impl_telescope;
    public type StreamLike is protocol {
        type Item;
        fn flatten<U>(self) -> U
            where Self.Item: IntoStreamLike<IntoStream = U>;
    };
    public type IntoStreamLike is protocol {
        type Item;
        type IntoStream: StreamLike<Item = Self.Item>;
        fn into_stream(self) -> Self.IntoStream;
    };
    implement<I: StreamLike> IntoStreamLike for I {
        type Item = I.Item;
        type IntoStream = I;
        fn into_stream(self) -> I { self }
    }
    public type Counter is { n: Int };
    implement StreamLike for Counter {
        type Item = Int;
        fn flatten<U>(self) -> U
            where Self.Item: IntoStreamLike<IntoStream = U>
        {
            unreachable()
        }
    }
    "#;
    let module = source_module(source);
    let metadata = publish(&module).unwrap_or_else(|e| {
        panic!("mutually recursive protocols with blanket impl must publish cleanly: {e}")
    });
    for eager in [false, true] {
        let good = consumer_errors(
            &metadata,
            r#"
            mount core.impl_telescope.{Counter, IntoStreamLike};
            fn require_into<T: IntoStreamLike>(x: T) -> T { x }
            fn probe(c: Counter) -> Counter { require_into(c) }
            "#,
            eager,
        );
        assert!(good.is_empty(), "eager={eager}: {good:?}");
        let bad = consumer_errors(
            &metadata,
            r#"
            mount core.impl_telescope.IntoStreamLike;
            fn require_into<T: IntoStreamLike>(x: T) -> T { x }
            fn probe(x: Int) -> Int { require_into(x) }
            "#,
            eager,
        );
        assert!(
            !bad.is_empty(),
            "Int does not implement StreamLike so blanket IntoStreamLike must reject it, eager={eager}"
        );
    }
}

#[test]
fn pure_variant_constructor_in_protocol_argument_retains_ordinary_type_arity() {
    let source = r#"
    module core.impl_telescope;
    public type Opt<T> is Empty | Full(T);
    public type Boxed<T> is { value: T };
    public type Residual<R> is protocol {
        fn recover(r: R) -> Self;
    };
    implement<T> Residual<Opt<Never>> for Opt<T> {
        fn recover(_r: Opt<Never>) -> Opt<T> { Empty }
    }
    implement<T> Residual<Boxed<T>> for Boxed<T> {
        fn recover(r: Boxed<T>) -> Boxed<T> { r }
    }
    "#;
    let module = source_module(source);
    let metadata = publish(&module).unwrap_or_else(|e| {
        panic!("pure Variant and Record protocol application arguments must publish cleanly: {e}")
    });
    let opt_key = Text::from("core.impl_telescope.Opt");
    assert!(
        metadata.types.get(&opt_key).unwrap().source_declaration.is_none(),
        "pure Variant Opt<T> should omit source_declaration"
    );
    // Negative control 1: stripping source_declaration from Record `Boxed<T>` must still be rejected.
    let mut forged = metadata.clone();
    let boxed_key = Text::from("core.impl_telescope.Boxed");
    for key in [Text::from("Boxed"), boxed_key] {
        if let Some(desc) = forged.types.get_mut(&key) {
            desc.source_declaration = None;
        }
    }
    let forged_err = verum_types::TypeChecker::validate_source_implementation_metadata(
        std::sync::Arc::new(forged),
    )
    .expect_err("Record constructor without source_declaration must be rejected");
    assert!(
        format!("{forged_err:?}").contains("lacks its declaration-owned parameter header"),
        "expected missing parameter header rejection, got: {forged_err:?}"
    );
    // Negative control 2: wrong argument kind or arity on pure Variant Opt must still be rejected.
    for eager in [false, true] {
        let good = consumer_errors(
            &metadata,
            r#"
            mount core.impl_telescope.{Opt, Residual};
            fn need<R, T: Residual<R>>(x: T) -> T { x }
            fn probe(x: Opt<Int>) -> Opt<Int> { need<Opt<Never>, Opt<Int>>(x) }
            "#,
            eager,
        );
        assert!(good.is_empty(), "eager={eager}: {good:?}");
        let bad_value = consumer_errors(
            &metadata,
            r#"
            mount core.impl_telescope.{Opt, Residual};
            type Dummy is {};
            implement Residual<Opt<7>> for Dummy {
                fn recover(_r: Opt<7>) -> Dummy { Dummy {} }
            }
            "#,
            eager,
        );
        assert!(
            !bad_value.is_empty(),
            "value argument 7 for ordinary type param of Opt must be rejected, eager={eager}"
        );
    }
}

#[test]
fn generic_protocol_method_borrowed_param_uses_scheme_premises_with_competing_impls() {
    use verum_compiler::{CompilationPipeline, CompilerOptions, CoreConfig, Session};
    let root = tempfile::tempdir().unwrap();
    let core_dir = root.path().join("core");
    std::fs::create_dir_all(core_dir.join("impl_telescope")).unwrap();
    std::fs::write(
        core_dir.join("mod.vr"),
        "module core; public module impl_telescope;",
    )
    .unwrap();
    std::fs::write(
        core_dir.join("impl_telescope/mod.vr"),
        r#"
        module core.impl_telescope;
        public type Opt<T> is Empty | Full(T);
        public type IterLike is protocol {
            type Item;
            fn next(&mut self) -> Opt<Self.Item>;
        };
        public type SingleIter<T> is { item: Opt<T> };
        implement<T> IterLike for SingleIter<T> {
            type Item = T;
            fn next(&mut self) -> Opt<T> { Empty }
        }
        public type CollectLike<T> is protocol {
            fn collect_from<I: IterLike<Item = T>>(iter: I) -> Self;
        };
        public type PairBag<K, V> is { dummy: Int };
        implement<K, V> CollectLike<(K, V)> for PairBag<K, V> {
            fn collect_from<I: IterLike<Item = (K, V)>>(mut iter: I) -> PairBag<K, V> {
                let _ = iter.next();
                PairBag { dummy: 0 }
            }
        }
        "#,
    )
    .unwrap();
    let output = root.path().join("scheme_premises.vbca");
    let mut session = Session::new(CompilerOptions {
        input: core_dir.join("mod.vr"),
        ..Default::default()
    });
    let result = CompilationPipeline::new_core(
        &mut session,
        CoreConfig::new(&core_dir).with_output(&output),
    )
    .compile_core()
    .expect("compile scheme_premises archive");
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    let archive = verum_vbc::archive::read_archive_from_file(&output).unwrap();
    let metadata = archive_to_core_metadata(&archive).unwrap_or_else(|e| {
        panic!(
            "static generic protocol method with associated-type bound must resolve under scheme premises even when concrete impls exist: {e}"
        )
    });
    let decoded = verum_types::core_metadata::decode_metadata(
        &verum_types::core_metadata::encode_metadata(&metadata).expect("encode"),
    )
    .expect("decode");
    for eager in [false, true] {
        let good = consumer_errors(
            &decoded,
            r#"
            mount core.impl_telescope.{CollectLike, Opt, PairBag, SingleIter};
            fn probe(it: SingleIter<(Int, Bool)>) -> PairBag<Int, Bool> {
                PairBag.collect_from(it)
            }
            "#,
            eager,
        );
        assert!(good.is_empty(), "eager={eager}: {good:?}");
        let bad = consumer_errors(
            &decoded,
            r#"
            mount core.impl_telescope.{CollectLike, PairBag, SingleIter};
            fn probe(it: SingleIter<Int>) -> PairBag<Int, Bool> {
                PairBag.collect_from(it)
            }
            "#,
            eager,
        );
        assert!(
            !bad.is_empty(),
            "mismatched Item type must still be rejected by CollectLike.collect_from, eager={eager}"
        );
    }
}

#[test]
fn pure_method_may_implement_unrestricted_protocol_method_but_not_vice_versa() {
    use verum_compiler::{CompilationPipeline, CompilerOptions, CoreConfig, Session};
    // Positive control: `pure fn dup` implementing unrestricted `fn dup` via full pipeline
    // (so `CheckedPureWrites` is stamped on the pure method).
    let root = tempfile::tempdir().unwrap();
    let core_dir = root.path().join("core");
    std::fs::create_dir_all(core_dir.join("impl_telescope")).unwrap();
    std::fs::write(
        core_dir.join("mod.vr"),
        "module core; public module impl_telescope;",
    )
    .unwrap();
    std::fs::write(
        core_dir.join("impl_telescope/mod.vr"),
        r#"
        module core.impl_telescope;
        public type CopyLike is protocol {
            fn dup(&self) -> Self;
        };
        public type Label is { id: Int };
        implement CopyLike for Label {
            pure fn dup(&self) -> Label { Label { id: self.id } }
        }
        "#,
    )
    .unwrap();
    let output = root.path().join("pure_impl.vbca");
    let mut session = Session::new(CompilerOptions {
        input: core_dir.join("mod.vr"),
        ..Default::default()
    });
    let result = CompilationPipeline::new_core(
        &mut session,
        CoreConfig::new(&core_dir).with_output(&output),
    )
    .compile_core()
    .expect("compile pure_impl archive");
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    let archive = verum_vbc::archive::read_archive_from_file(&output).unwrap();
    archive_to_core_metadata(&archive).unwrap_or_else(|e| {
        panic!("pure method implementing unrestricted protocol method must pass: {e}")
    });

    // Negative control 1: non-pure impl method must NOT satisfy a `pure fn` protocol requirement.
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path("core.impl_telescope");
    let weaker_errors = diagnostics(
        &mut checker,
        r#"
        public type PureProto is protocol {
            pure fn read(&self) -> Int;
        };
        public type Label is { id: Int };
        implement PureProto for Label {
            fn read(&self) -> Int { self.id }
        }
        "#,
    );
    assert!(
        weaker_errors.iter().any(|e| e.contains("method `read` has carrier")),
        "non-pure implementation must not satisfy pure protocol method, got: {weaker_errors:?}"
    );

    // Negative control 2: nested callable parameter stays invariant (cannot strengthen callback to `pure fn`).
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path("core.impl_telescope");
    let contra_errors = diagnostics(
        &mut checker,
        r#"
        public type Mapper is protocol {
            fn apply(&self, f: fn(Int) -> Int) -> Int;
        };
        public type Label is { id: Int };
        implement Mapper for Label {
            fn apply(&self, f: pure fn(Int) -> Int) -> Int { f(self.id) }
        }
        "#,
    );
    assert!(
        contra_errors.iter().any(|e| e.contains("method `apply` has carrier")),
        "strengthening nested callback parameter to pure fn must be rejected, got: {contra_errors:?}"
    );
}

#[test]
fn pure_variant_copy_impl_is_disjoint_from_builtin_drop_impl() {
    let source = r#"
    module core.base.protocols;
    public type Clone is protocol { fn clone(&self) -> Self; };
    public type Copy is protocol extends Clone {};
    public type Drop is protocol { fn drop(&mut self); };
    public type Order is Less | Equal | Greater;
    implement Clone for Order {
        fn clone(&self) -> Order {
            match *self {
                Less => Less,
                Equal => Equal,
                Greater => Greater,
            }
        }
    }
    implement Copy for Order {}
    implement Drop for Text {
        fn drop(&mut self) {}
    }
    "#;
    let module = source_module(source);
    let metadata = publish(&module).unwrap_or_else(|e| {
        panic!("Copy on pure Variant Order must be disjoint from Drop on Text: {e}")
    });
    assert!(
        metadata
            .types
            .get(&Text::from("core.base.protocols.Order"))
            .unwrap()
            .source_declaration
            .is_none(),
        "Order must remain a pure Variant without source_declaration"
    );

    // Negative control: implementing Drop on the SAME pure Variant Order that implements Copy must still fail!
    let conflicting = source_module(
        r#"
        module core.base.protocols;
        public type Clone is protocol { fn clone(&self) -> Self; };
        public type Copy is protocol extends Clone {};
        public type Drop is protocol { fn drop(&mut self); };
        public type Order is Less | Equal | Greater;
        implement Clone for Order {
            fn clone(&self) -> Order {
                match *self {
                    Less => Less,
                    Equal => Equal,
                    Greater => Greater,
                }
            }
        }
        implement Copy for Order {}
        implement Drop for Order {
            fn drop(&mut self) {}
        }
        "#,
    );
    let err = publish(&conflicting)
        .expect_err("Drop on the same Copy pure Variant must still be rejected");
    assert!(
        err.contains("the same storage implements Copy"),
        "expected Copy/Drop conflict on Order, got: {err}"
    );
}

#[test]
fn associated_type_obligation_loads_target_impls_from_metadata_regardless_of_order() {
    use verum_compiler::{CompilationPipeline, CompilerOptions, CoreConfig, Session};
    let root = tempfile::tempdir().unwrap();
    let core_dir = root.path().join("core");
    std::fs::create_dir_all(core_dir.join("impl_telescope")).unwrap();
    std::fs::write(
        core_dir.join("mod.vr"),
        "module core; public module impl_telescope;",
    )
    .unwrap();
    std::fs::write(
        core_dir.join("impl_telescope/mod.vr"),
        r#"
        module core.impl_telescope;
        public type StepIter is protocol {
            type Item;
            fn step(&mut self) -> Self.Item;
        };
        public type IntoStep is protocol {
            type Item;
            type IntoIter: StepIter<Item = Self.Item>;
            fn into_step(self) -> Self.IntoIter;
        };
        public type Bag<T> is { value: T };
        public type BagIter<T> is { value: T };
        implement<T> IntoStep for Bag<T> {
            type Item = T;
            type IntoIter = BagIter<T>;
            fn into_step(self) -> BagIter<T> { BagIter { value: self.value } }
        }
        implement<T> StepIter for BagIter<T> {
            type Item = T;
            fn step(&mut self) -> T { self.value }
        }
        "#,
    )
    .unwrap();
    let output = root.path().join("assoc_order.vbca");
    let mut session = Session::new(CompilerOptions {
        input: core_dir.join("mod.vr"),
        ..Default::default()
    });
    let result = CompilationPipeline::new_core(
        &mut session,
        CoreConfig::new(&core_dir).with_output(&output),
    )
    .compile_core()
    .expect("compile assoc_order archive");
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    let archive = verum_vbc::archive::read_archive_from_file(&output).unwrap();
    let metadata = archive_to_core_metadata(&archive).unwrap_or_else(|e| {
        panic!("associated type obligation must lazily load BagIter's metadata impls: {e}")
    });
    // Negative control: removing BagIter's StepIter impl must fail validation.
    let mut missing = metadata.clone();
    missing
        .implementations
        .retain(|imp| !imp.target_type.as_str().contains("BagIter"));
    let err = verum_types::TypeChecker::validate_source_implementation_metadata(
        std::sync::Arc::new(missing),
    )
    .expect_err("missing StepIter impl for BagIter must fail associated type obligation");
    assert!(
        format!("{err:?}").contains("BagIter"),
        "expected BagIter obligation failure, got: {err:?}"
    );
}

#[test]
fn recursive_variant_through_metadata_indirect_container_avoids_false_type_cycle() {
    let source = r#"
    module core.impl_telescope;
    public type PtrBox<T> is { ptr: &unsafe mut T };
    public type Tree is Leaf(Int) | Branch(PtrBox<Tree>);
    implement Tree {
        public fn tag(&self) -> Int { 1 }
    }
    "#;
    let module = source_module(source);
    let mut metadata = publish(&module).unwrap_or_else(|e| {
        panic!("recursive Variant through metadata indirect container must not false-cycle: {e}")
    });
    // Force Tree to carry a source_declaration (just like restricted-visibility or
    // dependent recursive Variants such as SQLite's PlanNode) and validate under
    // metadata-only replay (empty module_registry).
    let parsed = Parser::new(source).parse_module().unwrap();
    let tree_decl = parsed
        .items
        .iter()
        .find_map(|item| match &item.kind {
            verum_ast::ItemKind::Type(td) if td.name.name == "Tree" => Some(td.clone()),
            _ => None,
        })
        .expect("Tree AST");
    for key in [Text::from("Tree"), Text::from("core.impl_telescope.Tree")] {
        if let Some(desc) = metadata.types.get_mut(&key) {
            desc.source_declaration = Some(tree_decl.clone());
        }
    }
    verum_types::TypeChecker::validate_source_implementation_metadata(std::sync::Arc::new(
        metadata.clone(),
    ))
    .unwrap_or_else(|e| {
        panic!("metadata-only replay of recursive Tree via PtrBox must prove indirection: {e:?}")
    });

    // Negative control: replacing PtrBox with an inline wrapper must still fail with TypeCycle
    // under the exact same metadata-only replay path!
    let inline_decl = Parser::new("public type PtrBox<T> is { value: T };")
        .parse_module()
        .unwrap()
        .items
        .into_iter()
        .find_map(|item| match item.kind {
            verum_ast::ItemKind::Type(td) => Some(td),
            _ => None,
        })
        .expect("inline PtrBox AST");
    let mut inline_meta = metadata;
    for key in [Text::from("PtrBox"), Text::from("core.impl_telescope.PtrBox")] {
        if let Some(desc) = inline_meta.types.get_mut(&key) {
            desc.source_declaration = Some(inline_decl.clone());
        }
    }
    let cycle_err = verum_types::TypeChecker::validate_source_implementation_metadata(
        std::sync::Arc::new(inline_meta),
    )
    .expect_err("inline recursive wrapper must still be rejected as a TypeCycle");
    assert!(
        format!("{cycle_err:?}").contains("TypeCycle"),
        "expected TypeCycle for inline recursive wrapper, got: {cycle_err:?}"
    );
}

#[test]
fn mutually_recursive_protocol_and_bounded_record_resolve_through_metadata() {
    let source = r#"
    module core.impl_telescope;
    public type Enc is protocol {
        type Err;
        fn begin_list(&mut self) -> ListEnc<Self>;
    };
    public type ListEnc<S: Enc> is {
        enc: &mut S,
    };
    implement<S: Enc> ListEnc<S> {
        public fn done(&mut self) -> Int { 0 }
    }
    "#;
    let module = source_module(source);
    let metadata = publish(&module).unwrap_or_else(|e| {
        panic!(
            "bounded record `ListEnc<S: Enc>` mutually recursive with protocol `Enc` must publish cleanly: {e}"
        )
    });
    for eager in [false, true] {
        let good = consumer_errors(
            &metadata,
            r#"
            mount core.impl_telescope.{Enc, ListEnc};
            fn finish<S: Enc>(e: &mut ListEnc<S>) -> Int { e.done() }
            "#,
            eager,
        );
        assert!(good.is_empty(), "eager={eager}: {good:?}");
    }
    // Negative controls:
    // 1. A bounded consumer passing a non-Enc type to ListEnc<Int> must still be rejected.
    for eager in [false, true] {
        let bad = consumer_errors(
            &metadata,
            r#"
            mount core.impl_telescope.ListEnc;
            fn bad(e: &mut ListEnc<Int>) -> Int { e.done() }
            "#,
            eager,
        );
        assert!(
            !bad.is_empty(),
            "ListEnc<Int> must still reject Int not implementing Enc, eager={eager}"
        );
    }
    // 2. A cyclic transparent alias must still be rejected (never given a forward nominal head).
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path("core.impl_telescope");
    let alias_errors = diagnostics(
        &mut checker,
        "public type LoopA<T> is LoopB<T>; public type LoopB<T> is LoopA<T>;",
    );
    assert!(
        !alias_errors.is_empty(),
        "cyclic transparent alias must still be rejected"
    );
}

#[test]
fn refined_alias_protocol_impl_matches_its_declared_alias_owner() {
    let source = r#"
    module core.impl_telescope;
    public type TagId is Int where |n| n > 0;
    public type OtherTag is Int where |n| n < 0;
    public type Marker is protocol {};
    public type Dup is protocol {
        fn dup(&self) -> Self;
    };
    implement Marker for TagId {}
    implement Dup for TagId {
        fn dup(&self) -> TagId { *self }
    }
    "#;
    let module = source_module(source);
    let metadata = publish(&module).unwrap_or_else(|e| {
        panic!("refined alias protocol impl must publish cleanly under its declared alias owner: {e}")
    });
    // Negative control 1: forging target_type to a refined alias with a different predicate must fail.
    let mut wrong_pred = metadata.clone();
    for imp in &mut wrong_pred.implementations {
        if imp.target_type.as_str().contains("TagId") {
            imp.target_type = Text::from("core.impl_telescope.OtherTag");
        }
    }
    assert!(
        verum_types::TypeChecker::validate_source_implementation_metadata(std::sync::Arc::new(
            wrong_pred
        ))
        .is_err(),
        "refined alias with different predicate must be rejected as mismatched target"
    );
    // Negative control 2: forging target_type to unrefined base `Int` must fail.
    let mut unrefined = metadata;
    for imp in &mut unrefined.implementations {
        if imp.target_type.as_str().contains("TagId") {
            imp.target_type = Text::from("Int");
        }
    }
    assert!(
        verum_types::TypeChecker::validate_source_implementation_metadata(std::sync::Arc::new(
            unrefined
        ))
        .is_err(),
        "unrefined base type must not match a refined alias implementation"
    );
}

#[test]
fn record_field_bounded_container_loads_private_key_impls_during_type_registration() {
    let source = r#"
    module core.impl_telescope;
    public type KeyHash is protocol {
        fn hash_code(&self) -> Int;
    };
    public type Table<K: KeyHash, V> is {
        key_ptr: &unsafe mut K,
        val_ptr: &unsafe mut V,
    };
    type PrivateKey is { id: Int };
    implement KeyHash for PrivateKey {
        fn hash_code(&self) -> Int { self.id }
    }
    public type Cache is {
        entries: Table<PrivateKey, Int>,
    };
    implement Cache {
        public fn count(&self) -> Int { 0 }
    }
    "#;
    let module = source_module(source);
    let metadata = publish(&module).unwrap_or_else(|e| {
        panic!("record field Table<PrivateKey, Int> must load PrivateKey's KeyHash impl during Cache registration: {e}")
    });
    // Negative control: removing PrivateKey's KeyHash impl must fail validation.
    let mut missing = metadata;
    missing
        .implementations
        .retain(|imp| !imp.target_type.as_str().contains("PrivateKey"));
    let err = verum_types::TypeChecker::validate_source_implementation_metadata(
        std::sync::Arc::new(missing),
    )
    .expect_err("missing KeyHash impl for PrivateKey must fail Table<PrivateKey, Int> bound check");
    assert!(
        format!("{err:?}").contains("PrivateKey"),
        "expected PrivateKey bound failure, got: {err:?}"
    );
}

#[test]
fn builtin_carrier_spelling_matches_canonical_stdlib_declaring_owner_but_not_homonym() {
    use verum_compiler::{CompilationPipeline, CompilerOptions, CoreConfig, Session};
    let root = tempfile::tempdir().unwrap();
    let core_dir = root.path().join("core");
    std::fs::create_dir_all(core_dir.join("base")).unwrap();
    std::fs::create_dir_all(core_dir.join("io")).unwrap();
    std::fs::create_dir_all(core_dir.join("other")).unwrap();
    std::fs::write(
        core_dir.join("mod.vr"),
        "module core; public module base; public module io; public module other;",
    )
    .unwrap();
    std::fs::write(
        core_dir.join("base/mod.vr"),
        "module core.base; public module result;",
    )
    .unwrap();
    std::fs::write(
        core_dir.join("base/result.vr"),
        "module core.base.result; public type Result<T, E> is Ok(T) | Err(E);",
    )
    .unwrap();
    std::fs::write(
        core_dir.join("other/mod.vr"),
        "module core.other; public type Result<T, E> is Good(T) | Bad(E);",
    )
    .unwrap();
    std::fs::write(
        core_dir.join("io/mod.vr"),
        r#"
        module core.io;
        mount core.base.result.{Result, Ok, Err};
        public type StreamError is { code: Int };
        public type IoResult<T> is Result<T, StreamError>;
        public type Read is protocol {
            fn read(&mut self) -> IoResult<Int>;
        };
        public type Pipe is { fd: Int };
        implement Read for Pipe {
            fn read(&mut self) -> core.base.result.Result<Int, StreamError> {
                Ok(self.fd)
            }
        }
        "#,
    )
    .unwrap();
    let output = root.path().join("builtin_owner.vbca");
    let mut session = Session::new(CompilerOptions {
        input: core_dir.join("mod.vr"),
        ..Default::default()
    });
    let result = CompilationPipeline::new_core(
        &mut session,
        CoreConfig::new(&core_dir).with_output(&output),
    )
    .compile_core()
    .expect("compile builtin_owner archive");
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    let archive = verum_vbc::archive::read_archive_from_file(&output).unwrap();
    let metadata = archive_to_core_metadata(&archive).unwrap_or_else(|e| {
        panic!("builtin Result must match canonical core.base.result.Result in protocol impls: {e}")
    });
    // Negative control: a foreign homonym `core.other.Result` must NOT satisfy builtin `Result`.
    let bad = consumer_errors(
        &metadata,
        r#"
        mount core.io.{Read, StreamError};
        type BadPipe is { fd: Int };
        implement Read for BadPipe {
            fn read(&mut self) -> core.other.Result<Int, StreamError> {
                core.other.Result.Good(self.fd)
            }
        }
        "#,
        false,
    );
    assert!(
        bad.iter().any(|e| e.contains("method `read` has carrier")),
        "foreign homonym core.other.Result must not satisfy builtin Result, got: {bad:?}"
    );
}

#[test]
fn pure_variant_path_in_protocol_argument_retains_nominal_sum_identity() {
    let dir = tempfile::tempdir().expect("tempdir");
    let core_dir = dir.path().join("core");
    let output = dir.path().join("variant_proto_arg.vbca");
    std::fs::create_dir_all(core_dir.join("base")).unwrap();
    std::fs::create_dir_all(core_dir.join("cred")).unwrap();
    std::fs::create_dir_all(core_dir.join("tls")).unwrap();
    std::fs::write(
        core_dir.join("mod.vr"),
        "module core;\npublic module base;\npublic module cred;\npublic module tls;\n",
    )
    .unwrap();
    std::fs::write(
        core_dir.join("base/mod.vr"),
        r#"
module core.base;
public type FromLike<T> is protocol {
    fn from_val(value: T) -> Self;
};
"#,
    )
    .unwrap();
    std::fs::write(
        core_dir.join("cred/mod.vr"),
        r#"
module core.cred;
public type CredErr is BadCert(Int) | BadKey(Int);
public type OtherErr is BadCert(Int) | BadKey(Int);
"#,
    )
    .unwrap();
    std::fs::write(
        core_dir.join("tls/mod.vr"),
        r#"
module core.tls;
mount core.base.FromLike;
mount core.cred.CredErr;

public type TlsErr is Handshake(Int) | Credential(CredErr);

implement FromLike<CredErr> for TlsErr {
    fn from_val(err: CredErr) -> TlsErr {
        TlsErr.Credential(err)
    }
}
"#,
    )
    .unwrap();

    use verum_compiler::{CompilationPipeline, CompilerOptions, CoreConfig, Session};
    let mut session = Session::new(CompilerOptions {
        input: core_dir.join("mod.vr"),
        ..Default::default()
    });
    let result = CompilationPipeline::new_core(
        &mut session,
        CoreConfig::new(&core_dir).with_output(&output),
    )
    .compile_core()
    .expect("compile variant_proto_arg archive");
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    let archive = verum_vbc::archive::read_archive_from_file(&output).unwrap();
    let metadata = archive_to_core_metadata(&archive).unwrap_or_else(|e| {
        panic!("pure Variant path in protocol argument must keep its declared sum identity: {e}")
    });
    // Negative control: a structurally identical distinct sum type `OtherErr`
    // must NOT satisfy `FromLike<CredErr>`.
    let bad = consumer_errors(
        &metadata,
        r#"
        mount core.base.FromLike;
        mount core.cred.{CredErr, OtherErr};
        type BadTls is Failed(Int);
        implement FromLike<CredErr> for BadTls {
            fn from_val(err: OtherErr) -> BadTls {
                match err {
                    OtherErr.BadCert(n) => BadTls.Failed(n),
                    OtherErr.BadKey(n) => BadTls.Failed(n),
                }
            }
        }
        "#,
        false,
    );
    assert!(
        bad.iter().any(|e| e.contains("method `from_val` has carrier")),
        "distinct sum OtherErr must not satisfy FromLike<CredErr>, got: {bad:?}"
    );
}

#[test]
fn mounted_context_protocol_preserves_lexical_and_provider_identity() {
    use verum_modules::{ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module};
    let provider = r#"
module core.impl_telescope;
public context protocol ComputeDevice {
    fn device_id() -> Int;
}
public type CPUDevice is ();
implement ComputeDevice for CPUDevice {
    fn device_id() -> Int { 7 }
}
public type TensorClient is { id: Int };
implement TensorClient {
    public fn current() -> Int using [ComputeDevice] { ComputeDevice.device_id() }
}
"#;
    let metadata =
        Arc::new(publish(&source_module(provider)).expect("round trip context protocol"));
    let client = r#"
mount core.impl_telescope.{ComputeDevice, CPUDevice, TensorClient};
public fn main() -> Int {
    provide ComputeDevice = CPUDevice;
    TensorClient.current()
}
"#;
    for archived in [false, true] {
        let check = |source: &str| {
            let mut registry = ModuleRegistry::new();
            let mut checker = if archived {
                for module in
                    verum_types::module_projection::project_modules(&metadata, None, |_| {
                        registry.allocate_id()
                    })
                    .unwrap()
                {
                    registry.register(module);
                }
                TypeChecker::new_with_core(metadata.clone())
            } else {
                let ast = Parser::new(provider).parse_module().unwrap();
                let mut module = ModuleInfo::new(
                    registry.allocate_id(),
                    ModulePath::from_str(OWNER),
                    ast,
                    verum_ast::FileId::new(0),
                    provider.into(),
                );
                module.exports =
                    extract_exports_from_module(&module.ast, module.id, &module.path).unwrap();
                registry.register(module);
                TypeChecker::new()
            };
            checker.set_module_registry_direct(registry);
            checker.set_current_module_path("consumer");
            checker.register_primitives();
            diagnostics(&mut checker, source)
        };
        let renamed = client.replace(
            "ComputeDevice, CPUDevice",
            "ComputeDevice as Hardware, CPUDevice",
        );
        let alias = renamed.replace("provide ComputeDevice", "provide Hardware");
        for source in [client, alias.as_str()] {
            let errors = check(source);
            assert!(
                errors.is_empty(),
                "archived={archived}: {source}: {errors:?}"
            );
        }
        let foreign = renamed
            .replace(
                "public fn main()",
                "
            context ComputeDevice { fn tick() -> Int; }
            type LocalDevice is ();
            implement LocalDevice { fn tick(&self) -> Int { 0 } }
            public fn main()",
            )
            .replace("= CPUDevice;", "= LocalDevice;");
        for (source, expected) in [
            (renamed, "E605"),
            (
                client.replace("provide ComputeDevice = CPUDevice;", ""),
                "E613",
            ),
            (foreign, "E613"),
            (client.replace("= CPUDevice;", "= 42;"), "E405"),
        ] {
            let errors = check(&source);
            let matched = errors.iter().any(|e| {
                e.contains(expected)
                    || match expected {
                        "E605" => e.contains("undefined context: ComputeDevice"),
                        "E613" => e.contains("missing context:") && e.contains("ComputeDevice"),
                        "E405" => {
                            e.contains("no implementation proves") && e.contains("ComputeDevice")
                        }
                        _ => false,
                    }
            });
            assert!(
                matched,
                "archived={archived}, expected {expected}: {source}: {errors:?}"
            );
        }
    }
}

#[test]
fn archived_context_protocol_and_context_using_clauses_respect_scope_and_visibility() {
    use verum_compiler::{CompilationPipeline, CompilerOptions, CoreConfig, Session};
    let dir = tempfile::tempdir().expect("tempdir");
    let core_dir = dir.path().join("core");
    let output = dir.path().join("ctx_using.vbca");
    std::fs::create_dir_all(core_dir.join("gpu")).unwrap();
    std::fs::create_dir_all(core_dir.join("rand")).unwrap();
    std::fs::create_dir_all(core_dir.join("math")).unwrap();
    std::fs::write(
        core_dir.join("mod.vr"),
        "module core;\npublic module gpu;\npublic module rand;\npublic module math;\n",
    )
    .unwrap();
    std::fs::write(
        core_dir.join("gpu/mod.vr"),
        r#"
module core.gpu;
public context protocol ComputeDev {
    fn device_id() -> Int;
}
public type PlainProto is protocol {
    fn tag() -> Int;
};
context SecretCtx {
    fn secret() -> Int;
}
"#,
    )
    .unwrap();
    std::fs::write(
        core_dir.join("rand/mod.vr"),
        r#"
module core.rand;
public context Rng {
    fn next_int() -> Int;
}
"#,
    )
    .unwrap();
    std::fs::write(
        core_dir.join("math/mod.vr"),
        r#"
module core.math;
mount core.gpu.{ComputeDev, PlainProto};
mount core.rand.{Rng};

context LocalPrivateCtx {
    fn channel() -> Int;
}

public type TensorDev is { id: Int };

implement TensorDev {
    public fn current() -> Self using [ComputeDev] {
        TensorDev { id: ComputeDev.device_id() }
    }
    public fn random_dev() -> Self using [Rng, ComputeDev] {
        TensorDev { id: Rng.next_int() + ComputeDev.device_id() }
    }
    public fn local_only(&self) -> Int using [LocalPrivateCtx] {
        self.id + LocalPrivateCtx.channel()
    }
}
"#,
    )
    .unwrap();

    let mut session = Session::new(CompilerOptions {
        input: core_dir.join("mod.vr"),
        ..Default::default()
    });
    let result = CompilationPipeline::new_core(
        &mut session,
        CoreConfig::new(&core_dir).with_output(&output),
    )
    .compile_core()
    .expect("compile ctx_using archive");
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    let archive = verum_vbc::archive::read_archive_from_file(&output).unwrap();
    let metadata = archive_to_core_metadata(&archive).unwrap_or_else(|e| {
        panic!("mounted context protocol, public context, and own private context must validate: {e}")
    });
    assert!(
        metadata.declared_context_owners.contains(&verum_common::Text::from("core.rand.Rng")),
        "public context owner must be recorded"
    );
    assert!(
        metadata.declared_context_owners.contains(&verum_common::Text::from("core.math.LocalPrivateCtx")),
        "own private context owner must be recorded"
    );

    // The full SDK publishes empty module ASTs with real export tables.
    // Their presence must not hide the owner’s archived imports, or grant
    // any of those imports to the client of TensorDev.
    let projected_errors = |snapshot: &CoreMetadata, source: &str| {
        let mut registry = verum_modules::ModuleRegistry::new();
        let modules = verum_types::module_projection::project_modules(snapshot, None, |_| {
            registry.allocate_id()
        })
        .unwrap();
        for module in modules {
            registry.register(module);
        }
        let owner = registry.get_by_path("core.math").unwrap();
        assert!(owner.file_id.is_dummy() && owner.ast.items.is_empty());
        let mut checker = TypeChecker::new_with_core(Arc::new(snapshot.clone()));
        checker.set_module_registry_direct(registry);
        checker.set_current_module_path("consumer");
        checker.register_primitives();
        diagnostics(&mut checker, source)
    };
    let consumer = "mount core.math.TensorDev; fn read(d: TensorDev) -> Int { 42 }";
    let errors = projected_errors(&metadata, consumer);
    assert!(errors.is_empty(), "projected owner scope: {errors:?}");
    let leak = projected_errors(
        &metadata,
        "mount core.math.TensorDev; fn read(d: TensorDev) -> Int using [ComputeDev] { 42 }",
    );
    assert!(leak.iter().any(|e| e.contains("ComputeDev")), "{leak:?}");

    // Negative controls on mutated metadata:
    // 1. Removing the lexical binding for `ComputeDev` from `core.math` must reject unmounted context.
    let mut unmounted = metadata.clone();
    if let Some(bindings) = unmounted.declaration_type_bindings.get_mut(&verum_common::Text::from("core.math")) {
        bindings.remove(&verum_common::Text::from("ComputeDev"));
    }
    if let Some(bindings) = unmounted.declaration_context_bindings.get_mut(&verum_common::Text::from("core.math")) {
        bindings.remove(&verum_common::Text::from("ComputeDev"));
    }
    let errors = projected_errors(&unmounted, consumer);
    assert!(errors.iter().any(|e| e.contains("ComputeDev")), "{errors:?}");
    let err_unmounted = verum_types::TypeChecker::validate_source_implementation_metadata(
        std::sync::Arc::new(unmounted),
    )
    .expect_err("unmounted context must not resolve globally");
    assert!(
        format!("{err_unmounted:?}").contains("UndefinedContext")
            && format!("{err_unmounted:?}").contains("ComputeDev"),
        "expected UndefinedContext for unmounted ComputeDev, got: {err_unmounted:?}"
    );

    // 2. Rebinding `ComputeDev` in `core.math` to non-context `PlainProto` must be rejected.
    let mut non_ctx = metadata.clone();
    for map in [
        &mut non_ctx.declaration_type_bindings,
        &mut non_ctx.declaration_context_bindings,
    ] {
        map.entry(verum_common::Text::from("core.math"))
            .or_default()
            .insert(
                verum_common::Text::from("ComputeDev"),
                Some(verum_common::Text::from("core.gpu.PlainProto")),
            );
    }
    let err_non_ctx = verum_types::TypeChecker::validate_source_implementation_metadata(
        std::sync::Arc::new(non_ctx),
    )
    .expect_err("constraint protocol must not satisfy using clause");
    assert!(
        format!("{err_non_ctx:?}").contains("UndefinedContext")
            || format!("{err_non_ctx:?}").contains("NonContextProtocolInUsing"),
        "expected context rejection for PlainProto, got: {err_non_ctx:?}"
    );

    // 3. Rebinding `Rng` in `core.math` to cross-module private `core.gpu.SecretCtx` must be rejected.
    let mut private_cross = metadata.clone();
    private_cross
        .declaration_context_bindings
        .entry(verum_common::Text::from("core.math"))
        .or_default()
        .insert(
            verum_common::Text::from("Rng"),
            Some(verum_common::Text::from("core.gpu.SecretCtx")),
        );
    let err_private = verum_types::TypeChecker::validate_source_implementation_metadata(
        std::sync::Arc::new(private_cross),
    )
    .expect_err("cross-module private context must be rejected");
    assert!(
        format!("{err_private:?}").contains("UndefinedContext"),
        "expected UndefinedContext for inaccessible cross-module SecretCtx, got: {err_private:?}"
    );
}

#[test]
fn transparent_scalar_alias_inherent_impl_matches_own_alias_only() {
    use verum_compiler::{CompilationPipeline, CompilerOptions, CoreConfig, Session};
    let dir = tempfile::tempdir().expect("tempdir");
    let core_dir = dir.path().join("core");
    let output = dir.path().join("scalar_alias_impl.vbca");
    std::fs::create_dir_all(core_dir.join("num")).unwrap();
    std::fs::write(core_dir.join("mod.vr"), "module core;\npublic module num;\n").unwrap();
    std::fs::write(
        core_dir.join("num/mod.vr"),
        r#"
module core.num;

public type BoxedVal is U64;
public type OtherVal is U64;

implement BoxedVal {
    public fn from_bool(flag: Bool) -> Self {
        if flag { 1_u64 } else { 0_u64 }
    }
    private fn hidden() -> Self { 0_u64 }
    public fn zero() -> Self {
        0 as U64
    }
    public fn raw(self) -> U64 {
        self
    }
}
"#,
    )
    .unwrap();

    let mut session = Session::new(CompilerOptions {
        input: core_dir.join("mod.vr"),
        ..Default::default()
    });
    let result = CompilationPipeline::new_core(
        &mut session,
        CoreConfig::new(&core_dir).with_output(&output),
    )
    .compile_core()
    .expect("compile scalar_alias_impl archive");
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    let archive = verum_vbc::archive::read_archive_from_file(&output).unwrap();
    let metadata = archive_to_core_metadata(&archive).unwrap_or_else(|e| {
        panic!("transparent scalar alias inherent impl must validate under its declared alias owner: {e}")
    });

    let client = |source: &str| {
        let mut registry = verum_modules::ModuleRegistry::new();
        let modules = verum_types::module_projection::project_modules(&metadata, None, |_| {
            registry.allocate_id()
        })
        .unwrap();
        for module in modules {
            registry.register(module);
        }
        let mut checker = TypeChecker::new_with_core(Arc::new(metadata.clone()));
        checker.set_module_registry_direct(registry);
        checker.set_current_module_path("consumer");
        checker.register_primitives();
        diagnostics(&mut checker, source)
    };
    for source in [
        "mount core.num.BoxedVal; fn read() -> U64 { BoxedVal.from_bool(true) }",
        "mount core.num.BoxedVal as Word; fn read() -> Word { Word.from_bool(false) }",
        "fn read() -> U64 { core.num.BoxedVal.from_bool(true) }",
    ] {
        let errors = client(source);
        assert!(errors.is_empty(), "{source}: {errors:?}");
    }
    for (call, member) in [
        ("OtherVal.from_bool(true)", "from_bool"),
        ("UInt64.from_bool(true)", "from_bool"),
        ("U64.from_bool(true)", "from_bool"),
        ("BoxedVal.hidden()", "hidden"),
    ] {
        let errors = client(&format!(
            "mount core.num.{{BoxedVal, OtherVal}}; fn read() -> U64 {{ let _ = BoxedVal.zero(); {call} }}"
        ));
        assert!(errors.iter().any(|e| e.contains(member)), "{call}: {errors:?}");
    }

    // Negative controls: mutate ONLY the impl target (`U64` / `OtherVal`) while keeping
    // the exact original method signatures so we specifically verify the alias owner check.
    let orig_decl = metadata
        .inherent_implementations
        .get(&verum_common::Text::from("core.num.BoxedVal"))
        .unwrap()[0]
        .declaration()
        .unwrap();
    for (bad_target, label) in [("U64", "forged `implement U64`"), ("OtherVal", "sibling alias `implement OtherVal`")] {
        let mut forged = metadata.clone();
        let parsed = Parser::new(&format!("implement {bad_target} {{}}")).parse_module().unwrap();
        let verum_ast::ItemKind::Impl(target_only) = &parsed.items[0].kind else { panic!("impl") };
        let mut mutated = orig_decl.clone();
        mutated.kind = target_only.kind.clone();
        let source = verum_ast::source_implementation::AssociatedImplementationSource::new(
            verum_common::Text::from("core.num"),
            &mutated,
        )
        .unwrap();
        forged.inherent_implementations.insert(
            verum_common::Text::from("core.num.BoxedVal"),
            verum_common::List::from_iter([source]),
        );
        let err = verum_types::TypeChecker::validate_source_implementation_metadata(
            std::sync::Arc::new(forged),
        )
        .expect_err(&format!("{label} must not attach to transparent alias BoxedVal"));
        assert!(
            format!("{err:?}").contains("source implementation differs from its metadata"),
            "expected exact owner refusal for {label}, got: {err:?}"
        );
    }
}

#[test]
fn qualified_reexport_path_in_archived_method_validates_after_reexport_scan() {
    use verum_compiler::{CompilationPipeline, CompilerOptions, CoreConfig, Session};
    let dir = tempfile::tempdir().expect("tempdir");
    let core_dir = dir.path().join("core");
    let output = dir.path().join("reexport_param.vbca");
    std::fs::create_dir_all(core_dir.join("net/handshake")).unwrap();
    std::fs::create_dir_all(core_dir.join("net/h3")).unwrap();
    std::fs::write(core_dir.join("mod.vr"), "module core;\npublic module net;\n").unwrap();
    std::fs::write(
        core_dir.join("net/mod.vr"),
        "module core.net;\npublic module handshake;\npublic module h3;\n",
    )
    .unwrap();
    std::fs::write(
        core_dir.join("net/handshake/mod.vr"),
        "module core.net.handshake;\npublic module resumption;\npublic mount .resumption.{ClientSession};\n",
    )
    .unwrap();
    std::fs::write(
        core_dir.join("net/handshake/resumption.vr"),
        r#"
module core.net.handshake.resumption;
public type ClientSession is { public limit: Int };
public type UnexportedSession is { public limit: Int };
"#,
    )
    .unwrap();
    std::fs::write(
        core_dir.join("net/h3/mod.vr"),
        r#"
module core.net.h3;
public type H3Client is { ok: Bool };
implement H3Client {
    public fn resume(session: core.net.handshake.ClientSession) -> Int {
        session.limit
    }
}
"#,
    )
    .unwrap();

    let mut session = Session::new(CompilerOptions {
        input: core_dir.join("mod.vr"),
        ..Default::default()
    });
    let result = CompilationPipeline::new_core(
        &mut session,
        CoreConfig::new(&core_dir).with_output(&output),
    )
    .compile_core()
    .expect("compile reexport_param archive");
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    let archive = verum_vbc::archive::read_archive_from_file(&output).unwrap();
    let metadata = verum_compiler::precompile::build_core_metadata_for_archive(
        &archive,
        &core_dir,
        blake3::hash(b"reexport_param"),
        false,
    )
    .unwrap_or_else(|e| {
        panic!("qualified public re-export path in archived method must validate after reexport scan: {e}")
    });

    // Negative control: dropping the re-export entry from `module_reexports` must reject
    // `core.net.handshake.ClientSession` as TypeNotFound (no unexported submodule traversal).
    let mut no_reexport = metadata.clone();
    no_reexport.module_reexports.remove(&verum_common::Text::from("core.net.handshake"));
    let err = verum_types::TypeChecker::validate_source_implementation_metadata(
        std::sync::Arc::new(no_reexport),
    )
    .expect_err("without public re-export, core.net.handshake.ClientSession must be rejected");
    assert!(
        format!("{err:?}").contains("TypeNotFound")
            && format!("{err:?}").contains("core.net.handshake.ClientSession"),
        "expected TypeNotFound for missing re-export, got: {err:?}"
    );
}

#[test]
fn private_type_implementations_validate_in_their_declaring_module_after_visibility_marking() {
    use verum_compiler::{CompilationPipeline, CompilerOptions, CoreConfig, Session};
    let dir = tempfile::tempdir().expect("tempdir");
    let core_dir = dir.path().join("core");
    let output = dir.path().join("private_impl.vbca");
    std::fs::create_dir_all(core_dir.join("term/app")).unwrap();
    std::fs::write(core_dir.join("mod.vr"), "module core;\npublic module term;\n").unwrap();
    std::fs::write(core_dir.join("term/mod.vr"), "module core.term;\npublic module app;\n").unwrap();
    std::fs::write(
        core_dir.join("term/app/mod.vr"),
        "module core.term.app;\npublic module prompt;\npublic mount .prompt.{confirm};\n",
    )
    .unwrap();
    std::fs::write(
        core_dir.join("term/app/prompt.vr"),
        r#"
module core.term.app.prompt;

type PromptTerminal is protocol {
    fn width(&self) -> Int;
};

type InteractiveTerminal is { columns: Int };

implement InteractiveTerminal {
    fn new() -> InteractiveTerminal {
        InteractiveTerminal { columns: 80 }
    }
}

implement PromptTerminal for InteractiveTerminal {
    fn width(&self) -> Int { self.columns }
}

public fn confirm() -> Int {
    let terminal = InteractiveTerminal.new();
    terminal.width()
}
"#,
    )
    .unwrap();
    let mut session = Session::new(CompilerOptions {
        input: core_dir.join("mod.vr"),
        ..Default::default()
    });
    let result = CompilationPipeline::new_core(
        &mut session,
        CoreConfig::new(&core_dir).with_output(&output),
    )
    .compile_core()
    .expect("compile private_impl archive");
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    let archive = verum_vbc::archive::read_archive_from_file(&output).unwrap();
    let metadata = verum_compiler::precompile::build_core_metadata_for_archive(
        &archive,
        &core_dir,
        blake3::hash(b"private_impl"),
        false,
    )
    .unwrap_or_else(|e| {
        panic!("private type implementations must validate in their declaring module: {e:?}")
    });
    let descriptor = metadata
        .types
        .get(&Text::from("core.term.app.prompt.InteractiveTerminal"))
        .expect("private descriptor retained");
    assert!(!descriptor.is_public, "visibility marking must keep the type private");

    // Negative control: another module still cannot name the private type.
    let bad = consumer_errors(
        &metadata,
        r#"
        fn probe() -> Int {
            let t: core.term.app.prompt.InteractiveTerminal = core.term.app.prompt.InteractiveTerminal.new();
            0
        }
        "#,
        false,
    );
    assert!(!bad.is_empty(), "a private stdlib type must stay unnameable outside its module");
}

fn archived_packet(with_disabled_owner: bool) -> CoreMetadata {
    use verum_types::core_metadata::{decode_metadata, encode_metadata};
    let dir = tempfile::tempdir().unwrap();
    let core = dir.path();
    std::fs::write(
        core.join("mod.vr"),
        "module core; public module impl_telescope;",
    )
    .unwrap();
    let active = r#"
        module core.impl_telescope;
        const WIDTH: Int = 3;
        public type Packet is { public values: [Int; WIDTH] };
        public fn packet_values(p: Packet) -> [Int; WIDTH] { p.values }
        implement Packet {
            public fn values(&self) -> [Int; WIDTH] { self.values }
        }
    "#;
    std::fs::write(core.join("impl_telescope.vr"), active).unwrap();
    if with_disabled_owner {
        // Both paths map to one owner. The inactive header cannot change the count.
        std::fs::create_dir(core.join("impl_telescope")).unwrap();
        std::fs::write(
            core.join("impl_telescope/mod.vr"),
            r#"@cfg(all(target_os = "linux", target_os = "windows"))
                module core.impl_telescope;
                const WIDTH: Int = 9;"#,
        )
        .unwrap();
    }

    let mut builder = ArchiveBuilder::new();
    let module = source_module(active);
    builder.add_module(OWNER, &module, &[]).unwrap();
    let mut bytes = List::new();
    write_archive(&builder.finish(), &mut bytes).unwrap();
    let archive = read_archive(std::io::Cursor::new(bytes.as_slice())).unwrap();
    let metadata = verum_compiler::precompile::build_core_metadata_for_archive(
        &archive,
        core,
        blake3::hash(active.as_bytes()),
        false,
    )
    .expect("named fixed array dimensions must be verified before publication");
    decode_metadata(&encode_metadata(&metadata).unwrap()).unwrap()
}

#[test]
fn archived_array_extent_uses_selected_owner_on_the_client() {
    for disabled in [false, true] {
        let metadata = archived_packet(disabled);
        assert_eq!(
            metadata
                .count_constants
                .get(&Text::from("core.impl_telescope.WIDTH")),
            Some(&3)
        );
        for eager in [false, true] {
            let client = |size| {
                consumer_errors(
                    &metadata,
                    &format!(
                        "mount core.impl_telescope.Packet; fn take(p: Packet) -> [Int; {size}] {{ p.values() }}"
                    ),
                    eager,
                )
            };
            let valid = client(3);
            assert!(
                valid.is_empty(),
                "disabled={disabled}, eager={eager}: {valid:?}"
            );
            let wrong = client(9);
            assert!(
                !wrong.is_empty(),
                "wrong array extent accepted (disabled={disabled}, eager={eager})"
            );
        }
    }
}

#[test]
fn archived_array_extent_requires_a_checked_value_and_its_own_constant_declaration() {
    use verum_types::core_metadata::{encode_metadata, validate_archive_array_extents};
    let original = archived_packet(false);
    let key = Text::from("core.impl_telescope.WIDTH");
    let reject = |bad: CoreMetadata| {
        let error =
            validate_archive_array_extents(&bad).expect_err("bad named array extent accepted");
        assert!(error.contains("array extent"), "{error}");
        assert!(encode_metadata(&bad).is_err());
    };
    let mut sibling = original.clone();
    sibling
        .count_constants
        .insert("core.foreign.WIDTH".into(), 9);
    sibling.count_constants.insert("core.WIDTH".into(), 9);
    validate_archive_array_extents(&sibling).unwrap();

    let mut wrong = original.clone();
    wrong.count_constants.insert(key.clone(), 9);
    reject(wrong);
    let mut missing = original.clone();
    missing.count_constants.remove(&key);
    reject(missing);
    sibling.count_constants.remove(&key);
    sibling
        .count_constants
        .insert("core.foreign.WIDTH".into(), 3);
    sibling.count_constants.insert("core.WIDTH".into(), 3);
    reject(sibling);
    let mut missing = original.clone();
    missing.functions.remove(&key);
    reject(missing);
    for mutate in [
        (|f: &mut verum_types::core_metadata::FunctionDescriptor| f.is_const = false) as fn(&mut _),
        |f| f.origin_module_path = Some("core.foreign".into()),
        |f| f.name = "core.foreign.WIDTH".into(),
        |f| f.return_type = "Bool".into(),
    ] {
        let mut forged = original.clone();
        mutate(forged.functions.get_mut(&key).unwrap());
        reject(forged);
    }
}

#[test]
fn archived_array_extent_checks_arithmetic_and_rejects_shadowed_counts() {
    use verum_types::core_metadata::validate_archive_array_extents;
    let original = archived_packet(false);
    let key = Text::from("core.impl_telescope.packet_values");
    assert_eq!(
        original.functions.get(&key).unwrap().return_type.as_str(),
        "[Int; 3]"
    );
    let with_source = |source: &str| {
        let mut metadata = original.clone();
        let signature = metadata
            .functions
            .get_mut(&key)
            .unwrap()
            .source_signature
            .as_mut().map(std::sync::Arc::make_mut)
            .unwrap();
        signature.return_type = Some(
            verum_fast_parser::FastParser::new()
                .parse_type_str(&format!("[Int; {source}]"), verum_ast::FileId::new(0))
                .unwrap(),
        );
        metadata
    };
    validate_archive_array_extents(&with_source("WIDTH * 2 - 3")).unwrap();
    for count in [
        "WIDTH + 1",
        "WIDTH - 4",
        "WIDTH / (WIDTH - WIDTH)",
        "WIDTH + 9223372036854775807",
        "other.WIDTH",
        "missing()",
        "WIDTH == 3",
    ] {
        assert!(
            validate_archive_array_extents(&with_source(count)).is_err(),
            "{count}"
        );
    }
    for shadow in [
        "public fn packet_values<WIDTH: meta Int>(p: Packet) -> [Int; WIDTH] { p.values }",
        "public fn packet_values(WIDTH: Packet) -> [Int; WIDTH] { WIDTH.values }",
    ] {
        let mut shadowed = original.clone();
        let signature = shadowed
            .functions
            .get_mut(&key)
            .unwrap()
            .source_signature
            .as_mut().map(std::sync::Arc::make_mut)
            .unwrap();
        let ast = Parser::new(shadow).parse_module().unwrap();
        let verum_ast::ItemKind::Function(indexed) = &ast.items[0].kind else {
            panic!("callable")
        };
        signature.generics = indexed.generics.clone();
        signature.params = indexed.params.clone();
        assert!(
            validate_archive_array_extents(&shadowed).is_err(),
            "{shadow}"
        );
    }
}

#[test]
fn archived_array_extent_named_by_module_constant_resolves_from_published_constants() {
    use verum_compiler::{CompilationPipeline, CompilerOptions, CoreConfig, Session};
    let dir = tempfile::tempdir().expect("tempdir");
    let core_dir = dir.path().join("core");
    let output = dir.path().join("count_const.vbca");
    std::fs::create_dir_all(core_dir.join("event")).unwrap();
    std::fs::write(core_dir.join("mod.vr"), "module core;\npublic module event;\n").unwrap();
    std::fs::write(
        core_dir.join("event/mod.vr"),
        "module core.event;\npublic module stream;\npublic mount .stream.{EventStream};\n",
    )
    .unwrap();
    std::fs::write(
        core_dir.join("event/stream.vr"),
        r#"
module core.event.stream;

const READ_BUF_SIZE: Int = 16;

public type EventStream is {
    fd: Int,
    read_buf: [Byte; READ_BUF_SIZE],
};

implement EventStream {
    public fn new(fd: Int) -> EventStream {
        EventStream { fd: fd, read_buf: [0; READ_BUF_SIZE] }
    }
    public fn fd(&self) -> Int { self.fd }
}
"#,
    )
    .unwrap();
    let mut session = Session::new(CompilerOptions {
        input: core_dir.join("mod.vr"),
        ..Default::default()
    });
    let result = CompilationPipeline::new_core(
        &mut session,
        CoreConfig::new(&core_dir).with_output(&output),
    )
    .compile_core()
    .expect("compile count_const archive");
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    let archive = verum_vbc::archive::read_archive_from_file(&output).unwrap();
    let metadata = verum_compiler::precompile::build_core_metadata_for_archive(
        &archive,
        &core_dir,
        blake3::hash(b"count_const"),
        false,
    )
    .unwrap_or_else(|e| panic!("archived array extent must resolve its module constant: {e:?}"));
    assert_eq!(
        metadata.count_constants.get(&Text::from("core.event.stream.READ_BUF_SIZE")),
        Some(&16),
        "the checked module constant must be published"
    );

    // Negative control: without the published constant the archived extent
    // cannot be re-elaborated and admission refuses it.
    let mut stripped = metadata.clone();
    stripped.count_constants.remove(&Text::from("core.event.stream.READ_BUF_SIZE"));
    let error = verum_types::TypeChecker::validate_source_implementation_metadata(Arc::new(stripped))
        .expect_err("an unresolved archived array extent must be refused");
    assert!(format!("{error:?}").contains("array length"), "{error:?}");
}

#[test]
fn transparent_scalar_alias_protocol_impl_validates_under_declared_owner() {
    use verum_compiler::{CompilationPipeline, CompilerOptions, CoreConfig, Session};
    let dir = tempfile::tempdir().expect("tempdir");
    let core_dir = dir.path().join("core");
    let output = dir.path().join("alias_proto_impl.vbca");
    std::fs::create_dir_all(core_dir.join("base")).unwrap();
    std::fs::create_dir_all(core_dir.join("sys")).unwrap();
    std::fs::write(core_dir.join("mod.vr"), "module core;\npublic module base;\npublic module sys;\n").unwrap();
    std::fs::write(
        core_dir.join("base/mod.vr"),
        r#"
module core.base;
public type IntCoercible is protocol {};
"#,
    )
    .unwrap();
    std::fs::write(
        core_dir.join("sys/mod.vr"),
        "module core.sys;\npublic module io_engine;\npublic mount .io_engine.{Port, OtherPort};\n",
    )
    .unwrap();
    std::fs::write(
        core_dir.join("sys/io_engine.vr"),
        r#"
module core.sys.io_engine;
mount core.base.{IntCoercible};

public type Port is UInt16;
public type OtherPort is UInt16;

implement IntCoercible for Port {}
"#,
    )
    .unwrap();
    let mut session = Session::new(CompilerOptions {
        input: core_dir.join("mod.vr"),
        ..Default::default()
    });
    let result = CompilationPipeline::new_core(
        &mut session,
        CoreConfig::new(&core_dir).with_output(&output),
    )
    .compile_core()
    .expect("compile alias_proto_impl archive");
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    let archive = verum_vbc::archive::read_archive_from_file(&output).unwrap();
    let metadata = verum_compiler::precompile::build_core_metadata_for_archive(
        &archive,
        &core_dir,
        blake3::hash(b"alias_proto_impl"),
        false,
    )
    .unwrap_or_else(|e| panic!("transparent scalar alias protocol impl must validate: {e:?}"));

    // Negative control 1: attaching an impl targeting the underlying scalar
    // `UInt16` to alias owner `core.sys.io_engine.Port` must be refused.
    let mut forged_scalar = metadata.clone();
    for implementation in &mut forged_scalar.implementations {
        if implementation.protocol.as_str().ends_with("IntCoercible")
            && implementation.target_type.as_str().ends_with("Port")
        {
            let source = implementation
                .source_implementation
                .as_ref()
                .expect("source impl");
            let mut decl = source.declaration().expect("parse source impl");
            if let verum_ast::decl::ImplKind::Protocol { for_type, .. } = &mut decl.kind {
                *for_type = verum_ast::Type::new(
                    verum_ast::TypeKind::Path(verum_ast::Path::single(verum_ast::Ident::new(
                        "UInt16",
                        for_type.span,
                    ))),
                    for_type.span,
                );
            }
            let forged = verum_ast::source_implementation::AssociatedImplementationSource::new(
                source.origin_module().into(),
                &decl,
            )
            .expect("rebuild forged scalar source");
            implementation.source_implementation = Some(forged);
        }
    }
    let error = verum_types::TypeChecker::validate_source_implementation_metadata(Arc::new(forged_scalar))
        .expect_err("forged scalar target for transparent alias owner must be refused");
    assert!(format!("{error:?}").contains("E405"), "{error:?}");

    // Negative control 2: attaching an impl targeting a sibling alias
    // `OtherPort` (same underlying `UInt16`) to owner `Port` must be refused.
    let mut forged_sibling = metadata.clone();
    for implementation in &mut forged_sibling.implementations {
        if implementation.protocol.as_str().ends_with("IntCoercible")
            && implementation.target_type.as_str().ends_with("Port")
        {
            let source = implementation
                .source_implementation
                .as_ref()
                .expect("source impl");
            let mut decl = source.declaration().expect("parse source impl");
            if let verum_ast::decl::ImplKind::Protocol { for_type, .. } = &mut decl.kind {
                *for_type = verum_ast::Type::new(
                    verum_ast::TypeKind::Path(verum_ast::Path::single(verum_ast::Ident::new(
                        "OtherPort",
                        for_type.span,
                    ))),
                    for_type.span,
                );
            }
            let forged = verum_ast::source_implementation::AssociatedImplementationSource::new(
                source.origin_module().into(),
                &decl,
            )
            .expect("rebuild forged sibling source");
            implementation.source_implementation = Some(forged);
        }
    }
    let error = verum_types::TypeChecker::validate_source_implementation_metadata(Arc::new(forged_sibling))
        .expect_err("forged sibling alias target must be refused");
    assert!(format!("{error:?}").contains("E405"), "{error:?}");
}

#[test]
fn homonym_pure_variant_copy_impl_loads_declared_resource_discipline() {
    use verum_compiler::{CompilationPipeline, CompilerOptions, CoreConfig, Session};
    let dir = tempfile::tempdir().expect("tempdir");
    let core_dir = dir.path().join("core");
    let output = dir.path().join("homonym_copy_discipline.vbca");
    std::fs::create_dir_all(core_dir.join("base")).unwrap();
    std::fs::create_dir_all(core_dir.join("net")).unwrap();
    std::fs::create_dir_all(core_dir.join("types")).unwrap();
    std::fs::write(
        core_dir.join("mod.vr"),
        "module core;\npublic module base;\npublic module net;\npublic module types;\n",
    )
    .unwrap();
    std::fs::write(
        core_dir.join("base/mod.vr"),
        r#"
module core.base;
public module protocols;
public mount .protocols.{Copy, Drop};
"#,
    )
    .unwrap();
    std::fs::write(
        core_dir.join("base/protocols.vr"),
        r#"
module core.base.protocols;
public type Copy is protocol {};
public type Drop is protocol {
    fn drop(&mut self);
};
"#,
    )
    .unwrap();
    // Alphabetically earlier module takes the simple-name slot `Layer` with a protocol.
    std::fs::write(
        core_dir.join("net/mod.vr"),
        r#"
module core.net;
public type Layer<Inner> is protocol {
    fn wrap(&self, inner: Inner) -> Inner;
};
"#,
    )
    .unwrap();
    // Later module declares a pure payload-free variant also named `Layer` with
    // no inherent impls, only a `Copy` protocol impl.
    std::fs::write(
        core_dir.join("types/mod.vr"),
        "module core.types;\npublic module two_level;\npublic mount .two_level.{Layer};\n",
    )
    .unwrap();
    std::fs::write(
        core_dir.join("types/two_level.vr"),
        r#"
module core.types.two_level;
mount core.base.protocols.{Copy};

public type Layer is Fibrant | Strict;
implement Copy for Layer {}
"#,
    )
    .unwrap();

    let mut session = Session::new(CompilerOptions {
        input: core_dir.join("mod.vr"),
        ..Default::default()
    });
    let result = CompilationPipeline::new_core(
        &mut session,
        CoreConfig::new(&core_dir).with_output(&output),
    )
    .compile_core()
    .expect("compile homonym_copy_discipline archive");
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    let archive = verum_vbc::archive::read_archive_from_file(&output).unwrap();
    let metadata = verum_compiler::precompile::build_core_metadata_for_archive(
        &archive,
        &core_dir,
        blake3::hash(b"homonym_copy_discipline"),
        false,
    )
    .unwrap_or_else(|e| {
        panic!("homonym pure variant Copy impl must load its declared resource discipline: {e:?}")
    });

    // Negative control 1: tampering the descriptor's resource_discipline to
    // Unknown must still be refused by Copy validation.
    let mut unknown_meta = metadata.clone();
    for td in unknown_meta.types.values_mut() {
        if td.name == "Layer"
            && td.origin_module_path.as_deref().unwrap_or(td.module_path.as_str())
                == "core.types.two_level"
        {
            td.resource_discipline = verum_common::ResourceDiscipline::Unknown;
        }
    }
    let err_unknown = verum_types::TypeChecker::validate_source_implementation_metadata(Arc::new(unknown_meta))
        .expect_err("Copy for type with Unknown resource discipline must be refused");
    assert!(format!("{err_unknown:?}").contains("Unknown resource discipline"), "{err_unknown:?}");

    // Negative control 2: tampering the descriptor's resource_discipline to
    // Affine must still be refused by Copy validation.
    let mut affine_meta = metadata.clone();
    for td in affine_meta.types.values_mut() {
        if td.name == "Layer"
            && td.origin_module_path.as_deref().unwrap_or(td.module_path.as_str())
                == "core.types.two_level"
        {
            td.resource_discipline = verum_common::ResourceDiscipline::Affine;
        }
    }
    let err_affine = verum_types::TypeChecker::validate_source_implementation_metadata(Arc::new(affine_meta))
        .expect_err("Copy for Affine type must be refused");
    assert!(format!("{err_affine:?}").contains("Affine resource discipline"), "{err_affine:?}");
}

#[test]
fn rank2_callable_field_with_associated_projection_encodes_and_decodes_metadata() {
    use verum_compiler::{CompilationPipeline, CompilerOptions, CoreConfig, Session};
    let dir = tempfile::tempdir().expect("tempdir");
    let core_dir = dir.path().join("core");
    let output = dir.path().join("rank2_assoc_field.vbca");
    std::fs::create_dir_all(core_dir.join("base")).unwrap();
    std::fs::write(core_dir.join("mod.vr"), "module core;\npublic module base;\n").unwrap();
    std::fs::write(
        core_dir.join("base/mod.vr"),
        r#"
module core.base;

public type Maybe<T> is None | Some(T);

public type Iterator is protocol {
    type Item;
    fn next(&mut self) -> Maybe<Self.Item>;
};

public type ReduceResult<R> is Continue(R) | Reduced(R);

public type TransducedIter<I: Iterator, B> is {
    source: I,
    transform: async fn<R>(R, I.Item, async fn(R, B) -> ReduceResult<R>) -> ReduceResult<R>,
};
"#,
    )
    .unwrap();
    let mut session = Session::new(CompilerOptions {
        input: core_dir.join("mod.vr"),
        ..Default::default()
    });
    let result = CompilationPipeline::new_core(
        &mut session,
        CoreConfig::new(&core_dir).with_output(&output),
    )
    .compile_core()
    .expect("compile rank2_assoc_field archive");
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    let archive = verum_vbc::archive::read_archive_from_file(&output).unwrap();
    let metadata = verum_compiler::precompile::build_core_metadata_for_archive(
        &archive,
        &core_dir,
        blake3::hash(b"rank2_assoc_field"),
        false,
    )
    .unwrap_or_else(|e| panic!("rank-2 associated-projection field must validate: {e:?}"));
    let encoded = verum_compiler::embedded_stdlib_metadata::encode_metadata(&metadata)
        .unwrap_or_else(|e| panic!("rank-2 associated-projection descriptor must encode: {e:?}"));
    let decoded = verum_compiler::embedded_stdlib_metadata::decode_metadata(&encoded)
        .expect("decode rank-2 associated-projection metadata");
    let td = decoded
        .types
        .get(&Text::from("core.base.TransducedIter"))
        .expect("TransducedIter descriptor");
    let verum_types::core_metadata::TypeDescriptorKind::Record { fields } = &td.kind else {
        panic!("expected record descriptor for TransducedIter");
    };
    let transform_ty = fields
        .iter()
        .find(|f| f.name == "transform")
        .expect("transform field")
        .ty
        .as_str();
    assert!(
        transform_ty.contains("::Item<I>") && !transform_ty.contains("<I as >::Item"),
        "expected descriptor projection `::Item<I>`, got: {transform_ty:?}"
    );

    // Negative control: malformed `<I as >::Item` inside a callable field must
    // still be refused by metadata encoding.
    let mut corrupted = metadata.clone();
    for td in corrupted.types.values_mut() {
        if td.name == "TransducedIter"
            && let verum_types::core_metadata::TypeDescriptorKind::Record { fields } = &mut td.kind
        {
            for field in fields.iter_mut() {
                if field.name == "transform" {
                    field.ty = "async fn<R>(R, <I as >::Item, async fn(R, B) -> ReduceResult<R>) -> ReduceResult<R>".into();
                }
            }
        }
    }
    let err = verum_compiler::embedded_stdlib_metadata::encode_metadata(&corrupted)
        .expect_err("malformed `<I as >::Item` callable field must be refused");
    assert!(err.contains("invalid archive callable type"), "{err}");
}

#[test]
fn imported_types_are_not_republished_under_foreign_consumer_module_keys() {
    use verum_compiler::{CompilationPipeline, CompilerOptions, CoreConfig, Session};
    let dir = tempfile::tempdir().expect("tempdir");
    let core_dir = dir.path().join("core");
    let output = dir.path().join("no_foreign_type_dups.vbca");
    std::fs::create_dir_all(core_dir.join("owner")).unwrap();
    std::fs::create_dir_all(core_dir.join("consumer")).unwrap();
    std::fs::write(
        core_dir.join("mod.vr"),
        "module core;\npublic module owner;\npublic module consumer;\n",
    )
    .unwrap();
    std::fs::write(
        core_dir.join("owner/mod.vr"),
        r#"
module core.owner;
public module widget;
public mount .widget.{Widget};
"#,
    )
    .unwrap();
    std::fs::write(
        core_dir.join("owner/widget.vr"),
        r#"
module core.owner.widget;
public type Widget<T> is {
    public item: T,
};
implement<T> Widget<T> {
    public fn get(&self) -> &T { &self.item }
}
"#,
    )
    .unwrap();
    std::fs::write(
        core_dir.join("consumer/mod.vr"),
        r#"
module core.consumer;
mount core.owner.widget.{Widget};
public fn wrap_int(v: Int) -> Widget<Int> {
    Widget { item: v }
}
"#,
    )
    .unwrap();
    let mut session = Session::new(CompilerOptions {
        input: core_dir.join("mod.vr"),
        ..Default::default()
    });
    let result = CompilationPipeline::new_core(
        &mut session,
        CoreConfig::new(&core_dir).with_output(&output),
    )
    .compile_core()
    .expect("compile no_foreign_type_dups archive");
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    let archive = verum_vbc::archive::read_archive_from_file(&output).unwrap();
    let metadata = verum_compiler::precompile::build_core_metadata_for_archive(
        &archive,
        &core_dir,
        blake3::hash(b"no_foreign_type_dups"),
        false,
    )
    .unwrap_or_else(|e| panic!("build_core_metadata_for_archive failed: {e:?}"));
    assert!(
        metadata.types.contains_key(&Text::from("core.owner.widget.Widget")),
        "declaring submodule key must be published"
    );
    assert!(
        metadata.types.contains_key(&Text::from("core.owner.Widget")),
        "owning directory bundle key must be published"
    );
    assert!(
        !metadata.types.contains_key(&Text::from("core.consumer.Widget")),
        "imported type must not be duplicated under foreign consumer module prefix"
    );
    let encoded = verum_compiler::embedded_stdlib_metadata::encode_metadata(&metadata).expect("encode");
    let decoded = verum_compiler::embedded_stdlib_metadata::decode_metadata(&encoded).expect("decode");
    let ok = consumer_errors(
        &decoded,
        r#"
        mount core.consumer.{wrap_int};
        fn probe() -> Int {
            let w = wrap_int(42);
            *w.get()
        }
        "#,
        false,
    );
    assert!(ok.is_empty(), "consumer using Widget via core.consumer must typecheck cleanly: {ok:?}");
}

#[test]
fn projected_metadata_modules_use_dummy_file_id_and_do_not_collide_with_user_file_zero() {
    use verum_compiler::{CompilationPipeline, CompilerOptions, CoreConfig, Session};
    let dir = tempfile::tempdir().expect("tempdir");
    let core_dir = dir.path().join("core");
    let output = dir.path().join("proj_fileid.vbca");
    std::fs::create_dir_all(core_dir.join("alpha")).unwrap();
    std::fs::create_dir_all(core_dir.join("beta")).unwrap();
    std::fs::write(
        core_dir.join("mod.vr"),
        "module core;\npublic module prelude;\npublic module alpha;\npublic module beta;\n",
    )
    .unwrap();
    std::fs::write(
        core_dir.join("prelude.vr"),
        "module core.prelude;\npublic type Ambient is { public n: Int };\n",
    )
    .unwrap();
    std::fs::write(
        core_dir.join("alpha/mod.vr"),
        "module core.alpha;\npublic type Alpha is { public v: Int };\n",
    )
    .unwrap();
    std::fs::write(
        core_dir.join("beta/mod.vr"),
        "module core.beta;\npublic type Beta is { public w: Int };\n",
    )
    .unwrap();
    let mut bake_session = Session::new(CompilerOptions {
        input: core_dir.join("mod.vr"),
        ..Default::default()
    });
    let baked = CompilationPipeline::new_core(
        &mut bake_session,
        CoreConfig::new(&core_dir).with_output(&output),
    )
    .compile_core()
    .expect("compile proj_fileid archive");
    assert!(baked.errors.is_empty(), "{:?}", baked.errors);
    let archive = verum_vbc::archive::read_archive_from_file(&output).unwrap();
    assert!(archive.is_stdlib() && archive.is_compressed());
    let metadata = verum_compiler::precompile::build_core_metadata_for_archive(
        &archive,
        &core_dir,
        blake3::hash(b"proj_fileid"),
        false,
    )
    .expect("build metadata");

    let registry = verum_modules::ModuleRegistry::new();
    let projected = verum_types::module_projection::project_modules(
        &metadata,
        None,
        |_| registry.allocate_id(),
    )
    .expect("project modules");
    assert!(projected.len() >= 3, "missing projected modules: {}", projected.len());
    for info in &projected {
        assert!(
            info.file_id.is_dummy() && info.ast.file_id.is_dummy(),
            "projected module {} must use FileId::dummy(), not FileId(0)",
            info.path
        );
    }

    // End-to-end check: a user file loaded as FileId(0) must pass protocol
    // coherence cleanly when multiple projected stdlib modules are registered.
    let user_file = dir.path().join("user_main.vr");
    std::fs::write(
        &user_file,
        "mount core.alpha.{Alpha};\nmount core.beta.{Beta};\nfn main() -> Int { let a = Alpha { v: 1 }; let b = Beta { w: 2 }; a.v + b.w }\n",
    )
    .unwrap();
    let mut user_session = Session::new(CompilerOptions {
        input: user_file.clone(),
        ..Default::default()
    });
    let mut pipeline = CompilationPipeline::new(&mut user_session);
    pipeline.set_stdlib_metadata(Arc::new(metadata));
    pipeline
        .run_check_only()
        .expect("check user file against projected stdlib stubs");
    let checked = pipeline.session();
    assert!(!checked.has_errors(), "{:?}", checked.diagnostics());
    assert!(checked.get_source(verum_ast::FileId::new(0)).is_some());
    let modules = checked.module_registry();
    let modules = modules.read();
    for path in ["core.alpha", "core.beta", "core.prelude"] {
        let owner = modules.get_by_path(path).unwrap_or_else(|| panic!("missing {path}"));
        assert!(owner.file_id.is_dummy(), "{path} claimed a real source");
    }
}

#[test]
fn borrowed_templates_are_owned_by_the_protocol_and_preserve_the_bound() {
    let source = r#"
        module core.impl_telescope;
        public type ShowProto is protocol { fn show(&self) -> Int; };
        public type OtherProto is protocol { fn show(&self) -> Int; };
        implement<T: ShowProto> ShowProto for &T {
            fn show(&self) -> Int { (*self).show() }
        }
        implement<T: ShowProto> ShowProto for &mut T {
            fn show(&self) -> Int { (*self).show() }
        }
    "#;
    let root = tempfile::tempdir().unwrap();
    let core = root.path().join("core");
    std::fs::create_dir(&core).unwrap();
    std::fs::write(
        core.join("mod.vr"),
        "module core;\npublic module impl_telescope;\n",
    )
    .unwrap();
    std::fs::write(core.join("impl_telescope.vr"), source).unwrap();
    let mut builder = ArchiveBuilder::new();
    builder
        .add_module(OWNER, &source_module(source), &[])
        .unwrap();
    let metadata = verum_compiler::precompile::build_core_metadata_for_archive(
        &builder.finish(),
        &core,
        blake3::hash(source.as_bytes()),
        false,
    )
    .expect("build source-attested sidecar");
    assert!(
        metadata.blanket_impls.is_empty(),
        "a reference cannot imply conformance for all bare receivers"
    );
    let bytes = verum_types::core_metadata::encode_metadata(&metadata).unwrap();
    let restored = verum_types::core_metadata::decode_metadata(&bytes).unwrap();
    let mut templates = List::new();
    for (index, descriptor) in restored.implementations.iter().enumerate() {
        let Some(source) = &descriptor.source_implementation else {
            continue;
        };
        let Some((slot, mutable, spelling)) = source.borrowed_receiver() else {
            continue;
        };
        assert_eq!(source.origin_module(), OWNER);
        assert_eq!(
            descriptor.protocol.as_str(),
            "core.impl_telescope.ShowProto"
        );
        assert_eq!(descriptor.target_type.as_str(), spelling);
        assert_eq!(spelling, if mutable { "&mut T" } else { "&T" });
        assert_eq!(slot, 0);
        assert!(descriptor.methods.is_empty());
        templates.push((mutable, index));
    }
    templates.sort();
    assert_eq!(templates.len(), 2);
    assert!(!templates[0].0 && templates[1].0);
    TypeChecker::validate_source_implementation_metadata(Arc::new(restored.clone())).unwrap();

    let client = r#"
        mount core.impl_telescope.{ShowProto};
        type Marker is { raw: Int };
        fn render<T: ShowProto>(value: T) -> Int { value.show() }
        fn verify(value: Marker) -> Int { render<&Marker>(&value) }
    "#;
    let valid = format!(
        "{client} implement ShowProto for Marker {{ fn show(&self) -> Int {{ self.raw }} }}"
    );
    for eager in [false, true] {
        let errors = consumer_errors(&restored, &valid, eager);
        assert!(errors.is_empty(), "eager={eager}: {errors:?}");
        let errors = consumer_errors(&restored, client, eager);
        assert!(
            errors
                .iter()
                .any(|e| e.contains("E405") || e.contains("cannot establish call requirement")),
            "eager={eager}: {errors:?}"
        );
    }
    for mutation in ["mutability", "protocol", "method", "bound"] {
        let mut bad = restored.clone();
        let altered = &mut bad.implementations[templates[0].1];
        match mutation {
            "mutability" => altered.target_type = "&mut T".into(),
            "protocol" => altered.protocol = "core.impl_telescope.OtherProto".into(),
            "method" => altered.methods.push("show".into()),
            "bound" => altered.where_clause.push("T: OtherProto".into()),
            _ => unreachable!(),
        }
        assert!(
            TypeChecker::validate_source_implementation_metadata(Arc::new(bad)).is_err(),
            "accepted forged {mutation}"
        );
    }
}
