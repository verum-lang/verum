//! A current sidecar must not turn absent archive call obligations into none.
use verum_ast::Module;
use verum_common::{List, Shared, Text};
use verum_compiler::archive_metadata::archive_to_core_metadata;
use verum_fast_parser::Parser;
use verum_types::{TypeChecker, core_metadata::CoreMetadata};
use verum_vbc::{
    VbcModule,
    archive::{ArchiveBuilder, read_archive, write_archive},
    codegen::{CodegenConfig, VbcCodegen},
};

const OWNER: &str = "archive.equalities";
const SOURCE: &str = r#"
    module archive.equalities;
    public type Outcome<T> is Idle | Selected(T);
    public type Family is protocol { type Item; };
    public fn choose<T>(item:T)->Int where T=Outcome<Int> { 0 }
    public fn projected<F:Family>(item:F)->Int where F.Item=Int { 0 }
"#;

fn parse(source: &str) -> Module {
    Parser::new(source).parse_module().expect("source grammar")
}

fn errors(checker: &mut TypeChecker, source: &str) -> List<Text> {
    let ast = parse(source);
    let mut failures = checker.prepare_module_declarations(&ast);
    for item in &ast.items {
        if let Err(error) = checker.check_item(item) {
            failures.push(error);
        }
    }
    failures.extend(checker.take_deferred_errors());
    failures
        .iter()
        .chain(checker.diagnostic_sources())
        .map(|error| {
            let diagnostic = error.to_diagnostic();
            format!("{} {error:?}", diagnostic.code().unwrap_or("unclassified")).into()
        })
        .collect()
}

fn produce(source: &str, interface: bool) -> VbcModule {
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path(OWNER);
    let failures = errors(&mut checker, source);
    assert!(failures.is_empty(), "source checking: {failures:#?}");
    let ast = parse(source);
    let mut producer = VbcCodegen::with_config(CodegenConfig::new(OWNER));
    if interface {
        producer.collect_declaration_interface(&[&ast])
    } else {
        producer.compile_module(&ast)
    }
    .expect("ordinary source producer")
}

fn publish(module: &VbcModule) -> Result<CoreMetadata, Text> {
    let mut builder = ArchiveBuilder::new();
    builder
        .add_module(OWNER, module, &[])
        .map_err(|error| Text::from(error.to_string()))?;
    let mut bytes = List::new();
    write_archive(&builder.finish(), &mut bytes).map_err(|error| Text::from(error.to_string()))?;
    let archive = read_archive(std::io::Cursor::new(bytes.as_slice()))
        .map_err(|error| Text::from(error.to_string()))?;
    let metadata = archive_to_core_metadata(&archive)?;
    verum_types::core_metadata::decode_metadata(&verum_types::core_metadata::encode_metadata(
        &metadata,
    )?)
}

#[test]
fn generic_callables_publish_their_selected_input_and_preserve_its_storage() {
    use verum_ast::ItemKind;
    use verum_ast::source_signature::{checked_callable_results,set_checked_callable_results};
    use verum_ast::ty::{CallableResultCondition,CallableResultInput};
    let source = r#"
        module archive.equalities;
        public fn wrap<X,A>(tag:X, f:fn(Int)->A)->fn(Int)->A { move |n:Int|->A {f(n)} }
        public fn relay<X,A>(tag:X, f:fn(Int)->A)->fn(Int)->A {wrap(tag, f)}
    "#;
    let mut ast = parse(source);
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path(OWNER);
    let failures = errors(&mut checker, source);
    assert!(failures.is_empty(),"{failures:#?}");
    let unchecked = VbcCodegen::with_config(CodegenConfig::new(OWNER))
        .collect_declaration_interface(&[&ast]).unwrap();
    assert!(publish(&unchecked).unwrap_err().contains("callable-result"));
    checker.commit_resolved_call_targets(&mut ast);
    let condition=CallableResultCondition{parameter:1,source:Some(CallableResultInput{input:1,fields:List::new()})};
    for item in &ast.items {
        if let ItemKind::Function(f) = &item.kind {
            assert_eq!(checked_callable_results(f),Some(std::slice::from_ref(&condition)),"{}",f.name.name);
            let mut invalid=verum_ast::source_signature::capture_source_signature(f,false).unwrap();
            let mut missing=condition.clone();
            missing.source.as_mut().unwrap().input=3;
            set_checked_callable_results(&mut invalid,&[missing]);
            assert!(verum_ast::source_signature::validate_published_source_signature(&invalid,false).is_err());
        }
    }
    for interface in [true,false] {
        let mut producer=VbcCodegen::with_config(CodegenConfig::new(OWNER));
        let module=if interface {producer.collect_declaration_interface(&[&ast])} else {producer.compile_module(&ast)}.unwrap();
        for mut wire in [verum_vbc::serialize::serialize_module(&module).unwrap(),verum_vbc::serialize::serialize_archive_member(&module).unwrap()] {
            verum_vbc::deserialize::deserialize_module(&wire).expect("current checked wire");
            let old=verum_vbc::format::SOURCE_CALLABLE_RESULTS_VERSION-1;
            wire[6..8].copy_from_slice(&old.to_le_bytes());
            assert!(verum_vbc::deserialize::deserialize_module(&wire).unwrap_err().to_string().contains("callable-result"));
        }
        let metadata=publish(&module).expect("checked sidecar from independently reopened archive");
        for eager in [false,true] {
            for name in ["wrap","relay"] {
                let good=format!("mount archive.equalities.{name};
                    fn read()->Int {{ let outside=73; let copied=&outside;
                        let f:fn(Int)->&Int=move |n:Int|->&Int {{copied}};
                        let kept={name}(19, f); *kept(0) }}");
                let diagnostics=consumer_errors(&metadata,&good,eager);
                assert!(diagnostics.is_empty(),"{name}, eager={eager}: {diagnostics:?}");
                let bad=format!("mount archive.equalities.{name};
                    type Meter is {{n:Int}}; implement Meter {{fn get(&self, x:Int)->&Int {{&self.n}} }}
                    fn escape()->&Int {{ let meter=Meter{{n:9}}; let kept={name}(19, meter.get); kept(0) }}");
                let diagnostics=consumer_errors(&metadata,&bad,eager);
                assert!(diagnostics.iter().any(|e|e.starts_with("E312 ")),
                    "{name}, eager={eager}: {diagnostics:?}");
                let opaque=format!("mount archive.equalities.{name};
                    fn inspect(read:fn(Int)->&Int)->Int {{ let wrapped={name}(19, read); 7 }}");
                let diagnostics=consumer_errors(&metadata,&opaque,eager);
                assert!(diagnostics.iter().any(|e|e.starts_with("E312 ") && e.contains("captured storage")),
                    "{name}, eager={eager}: {diagnostics:?}");
            }
        }
    }
}

#[test]
fn generic_receivers_publish_only_the_conditions_from_a_checked_body() {
    use verum_ast::ItemKind;
    use verum_ast::source_signature::checked_receiver_results;
    let source = r#"
        module archive.equalities;
        public type Duplicate is protocol { fn duplicate(&self)->Self; };
        public fn make<T:Duplicate>(item:T)->async fn()->T { move || -> T {item.duplicate()} }
        public fn identity<T:Duplicate>(item:T)->T {item}
    "#;
    let mut ast = parse(source);
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path(OWNER);
    let failures = errors(&mut checker, source);
    assert!(failures.is_empty(), "{failures:?}");
    let unchecked = VbcCodegen::with_config(CodegenConfig::new(OWNER))
        .collect_declaration_interface(&[&ast])
        .expect("unelaborated declarations");
    let mut old = verum_vbc::serialize::serialize_module(&unchecked).unwrap();
    let previous = verum_vbc::format::SOURCE_RECEIVER_RESULTS_VERSION - 1;
    old[6..8].copy_from_slice(&previous.to_le_bytes());
    let legacy = verum_vbc::deserialize::deserialize_module(&old)
        .expect("an earlier executable without a receiver-result marker remains readable");
    assert_eq!(legacy.header.version_minor, previous);
    for declarations in [&unchecked, &legacy] {
        assert!(
            publish(declarations)
                .unwrap_err()
                .contains("receiver-result"),
            "an unverified generic header must not publish as unconditional"
        );
    }
    checker.commit_resolved_call_targets(&mut ast);
    for item in &ast.items {
        if let ItemKind::Function(function) = &item.kind {
            assert!(checked_receiver_results(function).is_some());
        }
    }
    for interface in [true, false] {
        let mut producer = VbcCodegen::with_config(CodegenConfig::new(OWNER));
        let module = if interface {
            producer.collect_declaration_interface(&[&ast])
        } else {
            producer.compile_module(&ast)
        }
        .expect("checked declaration producer");
        for mut wire in [
            verum_vbc::serialize::serialize_module(&module).unwrap(),
            verum_vbc::serialize::serialize_archive_member(&module).unwrap(),
        ] {
            verum_vbc::deserialize::deserialize_module(&wire).expect("checked wire");
            wire[6..8].copy_from_slice(&previous.to_le_bytes());
            let error = verum_vbc::deserialize::deserialize_module(&wire)
                .unwrap_err()
                .to_string();
            assert!(
                error.contains("receiver-result") && error.contains("rebuild"),
                "{error}"
            );
        }
        let metadata = publish(&module).expect("validated archive and sidecar");
        let factory = metadata
            .functions
            .get(&format!("{OWNER}.make").into())
            .and_then(|descriptor| descriptor.source_signature.as_ref())
            .unwrap();
        let selected = checked_receiver_results(factory).expect("checked factory");
        assert_eq!(selected.len(), 1);
        assert_eq!(selected[0].parameter, 0);
        assert_eq!(
            selected[0].protocol.as_str(),
            "archive.equalities.Duplicate"
        );
        assert_eq!(selected[0].method.as_str(), "duplicate");
        let identity = metadata
            .functions
            .get(&format!("{OWNER}.identity").into())
            .and_then(|descriptor| descriptor.source_signature.as_ref())
            .unwrap();
        assert_eq!(checked_receiver_results(identity), Some([].as_slice()));
        for eager in [false, true] {
            for (field, allowed) in [("self.link", true), ("&self.value", false)] {
                let client = format!("mount archive.equalities.{{Duplicate,make}};
                    type Payload is {{ link:&Int, value:Int }};
                    implement Duplicate for Payload {{fn duplicate(&self)->Self {{
                        Payload {{link:{field}, value:self.value}}
                    }} }}
                    fn build(input:&Int)->async fn()->Payload {{
                        make(Payload {{link:input, value:41}})
                    }}");
                let diagnostics = consumer_errors(&metadata, &client, eager);
                if allowed {
                    assert!(diagnostics.is_empty(), "interface={interface} eager={eager}: {diagnostics:?}");
                } else {
                    assert!(diagnostics.iter().any(|d| d.contains("E312") && d.contains("duplicate")),
                        "interface={interface} eager={eager}: {diagnostics:?}");
                }
            }
        }
    }
}

#[test]
fn a_factory_checks_duplicate_on_the_owned_input_of_its_returned_function() {
    let source = r#"
        module archive.equalities;
        public type Duplicate is protocol { fn duplicate(&self)->Self; };
        public fn duplicate_pair<A:Duplicate>()->async fn(A)->(A,A) {
            |item:A| -> (A,A) {(item.duplicate(),item)}
        }
        public fn relay<B:Duplicate>()->async fn(B)->(B,B) { duplicate_pair<B>() }
        public fn make<T:Duplicate>()->async fn(T)->(T,T) { relay<T>() }
    "#;
    let mut ast = parse(source);
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path(OWNER);
    let failures = errors(&mut checker, source);
    assert!(failures.is_empty(), "{failures:?}");
    let unchecked = VbcCodegen::with_config(CodegenConfig::new(OWNER))
        .collect_declaration_interface(&[&ast])
        .unwrap();
    assert!(publish(&unchecked).unwrap_err().contains("receiver-result"));
    checker.commit_resolved_call_targets(&mut ast);
    for interface in [true, false] {
        let mut codegen = VbcCodegen::with_config(CodegenConfig::new(OWNER));
        let module = if interface {
            codegen.collect_declaration_interface(&[&ast])
        } else {
            codegen.compile_module(&ast)
        }
        .expect("checked computation");
        let metadata = publish(&module).expect("validated archive and sidecar");
        for factory in ["duplicate_pair", "relay", "make"] {
            let signature = metadata
                .functions
                .get(&format!("{OWNER}.{factory}").into())
                .and_then(|item| item.source_signature.as_ref())
                .unwrap();
            let conditions =
                verum_ast::source_signature::checked_receiver_results(signature).unwrap();
            assert_eq!(conditions.len(), 1, "{factory}");
            assert_eq!(conditions[0].parameter, 0);
            assert_eq!(conditions[0].method.as_str(), "duplicate");
            assert_eq!(
                conditions[0].protocol.as_str(),
                "archive.equalities.Duplicate"
            );
        }
        for eager in [false, true] {
            for (field, allowed) in [("self.link", true), ("&self.value", false)] {
                let client = format!(
                    "mount archive.equalities.{{Duplicate,make}};
                    type Payload is {{ link:&Int, value:Int }};
                    implement Duplicate for Payload {{fn duplicate(&self)->Self {{
                        Payload {{link:{field}, value:self.value}}
                    }} }}
                    fn build()->async fn(Payload)->(Payload,Payload) {{ make<Payload>() }}"
                );
                let errors = consumer_errors(&metadata, &client, eager);
                if allowed {
                    assert!(
                        errors.is_empty(),
                        "interface={interface} eager={eager}: {errors:?}"
                    );
                } else {
                    assert!(
                        errors
                            .iter()
                            .any(|e| e.contains("E312") && e.contains("duplicate")),
                        "interface={interface} eager={eager}: {errors:?}"
                    );
                }
            }
        }
    }
}

#[test]
fn a_composed_transition_requires_each_component_in_the_reopened_archive() {
    use verum_ast::source_signature::checked_callable_results;

    let source = r#"
        module archive.equalities;
        public fn wrap<A,B>(choose:async fn(Int)->async fn(Int)->(A,B))->async fn(Int)->(A,B) {
            move |input:Int| -> (A,B) {
                let (first,second)=(input,2);
                let actual:async fn(Int)->(A,B)=choose(first);
                actual(second)
            }
        }
        public fn relay<X,Y>(f:async fn(Int)->async fn(Int)->(X,Y))->async fn(Int)->(X,Y) { wrap(f) }
    "#;
    let mut ast = parse(source);
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path(OWNER);
    let errors_at_source = errors(&mut checker, source);
    assert!(errors_at_source.is_empty(), "{errors_at_source:?}");
    checker.commit_resolved_call_targets(&mut ast);
    for interface in [true, false] {
        let mut codegen = VbcCodegen::with_config(CodegenConfig::new(OWNER));
        let module = if interface {
            codegen.collect_declaration_interface(&[&ast])
        } else {
            codegen.compile_module(&ast)
        }
        .expect("a checked transition");
        let metadata = publish(&module).expect("a validated independent archive");
        for factory in ["wrap", "relay"] {
            let signature = metadata
                .functions
                .get(&format!("{OWNER}.{factory}").into())
                .and_then(|item| item.source_signature.as_ref())
                .unwrap();
            let conditions = checked_callable_results(signature).unwrap();
            assert_eq!(
                conditions
                    .iter()
                    .map(|condition| condition.parameter)
                    .collect::<List<_>>()
                    .as_slice(),
                &[0, 1]
            );
            assert!(
                conditions
                    .iter()
                    .all(|condition| condition.source.is_none())
            );
            for eager in [false, true] {
                for (left, right, allowed) in [
                    ("Int", "Int", true),
                    ("&Int", "Int", false),
                    ("Int", "&Int", false),
                ] {
                    let client = format!("mount archive.equalities.{factory};
                        fn caller(op:async fn(Int)->async fn(Int)->({left},{right}))
                            ->async fn(Int)->({left},{right}) {{{factory}(op)}}");
                    let diagnostics = consumer_errors(&metadata, &client, eager);
                    if allowed {
                        assert!(
                            diagnostics.is_empty(),
                            "{factory}, eager={eager}: {diagnostics:?}"
                        );
                    } else {
                        assert!(
                            diagnostics
                                .iter()
                                .any(|e| e.contains("E312") && e.contains("captured storage")),
                            "{factory}, eager={eager}: {diagnostics:?}"
                        );
                    }
                }
            }
        }
    }
}

fn consumer_errors(metadata: &CoreMetadata, source: &str, eager: bool) -> List<Text> {
    let metadata = Shared::new(metadata.clone()).into_arc();
    let mut checker = if eager {
        TypeChecker::with_minimal_context()
    } else {
        TypeChecker::new_with_core(metadata.clone())
    };
    checker.register_primitives();
    let mut registry = verum_modules::ModuleRegistry::new();
    registry.register(verum_modules::ModuleInfo::new(
        verum_modules::ModuleId::new(0),
        verum_modules::ModulePath::from_str(OWNER),
        parse(""),
        verum_ast::FileId::new(0),
        Text::new(),
    ));
    checker.set_module_registry_direct(registry);
    // Install dependencies before eager admission captures their revision.
    if eager {
        checker.load_core_eager(metadata);
    }
    checker.set_current_module_path("archive.client");
    let module = parse(source);
    checker.register_stdlib_types_for_module(&module);
    errors(&mut checker, source)
}

#[test]
fn actual_archive_and_sidecar_keep_generic_and_projected_call_obligations() {
    for interface in [false, true] {
        let module = produce(SOURCE, interface);
        for function in &module.functions {
            assert!(function.source_signature.is_some());
            assert!(function.declaration_identity.is_some());
        }
        let metadata = publish(&module).expect("complete source declarations");
        for eager in [false, true] {
            for source in [
                "mount archive.equalities.{Outcome,choose}; fn run()->Int { choose(Outcome.Selected(37)) }",
                "mount archive.equalities.{Family,projected}; type Number is (); implement Family for Number {type Item=Int;} fn run(value:Number)->Int { projected(value) }",
            ] {
                let failures = consumer_errors(&metadata, source, eager);
                assert!(
                    failures.is_empty(),
                    "interface={interface} eager={eager}: {failures:#?}"
                );
            }
            for source in [
                "mount archive.equalities.{choose}; fn run()->Int { choose(true) }",
                "mount archive.equalities.{Family,projected}; type Flag is (); implement Family for Flag {type Item=Bool;} fn run(value:Flag)->Int { projected(value) }",
            ] {
                let failures = consumer_errors(&metadata, source, eager);
                assert!(
                    failures
                        .iter()
                        .any(|error| error.contains("equality") || error.contains("Mismatch")),
                    "interface={interface} eager={eager}: {failures:#?}"
                );
            }
        }
    }
}

#[test]
fn partial_or_absent_source_authority_cannot_be_stamped_as_current_metadata() {
    let original = produce(SOURCE, false);
    for missing in 0..3 {
        let mut module = original.clone();
        let function = module
            .functions
            .iter_mut()
            .find(|function| {
                function
                    .source_signature
                    .as_ref()
                    .is_some_and(|source| source.name.name == "choose")
            })
            .unwrap();
        if missing != 1 {
            function.source_signature = None;
        }
        if missing != 0 {
            function.declaration_identity = None;
        }
        let error = publish(&module).unwrap_err();
        assert!(
            error.contains("source signature") || error.contains("declaration identity"),
            "{error}"
        );
    }
}

#[test]
fn abi_flags_and_intrinsic_spelling_cannot_authorize_an_erased_source_header() {
    let original = produce(SOURCE, false);
    let operation = verum_vbc::intrinsics::registry::INTRINSIC_REGISTRY
        .lookup("SIZE_OF")
        .expect("actual registry operation");
    for intrinsic in [false, true] {
        let mut module = original.clone();
        let intrinsic_name = module.intern_string(operation.name);
        let function = module
            .functions
            .iter_mut()
            .find(|function| {
                function
                    .source_signature
                    .as_ref()
                    .is_some_and(|source| source.name.name == "choose")
            })
            .unwrap();
        function.source_signature = None;
        function.declaration_identity = None;
        // Keep the actual emitted-body/owned-parameter/source-definition
        // evidence consistent. It cannot reconstruct a missing call header.
        if intrinsic {
            function.intrinsic_name = Some(intrinsic_name);
        }
        let error = publish(&module).unwrap_err();
        assert!(
            error.contains("declaration-owned source signature") && error.contains("rebuild"),
            "{error}"
        );
    }
}

#[test]
fn generated_closure_bodies_remain_executable_entries_without_source_exports() {
    let module = produce(
        r#"
        module archive.equalities;
        public const ANSWER:Int=42;
        public type Token is {public value:Int};
        public fn make()->Token {Token {value:42}}
        public fn run()->Int {let callback:fn(Int)->Int=|value:Int| value+1; callback(41)}
    "#,
        false,
    );
    let closure = module
        .functions
        .iter()
        .find(|function| function.closure_capture_count.is_some())
        .expect("actual closure producer");
    assert!(closure.source_signature.is_none() && closure.declaration_identity.is_none());
    assert!(!closure.params.is_empty());
    let closure_name = module.get_string(closure.name).unwrap();
    let metadata = publish(&module).unwrap();
    assert!(
        metadata
            .functions
            .values()
            .all(|function| function.name.as_str() != closure_name)
    );
    assert!(
        metadata
            .functions
            .get(&Text::from("archive.equalities.ANSWER"))
            .expect("declared constant key")
            .is_const
    );
    assert!(
        metadata
            .types
            .get(&Text::from("archive.equalities.Token"))
            .unwrap()
            .source_declaration
            .is_some()
    );
    for eager in [false, true] {
        let failures = consumer_errors(
            &metadata,
            "mount archive.equalities.{ANSWER,Token}; fn read()->Int {ANSWER} fn build()->Token {Token {value:42}}",
            eager,
        );
        assert!(failures.is_empty(), "eager={eager}: {failures:#?}");
    }
    let mut missing_role = module.clone();
    missing_role
        .functions
        .iter_mut()
        .find(|function| function.id == closure.id)
        .unwrap()
        .closure_capture_count = None;
    assert!(
        publish(&missing_role)
            .unwrap_err()
            .contains("declaration-owned source signature")
    );
    // Publication does not mutate or discard the implementation body.
    assert!(
        module
            .functions
            .iter()
            .any(|function| function.id == closure.id && function.bytecode_length > 0)
    );
}

#[test]
fn non_declaration_roles_never_publish_an_unconstrained_callable() {
    let mut module = produce(SOURCE, false);
    let function = module
        .functions
        .iter_mut()
        .find(|function| {
            function
                .source_signature
                .as_ref()
                .is_some_and(|source| source.name.name == "choose")
        })
        .unwrap();
    function.source_signature = None;
    function.declaration_identity = None;
    function.is_const = true;
    assert!(
        publish(&module)
            .unwrap_err()
            .contains("declaration-owned source signature")
    );
}
