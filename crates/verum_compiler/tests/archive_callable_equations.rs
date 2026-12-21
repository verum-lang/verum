//! A current sidecar must not turn absent archive call obligations into none.
#[path = "fixtures/pure_assignment_contracts.rs"]
mod pure_assignment_contracts;
#[path = "fixtures/dependent_tuple_inputs.rs"]
mod dependent_tuple_inputs;
#[path = "fixtures/declared_index_functions.rs"]
mod declared_indices;
#[path = "fixtures/captured_callback_results.rs"]
mod captured_callback_results;
#[path = "fixtures/nested_callback_results.rs"]
mod nested_callback_results;
#[path = "fixtures/delegated_receiver_results.rs"]
mod delegated_receiver_results;
#[path = "fixtures/consumed_static_factory.rs"]
mod consumed_static_factory;
#[path = "fixtures/retained_cursor_items.rs"]
mod retained_cursor_items;
#[path = "fixtures/projected_field_storage.rs"]
mod projected_field_storage;
#[path = "fixtures/nominal_prefix_defaults.rs"]
mod nominal_prefix_defaults;
#[path = "fixtures/archived_scalar_protocols.rs"]
mod archived_scalar_protocols;
#[path = "fixtures/method_callback_projections.rs"]
mod method_callback_projections;
#[path = "fixtures/reborrowed_field_calls.rs"]
mod reborrowed_field_calls;
#[path = "fixtures/shared_receiver_results.rs"]
mod shared_receiver_results;
#[path = "fixtures/indexed_mapper_origins.rs"]
mod indexed_mapper_origins;
#[path = "fixtures/accumulator_mutators.rs"]
mod accumulator_mutators;
#[path = "fixtures/borrowed_input_results.rs"]
mod borrowed_input_results;
#[path = "fixtures/projected_tuple_accumulators.rs"]
mod projected_tuple_accumulators;
#[path = "fixtures/retained_callback_results.rs"]
mod retained_callback_results;
#[path = "fixtures/awaited_parameter_results.rs"]
mod awaited_parameter_results;
#[path = "fixtures/implementation_receiver_applications.rs"]
mod implementation_receiver_applications;
#[path = "fixtures/borrowed_slot_applications.rs"]
mod borrowed_slot_applications;
#[path = "fixtures/scoped_poll_results.rs"]
mod scoped_poll_results;
#[path = "fixtures/static_parameter_results.rs"]
mod static_parameter_results;
#[path = "fixtures/implementation_parameter_results.rs"]
mod implementation_parameter_results;

#[path = "fixtures/archive_synchrony.rs"]
mod archive_synchrony;
#[path = "fixtures/archive_never_synchrony.rs"]
mod archive_never_synchrony;
#[path = "fixtures/archive_text_synchrony.rs"]
mod archive_text_synchrony;
#[path = "fixtures/archive_slice_synchrony.rs"]
mod archive_slice_synchrony;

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
    let mut ast = parse(source);
    checker.commit_resolved_call_targets(&mut ast);
    let mut producer = VbcCodegen::with_config(CodegenConfig::new(OWNER));
    if interface {
        producer.collect_declaration_interface(&[&ast])
    } else {
        producer.compile_module(&ast)
    }
    .expect("ordinary source producer")
}

fn publish(module: &VbcModule) -> Result<CoreMetadata, Text> {
    publish_in(OWNER, module)
}

fn publish_in(owner: &str, module: &VbcModule) -> Result<CoreMetadata, Text> {
    let mut builder = ArchiveBuilder::new();
    builder
        .add_module(owner, module, &[])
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
        fn split_value<T:Duplicate>(item:T)->(T,T) { let other=item.duplicate(); (item,other) }
        public fn deferred<T:Duplicate>()->async fn(T)->(T,T) { move |item:T| split_value<T>(item) }
        public type Wrapped<A> is { run: async fn(A)->(A,A) };
        fn store<A>(run: async fn(A)->(A,A))->Wrapped<A> { Wrapped { run } }
        public fn wrapped<T:Duplicate>()->Wrapped<T> { store<T>(make<T>()) }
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
        for factory in ["duplicate_pair", "relay", "make", "wrapped", "deferred"] {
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
                let provider = format!(
                    "mount archive.equalities.{{Duplicate,make,Wrapped,wrapped,deferred}};
                    type Payload is {{ link:&Int, value:Int }};
                    implement Duplicate for Payload {{fn duplicate(&self)->Self {{
                        Payload {{link:{field}, value:self.value}}
                    }} }}
                    "
                );
                for caller in [
                    "fn build()->async fn(Payload)->(Payload,Payload) { make<Payload>() }",
                    "fn build()->Wrapped<Payload> { wrapped<Payload>() }",
                    "fn build()->async fn(Payload)->(Payload,Payload) { deferred<Payload>() }",
                ] {
                    let errors = consumer_errors(&metadata, &format!("{provider}{caller}"), eager);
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
}

#[test]
fn a_reordered_callback_product_keeps_its_source_and_both_lifetime_requirements() {
    use verum_ast::source_signature::checked_callable_results;

    let source = r#"
        module archive.equalities;
        public fn reorder<L,R>(next:async fn(Int)->(L,R))->async fn(Int)->((Int,R),L) {
            move |seed:Int| -> ((Int,R),L) {
                let (left,right)=next(seed);
                ((17,right),left)
            }
        }
    "#;
    let mut ast = parse(source);
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path(OWNER);
    let diagnostics = errors(&mut checker, source);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    checker.commit_resolved_call_targets(&mut ast);
    for interface in [true, false] {
        let mut producer = VbcCodegen::with_config(CodegenConfig::new(OWNER));
        let module = if interface {
            producer.collect_declaration_interface(&[&ast])
        } else {
            producer.compile_module(&ast)
        }.unwrap();
        let metadata = publish(&module).unwrap();
        let signature = metadata.functions.get(&format!("{OWNER}.reorder").into())
            .and_then(|item| item.source_signature.as_ref()).unwrap();
        let conditions = checked_callable_results(signature).unwrap();
        assert_eq!(conditions.iter().map(|c| c.parameter).collect::<List<_>>().as_slice(), &[0, 1]);
        assert!(conditions.iter().all(|c| c.source.as_ref().is_some_and(|s| s.input == 0 && s.fields.is_empty())));
        for eager in [false, true] {
            for (left, right, allowed) in [("Int", "Int", true), ("Int", "&Int", false), ("&Int", "Int", false)] {
                let client = format!("mount archive.equalities.reorder;
                    fn read(f:async fn(Int)->({left},{right})) ->async fn(Int)->((Int,{right}),{left}) {{reorder(f)}}");
                let errors = consumer_errors(&metadata, &client, eager);
                if allowed {
                    assert!(errors.is_empty(), "interface={interface} eager={eager}: {errors:?}");
                } else {
                    assert!(errors.iter().any(|e| e.starts_with("E312") && e.contains("captured storage")),
                        "interface={interface} eager={eager}: {errors:?}");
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

// A producer's codegen table predates the final wire ID assignment. Link
// independent clients through the archive loader and its declaration-based
// relocation instead of borrowing the producer's transient function IDs.
fn import_program(output: &mut VbcCodegen, consumer: &Module, decoded: &VbcModule) {
    let mut builder = ArchiveBuilder::new();
    builder.add_module(OWNER, decoded, &[]).unwrap();
    let archive = builder.finish();
    let (bodies, _) = verum_compiler::archive_ctx_loader::ArchiveCtxCache::new(&archive)
        .apply_lazy_with_types(output, consumer, &[])
        .expect("consumer imports the serialized provider");
    assert_eq!(bodies, 1, "provider must contribute executable bodies");
    output.check_source_declaration_error().unwrap();
}

fn execute_imported_program(
    source: &str,
    metadata: &CoreMetadata,
    decoded: &VbcModule,
) {
    let mut consumer = parse(source);
    let mut checker = TypeChecker::new_with_core(Shared::new(metadata.clone()).into_arc());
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
    checker.set_current_module_path("archive.client");
    checker.register_stdlib_types_for_module(&consumer);
    let failed = errors(&mut checker, source);
    assert!(
        failed.is_empty() && checker.diagnostics().iter().all(|d| !d.is_error()),
        "{failed:?} {:?}",
        checker.diagnostics()
    );
    checker.commit_resolved_call_targets(&mut consumer);
    let mut output = VbcCodegen::with_config(CodegenConfig::new("archive.client"));
    import_program(&mut output, &consumer, decoded);
    output.collect_unit_declarations(&[&consumer]).unwrap();
    output
        .compile_unit_items(&[&consumer], verum_vbc::codegen::ItemFailurePolicy::Strict)
        .unwrap();
    let linked = output.finalize_module_from_state().unwrap();
    let program = verum_vbc::serialize::serialize_module(&linked).unwrap();
    let restored = verum_vbc::deserialize::deserialize_module_validated(&program).unwrap();
    for image in [linked, restored] {
        let entry = image.find_function_by_name("archive.client.main").unwrap();
        let mut vm = verum_vbc::interpreter::Interpreter::try_new_validated(image.into()).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
    }
}

fn consumer_errors(metadata: &CoreMetadata, source: &str, eager: bool) -> List<Text> {
    consumer_errors_in(OWNER, metadata, source, eager)
}

fn consumer_errors_in(owner: &str, metadata: &CoreMetadata, source: &str, eager: bool) -> List<Text> {
    consumer_errors_with(owner, metadata, source, eager, TypeChecker::register_primitives)
}

fn consumer_errors_with(
    owner: &str,
    metadata: &CoreMetadata,
    source: &str,
    eager: bool,
    register: fn(&mut TypeChecker),
) -> List<Text> {
    let metadata = Shared::new(metadata.clone()).into_arc();
    let mut checker = if eager {
        TypeChecker::with_minimal_context()
    } else {
        TypeChecker::new_with_core(metadata.clone())
    };
    register(&mut checker);
    let mut registry = verum_modules::ModuleRegistry::new();
    registry.register(verum_modules::ModuleInfo::new(
        verum_modules::ModuleId::new(0),
        verum_modules::ModulePath::from_str(owner),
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
    let mut failures = errors(&mut checker, source);
    for diagnostic in checker.diagnostics().iter().filter(|diagnostic| diagnostic.is_error()) {
        failures.push(format!("{} {}", diagnostic.code().unwrap_or("unclassified"), diagnostic.message()).into());
    }
    failures
}

#[test]
fn borrowed_mapper_arguments_survive_independent_publication_and_forwarding() {
    use verum_ast::ItemKind;
    use verum_ast::source_signature::{
        BorrowedCallbackResult, checked_borrowed_callback_results,
        set_checked_borrowed_callback_results, validate_published_source_signature,
    };
    let source = r#"
        module archive.equalities;
        public fn apply<X,R,F:fn(&X)->R>(item:X, map:F)->R { map(&item) }
        public fn forward<X,R,F:fn(&X)->R>(map:F, item:X)->R { apply(item, map) }
    "#;
    let mut ast = parse(source);
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path(OWNER);
    let failures = errors(&mut checker, source);
    assert!(failures.is_empty(), "{failures:?}");
    let unchecked = VbcCodegen::with_config(CodegenConfig::new(OWNER))
        .collect_declaration_interface(&[&ast]).unwrap();
    assert!(publish(&unchecked).is_err());
    checker.commit_resolved_call_targets(&mut ast);
    for item in &ast.items {
        let ItemKind::Function(function) = &item.kind else { continue; };
        let slot = if function.name.as_str() == "apply" { 1 } else { 0 };
        let expected = BorrowedCallbackResult { result_parameter: 1, callback: slot, argument: 0 };
        assert_eq!(checked_borrowed_callback_results(function), Some(std::slice::from_ref(&expected)));
        let mut malformed = function.clone();
        set_checked_borrowed_callback_results(&mut malformed, &[BorrowedCallbackResult { argument: 1, ..expected }]);
        assert!(validate_published_source_signature(&malformed, false).is_err());
    }
    for interface in [true, false] {
        let mut producer = VbcCodegen::with_config(CodegenConfig::new(OWNER));
        let module = if interface {
            producer.collect_declaration_interface(&[&ast])
        } else {
            producer.compile_module(&ast)
        }.unwrap();
        for mut bytes in [verum_vbc::serialize::serialize_module(&module).unwrap(),
            verum_vbc::serialize::serialize_archive_member(&module).unwrap()] {
            verum_vbc::deserialize::deserialize_module(&bytes).unwrap();
            let old = verum_vbc::format::SOURCE_BORROWED_CALLBACK_RESULTS_VERSION - 1;
            bytes[6..8].copy_from_slice(&old.to_le_bytes());
            assert!(verum_vbc::deserialize::deserialize_module(&bytes).unwrap_err().to_string().contains("borrowed callback input"));
        }
        let metadata = publish(&module).expect("reopen the archive and decode its checked sidecar");
        for eager in [false, true] {
            for name in ["apply", "forward"] {
                for (mapper, legal) in [("prior", true), ("project", false)] {
                    let arguments = if name == "apply" { format!("input,{mapper}") } else { format!("{mapper},input") };
                    let client = format!("mount archive.equalities.{name};
                        type Input is {{ value:Int, prior:&Int }};
                        fn prior(input:&Input)->&Int {{input.prior}}
                        fn project(input:&Input)->&Int {{&input.value}}
                        fn use_it(external:&Int)->&Int {{let input=Input{{value:42,prior:external}}; {name}({arguments})}}");
                    let diagnostics = consumer_errors(&metadata, &client, eager);
                    if legal {
                        assert!(diagnostics.is_empty(), "{name}, eager={eager}: {diagnostics:?}");
                    } else {
                        assert!(diagnostics.iter().any(|d| d.starts_with("E312 ")), "{name}, eager={eager}: {diagnostics:?}");
                    }
                }
            }
        }
    }
}

#[test]
fn a_mapper_override_cannot_require_a_stronger_argument_lifetime_than_its_default() {
    let prefix = r#"
        module archive.equalities;
        type Factory is protocol {
            fn choose<X,R,F:fn(&X)->R>(self, item:X, fallback:R, map:F)->R { fallback }
        };
        type Product is {};
    "#;
    for (result, legal) in [("fallback", true), ("map(&item)", false)] {
        let source = format!("{prefix}
            implement Factory for Product {{
                fn choose<X,R,F:fn(&X)->R>(self, item:X, fallback:R, map:F)->R {{ {result} }}
            }}");
        let mut checker = TypeChecker::with_minimal_context();
        checker.register_primitives();
        checker.set_current_module_path(OWNER);
        let diagnostics = errors(&mut checker, &source);
        if legal {
            assert!(diagnostics.is_empty(), "{diagnostics:?}");
        } else {
            assert!(diagnostics.iter().any(|error| error.contains("adds a borrowed callback result requirement")),
                "{diagnostics:?}");
        }
    }
}

#[test]
fn selected_borrowed_results_of_owned_parameters_reach_independent_importers() {
    use verum_ast::source_signature::{
        checked_borrowed_parameter_results, set_checked_borrowed_parameter_results,
        validate_published_source_signature,
    };
    use verum_ast::ty::{ReceiverResultCondition, WherePredicateKind};
    let api = r#"
        module archive.equalities;
        public type Feed is protocol { type Item; fn read(&mut self)->Self.Item; };
        public fn relay<F:Feed>(source:F)->F.Item {pull(source)}
        public fn pull<F:Feed>(mut source:F)->F.Item {source.read()}
        public fn keep<F:Feed>(source:F)->F {source}
    "#;
    let mut ast = parse(api);
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path(OWNER);
    let failures = errors(&mut checker, api);
    assert!(failures.is_empty() && !checker.diagnostics().iter().any(|entry| entry.is_error()), "{failures:?} {:?}", checker.diagnostics());
    checker.commit_resolved_call_targets(&mut ast);
    let condition = ReceiverResultCondition { parameter: 0, protocol: "archive.equalities.Feed".into(), method: "read".into() };
    for interface in [true, false] {
        let mut codegen = VbcCodegen::with_config(CodegenConfig::new(OWNER));
        let module = if interface { codegen.collect_declaration_interface(&[&ast]) } else { codegen.compile_module(&ast) }.unwrap();
        let wire = verum_vbc::serialize::serialize_module(&module).unwrap();
        let reopened = verum_vbc::deserialize::deserialize_module_validated(&wire).unwrap();
        let metadata = publish(&reopened).expect("independent archive and sidecar");
        for name in ["pull", "relay", "keep"] {
            let header = metadata.functions.get(&format!("{OWNER}.{name}").into()).and_then(|entry| entry.source_signature.as_ref()).unwrap();
            let expected = if name == "keep" { &[][..] } else { std::slice::from_ref(&condition) };
            assert_eq!(checked_borrowed_parameter_results(header), Some(expected), "{name}");
            let mut invalid = header.clone();
            set_checked_borrowed_parameter_results(&mut invalid, &[ReceiverResultCondition { parameter: 1, ..condition.clone() }]);
            assert!(validate_published_source_signature(&invalid, false).is_err());
        }
        let mut wrong_minor = wire;
        wrong_minor[6..8].copy_from_slice(&100u16.to_le_bytes());
        assert!(verum_vbc::deserialize::deserialize_module_validated(&wrong_minor).unwrap_err().to_string().contains("2.101"));

        let mut prior = before_consuming_receiver_borrows(&reopened);
        for function in &mut prior.functions {
            if let Some(clause) = function.source_signature.as_mut().and_then(|header| header.generic_where_clause.as_mut()) {
                // A real 2.100 executable predates both kinds of evidence.
                clause.predicates.retain(|predicate| !matches!(predicate.kind, WherePredicateKind::BorrowedParameterResults(_) | WherePredicateKind::ReceiverWrites(_)));
            }
        }
        let mut legacy = verum_vbc::serialize::serialize_module(&prior).unwrap();
        legacy[6..8].copy_from_slice(&100u16.to_le_bytes());
        let executable = verum_vbc::deserialize::deserialize_module_validated(&legacy).unwrap();
        assert!(publish(&executable).unwrap_err().contains("borrowed parameter-result"));

        let clients = r#"
            mount archive.equalities.{Feed,pull,relay};
            type Outside is { value:&Int, seen:Bool };
            implement Feed for Outside { type Item=&Int; fn read(&mut self)->&Int {self.seen=true;self.value} }
            type Counter is { value:Int };
            implement Feed for Counter { type Item=Int; fn read(&mut self)->Int {self.value+=1;self.value} }
            type Inline is { value:Int };
            implement Feed for Inline { type Item=&Int; fn read(&mut self)->&Int {&self.value} }
            type MutableInline is { value:Int };
            implement Feed for MutableInline { type Item=&mut Int; fn read(&mut self)->&mut Int {&mut self.value} }
        "#;
        let mut wrong_member = metadata.clone();
        let wrong_header = wrong_member.functions.get_mut(&Text::from("archive.equalities.pull"))
            .and_then(|entry| entry.source_signature.as_mut()).unwrap();
        set_checked_borrowed_parameter_results(wrong_header, &[ReceiverResultCondition {
            protocol: "archive.equalities.Other".into(), ..condition.clone()
        }]);
        for eager in [false, true] {
            let failures = consumer_errors(&wrong_member, &format!("{clients} fn outside(n:&Int)->&Int {{pull(Outside{{value:n,seen:false}})}}"), eager);
            assert!(failures.iter().any(|error| error.starts_with("E312 ")), "unselected declaration eager={eager}: {failures:?}");
            for name in ["pull", "relay"] {
                for (valid, consumer) in [
                    (true, format!("fn numeric()->Int {{{name}(Counter{{value:72}})}}")),
                    (true, format!("fn outside(n:&Int)->&Int {{{name}(Outside{{value:n,seen:false}})}}")),
                    (true, format!("fn saved(n:&Int)->&Int {{let read={name};read(Outside{{value:n,seen:false}})}}")),
                    (false, format!("fn local()->&Int {{let n=73;{name}(Outside{{value:&n,seen:false}})}}")),
                    (false, format!("fn inline_value()->&Int {{{name}(Inline{{value:73}})}}")),
                    (false, format!("fn inline_mut()->&mut Int {{{name}(MutableInline{{value:73}})}}")),
                    (false, format!("fn erased()->&Int {{let read={name};read(Inline{{value:73}})}}")),
                ] {
                    let failures = consumer_errors(&metadata, &format!("{clients}{consumer}"), eager);
                    if valid { assert!(failures.is_empty(), "{consumer} eager={eager}: {failures:?}"); }
                    else { assert!(failures.iter().any(|error| error.starts_with("E312 ")), "{consumer} eager={eager}: {failures:?}"); }
                }
            }
        }
    }
}

#[test]
fn returned_pair_checks_the_selected_member_of_its_owned_input() {
    use verum_ast::source_signature::checked_borrowed_parameter_results;
    use verum_ast::ty::ReceiverResultCondition;
    let api = r#"
        module archive.equalities;
        public type Duplicate is protocol { fn duplicate(&self)->Self; };
        public fn pair<T:Duplicate>(input:T)->(T,T) {
            let other=input.duplicate(); (other,input)
        }
        public fn reversed<T:Duplicate>(input:T)->(T,T) {
            let other=input.duplicate(); (input,other)
        }
        public fn direct<T:Duplicate>(input:T)->(T,T) {(input.duplicate(),input)}
    "#;
    let mut ast = parse(api);
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path(OWNER);
    let failures = errors(&mut checker, api);
    assert!(failures.is_empty() && !checker.diagnostics().iter().any(|entry| entry.is_error()),
        "{failures:?} {:?}", checker.diagnostics());
    checker.commit_resolved_call_targets(&mut ast);
    let condition = ReceiverResultCondition {
        parameter: 0, protocol: "archive.equalities.Duplicate".into(), method: "duplicate".into(),
    };
    for interface_only in [true, false] {
        let mut codegen = VbcCodegen::with_config(CodegenConfig::new(OWNER));
        let module = if interface_only { codegen.collect_declaration_interface(&[&ast]) }
            else { codegen.compile_module(&ast) }.unwrap();
        let wire = verum_vbc::serialize::serialize_module(&module).unwrap();
        let reopened = verum_vbc::deserialize::deserialize_module_validated(&wire).unwrap();
        let metadata = publish(&reopened).unwrap();
        let clients = r#"
            module caller;
            mount archive.equalities.{Duplicate,pair,reversed,direct};
            type Number is {n:Int};
            implement Duplicate for Number {
                fn duplicate(&self)->Self {Number{n:self.n}}
            }
            type Outside is {n:Int, item:&Int};
            implement Duplicate for Outside {
                fn duplicate(&self)->Self {Outside{n:self.n,item:self.item}}
            }
            type Inside is {n:Int, item:&Int};
            implement Duplicate for Inside {
                fn duplicate(&self)->Self {Inside{n:self.n,item:&self.n}}
            }
        "#;
        for name in ["pair", "reversed", "direct"] {
            let header = metadata.functions.get(&format!("{OWNER}.{name}").into()).unwrap()
                .source_signature.as_ref().unwrap();
            assert_eq!(checked_borrowed_parameter_results(header), Some(std::slice::from_ref(&condition)));
            for eager in [true, false] {
                for (valid, caller) in [
                    (true, format!("fn numeric()->(Number,Number) {{{name}(Number{{n:73}})}}")),
                    (true, format!("fn external(n:&Int)->(Outside,Outside) {{{name}(Outside{{n:4,item:n}})}}")),
                    (false, format!("fn short()->(Outside,Outside) {{let n=73;{name}(Outside{{n:4,item:&n}})}}")),
                    (false, format!("fn tied(n:&Int)->(Inside,Inside) {{{name}(Inside{{n:4,item:n}})}}")),
                ] {
                    let failures = consumer_errors(&metadata, &format!("{clients}{caller}"), eager);
                    if valid { assert!(failures.is_empty(), "{caller}: {failures:?}"); }
                    else { assert!(failures.iter().any(|error| error.starts_with("E312 ")), "{caller}: {failures:?}"); }
                }
            }
        }
    }
}

#[test]
fn a_consuming_default_checks_its_own_associated_items_borrowed_member() {
    use verum_ast::decl::ProtocolItemKind;
    use verum_ast::source_signature::checked_consumed_results;
    use verum_ast::ty::{ConsumedResultSubject, WherePredicateKind};
    use verum_ast::{FunctionDecl, TypeDeclBody};
    fn pair(module: &mut VbcModule) -> &mut FunctionDecl {
        let declaration = module.types.iter_mut().filter_map(|ty| ty.source_declaration.as_mut())
            .find(|ty| ty.name.as_str() == "Source").unwrap();
        let TypeDeclBody::Protocol(body) = &mut declaration.body else { unreachable!() };
        body.items.iter_mut().find_map(|item| match &mut item.kind {
            ProtocolItemKind::Function { decl, .. } if decl.name.as_str() == "pair" => Some(decl),
            _ => None,
        }).unwrap()
    }
    let api = r#"
        module archive.equalities;
        public type Duplicate is protocol {fn duplicate(&self)->Self;};
        public type Foreign is protocol {type Element;};
        public type Source is protocol {
            type Element;
            fn current(&mut self)->Self.Element;
            fn pair(mut self)->(Self.Element,Self.Element) where Self.Element:Duplicate {
                let element=self.current(); let other=element.duplicate(); (other,element)
            }
        };
    "#;
    let mut ast = parse(api);
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path(OWNER);
    let failures = errors(&mut checker, api);
    assert!(failures.is_empty(), "{failures:?}");
    checker.commit_resolved_call_targets(&mut ast);
    let clients = r#"
        module caller;
        mount archive.equalities.{Duplicate,Source,Foreign};
        type Number is {n:Int};
        implement Duplicate for Number {fn duplicate(&self)->Self {Number{n:self.n}}}
        type Cell is {inline:Int,prior:&Int};
        type Numbers is {n:Int};
        implement Source for Numbers {
            type Element=Number; fn current(&mut self)->Number {Number{n:self.n}}
        }
        type Cells is {prior:&Int};
        implement Source for Cells {
            type Element=Cell; fn current(&mut self)->Cell {Cell{inline:4,prior:self.prior}}
        }
        implement Foreign for Cells {type Element=Number;}
    "#;
    let external = "implement Duplicate for Cell {fn duplicate(&self)->Self {Cell{inline:self.inline,prior:self.prior}}}";
    let inline = "implement Duplicate for Cell {fn duplicate(&self)->Self {Cell{inline:self.inline,prior:&self.inline}}}";
    let kept = "fn kept(n:&Int)->(Cell,Cell) {(Cells{prior:n}).pair()}";
    for interface_only in [true, false] {
        let mut emitter = VbcCodegen::with_config(CodegenConfig::new(OWNER));
        let mut module = if interface_only { emitter.collect_declaration_interface(&[&ast]) }
            else { emitter.compile_module(&ast) }.unwrap();
        let conditions = checked_consumed_results(pair(&mut module)).unwrap();
        assert!(conditions.iter().any(|entry| matches!(&entry.subject, ConsumedResultSubject::ReceiverProjection { owner, member }
            if owner.as_str() == "archive.equalities.Source" && member.as_str() == "Element")
            && entry.protocol.as_str() == "archive.equalities.Duplicate" && entry.method.as_str() == "duplicate"));
        let mut bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
        let metadata = publish(&verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap()).unwrap();
        bytes[6..8].copy_from_slice(&101u16.to_le_bytes());
        assert!(verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap_err().to_string().contains("2.102"));

        // A 2.101 executable may carry the former method evidence, which
        // covered the receiver itself but could not describe its projections.
        let legacy_header = |header: &mut FunctionDecl| {
            let Some(clause) = &mut header.generic_where_clause else { return };
            for predicate in &mut clause.predicates {
                if let WherePredicateKind::ConsumedReceiverResults(conditions) = &predicate.kind {
                    predicate.kind = WherePredicateKind::ConsumedResults(conditions.iter()
                        .filter(|condition| !matches!(condition.subject, ConsumedResultSubject::ReceiverProjection { .. }))
                        .cloned().collect());
                }
            }
        };
        let mut previous = before_consuming_receiver_borrows(&module);
        legacy_header(pair(&mut previous));
        for header in previous.functions.iter_mut().filter_map(|entry| entry.source_signature.as_mut()) {
            legacy_header(header);
        }
        let mut old_bytes = verum_vbc::serialize::serialize_module(&previous).unwrap();
        old_bytes[6..8].copy_from_slice(&101u16.to_le_bytes());
        let previous = verum_vbc::deserialize::deserialize_module_validated(&old_bytes).unwrap();
        assert!(publish(&previous).unwrap_err().contains("projected receiver-result"));
        for eager in [true, false] {
            for (valid, implementation, invocation) in [
                (true, external, "fn count()->(Number,Number) {(Numbers{n:73}).pair()}"),
                (true, external, kept),
                (false, inline, kept),
                (false, external, "fn short()->(Cell,Cell) {let n=73;(Cells{prior:&n}).pair()}"),
            ] {
                let failures = consumer_errors(&metadata, &format!("{clients}{implementation}{invocation}"), eager);
                if valid { assert!(failures.is_empty(), "{invocation}: {failures:?}"); }
                else { assert!(failures.iter().any(|entry| entry.starts_with("E312 ")), "{invocation}: {failures:?}"); }
            }
        }
        for predicate in &mut pair(&mut module).generic_where_clause.as_mut().unwrap().predicates {
            if let WherePredicateKind::ConsumedReceiverResults(conditions) = &mut predicate.kind {
                for condition in conditions {
                    if let ConsumedResultSubject::ReceiverProjection { owner, .. } = &mut condition.subject {
                        *owner = "archive.equalities.Foreign".into();
                    }
                }
            }
        }
        if let Ok(changed) = publish(&module) {
            let failures = consumer_errors(&changed, &format!("{clients}{inline}{kept}"), true);
            assert!(failures.iter().any(|entry| entry.starts_with("E312 ")), "{failures:?}");
        }
    }
}

#[test]
fn borrowed_parameter_obligations_hold_before_and_after_a_forwarding_declaration() {
    let prelude = r#"
        module archive.equalities;
        public type Feed is protocol { type Item; fn read(&mut self)->Self.Item; };
        type Outside is { value:&Int };
        implement Feed for Outside { type Item=&Int; fn read(&mut self)->&Int {self.value} }
        type Inline is { value:Int };
        implement Feed for Inline { type Item=&Int; fn read(&mut self)->&Int {&self.value} }
    "#;
    let generic = r#"
        fn relay<F:Feed>(input:F)->F.Item {pull(input)}
        fn pull<F:Feed>(mut input:F)->F.Item {input.read()}
    "#;
    for (valid, caller) in [
        (true, "fn observed(n:&Int)->&Int {relay(Outside{value:n})}"),
        (false, "fn escaping()->&Int {relay(Inline{value:73})}"),
        (false, "fn escaping()->&Int {let short=73;relay(Outside{value:&short})}"),
    ] {
        for source in [format!("{prelude}{caller}{generic}"), format!("{prelude}{generic}{caller}")] {
            let mut checker = TypeChecker::with_minimal_context();
            checker.register_primitives();
            checker.set_current_module_path(OWNER);
            let failures = errors(&mut checker, &source);
            if valid { assert!(failures.is_empty() && !checker.diagnostics().iter().any(|entry| entry.is_error()), "{caller}: {failures:?} {:?}", checker.diagnostics()); }
            else { assert!(failures.iter().any(|entry| entry.starts_with("E312 ")), "{caller}: {failures:?} {:?}", checker.diagnostics()); }
        }
    }
}

/// Reconstruct the function and protocol headers that a pre-2.117
/// producer could publish. Tests for an older feature then isolate that
/// feature's own format boundary.
fn before_consuming_receiver_borrows(module: &VbcModule) -> VbcModule {
    fn clear(function: &mut verum_ast::FunctionDecl) {
        if let Some(clause) = &mut function.generic_where_clause {
            clause.predicates.retain(|predicate| !matches!(
                predicate.kind,
                verum_ast::ty::WherePredicateKind::ConsumedReceiverBorrows
            ));
        }
    }
    fn clear_implementation(source: &mut verum_ast::source_implementation::AssociatedImplementationSource) {
        let mut block = source.declaration().unwrap();
        let mut changed = false;
        for item in &mut block.items {
            if let verum_ast::decl::ImplItemKind::Function(function) = &mut item.kind
                && verum_ast::source_signature::has_checked_consumed_receiver_borrows(function)
            {
                clear(function);
                changed = true;
            }
        }
        if changed {
            *source = verum_ast::source_implementation::AssociatedImplementationSource::new(
                source.origin_module().into(), &block,
            ).unwrap();
        }
    }
    let mut previous = module.clone();
    for function in &mut previous.functions {
        if let Some(signature) = &mut function.source_signature {
            clear(signature);
        }
    }
    for ty in &mut previous.types {
        for source in &mut ty.source_inherent_implementations {
            clear_implementation(source);
        }
        for implementation in &mut ty.protocols {
            if let Some(source) = &mut implementation.source_implementation {
                clear_implementation(source);
            }
        }
        if let Some(declaration) = &mut ty.source_declaration
            && let verum_ast::TypeDeclBody::Protocol(protocol) = &mut declaration.body
        {
            for item in &mut protocol.items {
                if let verum_ast::decl::ProtocolItemKind::Function { decl, .. } = &mut item.kind {
                    clear(decl);
                }
            }
        }
    }
    previous
}

/// Reconstruct an older producer from a fixture whose applied-receiver
/// tables are all empty. Earlier versions had no field for these facts.
fn before_applied_consumption(module: &VbcModule) -> (VbcModule, List<Text>, List<Text>) {
    fn clear(function: &mut verum_ast::FunctionDecl) -> bool {
        let Some(facts) = verum_ast::source_signature::checked_consumed_applications(function) else {
            return false;
        };
        assert!(facts.is_empty());
        assert!(verum_ast::source_signature::checked_borrowed_parameter_results(function).is_none_or(|facts| facts.is_empty()));
        for predicate in &mut function.generic_where_clause.as_mut().unwrap().predicates {
            use verum_ast::ty::{ConsumedResultSubject, WherePredicateKind};
            if let WherePredicateKind::ConsumedReceiverResults(conditions) = &predicate.kind {
                assert!(conditions.iter().all(|entry| !matches!(entry.subject, ConsumedResultSubject::ReceiverProjection { .. })));
                predicate.kind = WherePredicateKind::ConsumedResults(conditions.clone());
            }
        }
        function.generic_where_clause.as_mut().unwrap().predicates.retain(|predicate| {
            !matches!(predicate.kind, verum_ast::ty::WherePredicateKind::ConsumedApplications(_)
                | verum_ast::ty::WherePredicateKind::BorrowedParameterResults(_))
        });
        true
    }
    let mut previous = before_consuming_receiver_borrows(module);
    let mut functions = List::new();
    let mut methods = List::new();
    for function in &mut previous.functions {
        if let Some(header) = function.source_signature.as_mut()
            && clear(header)
        {
            functions.push(header.name.name.clone());
        }
    }
    for descriptor in &mut previous.types {
        let Some(declaration) = &mut descriptor.source_declaration else { continue };
        let verum_ast::TypeDeclBody::Protocol(protocol) = &mut declaration.body else { continue };
        for item in &mut protocol.items {
            if let verum_ast::decl::ProtocolItemKind::Function { decl, .. } = &mut item.kind
                && clear(decl)
            {
                methods.push(decl.name.name.clone());
            }
        }
    }
    (previous, functions, methods)
}

#[test]
fn an_imported_consuming_default_checks_the_actual_borrowed_member() {
    use verum_ast::source_signature::checked_consumed_results;
    use verum_ast::ty::{ConsumedResultCondition, ConsumedResultSubject};

    let source = r#"
        module archive.equalities;
        public type Feed is protocol {
            type Item;
            fn read(&mut self)->Self.Item;
            fn finish(mut self)->Self.Item {self.read()}
        };
        public fn finish_feed<R:Feed>(input:R)->R.Item {input.finish()}
        public fn relay<R:Feed>(input:R)->R.Item {finish_feed(input)}
    "#;
    let mut ast = parse(source);
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path(OWNER);
    let failures = errors(&mut checker, source);
    assert!(
        failures.is_empty() && !checker.diagnostics().iter().any(|entry| entry.is_error()),
        "{failures:?} {:?}",
        checker.diagnostics()
    );
    checker.commit_resolved_call_targets(&mut ast);
    let condition = |subject, method: &str| ConsumedResultCondition {
        subject,
        protocol: "archive.equalities.Feed".into(),
        method: method.into(),
    };
    for interface in [true, false] {
        let mut codegen = VbcCodegen::with_config(CodegenConfig::new(OWNER));
        let module = if interface {
            codegen.collect_declaration_interface(&[&ast])
        } else {
            codegen.compile_module(&ast)
        }
        .unwrap();
        let metadata = publish(&module).expect("declaration and validated archive member");
        let declaration = metadata
            .types
            .get(&Text::from("archive.equalities.Feed"))
            .unwrap()
            .source_declaration
            .as_ref()
            .unwrap();
        let verum_ast::TypeDeclBody::Protocol(body) = &declaration.body else {
            unreachable!()
        };
        let finish = body
            .items
            .iter()
            .find_map(|item| match &item.kind {
                verum_ast::decl::ProtocolItemKind::Function { decl, .. }
                    if decl.name.as_str() == "finish" =>
                {
                    Some(decl)
                }
                _ => None,
            })
            .unwrap();
        assert_eq!(
            checked_consumed_results(finish),
            Some([condition(ConsumedResultSubject::Receiver, "read")].as_slice())
        );
        let mut missing = declaration.clone();
        let verum_ast::TypeDeclBody::Protocol(protocol) = &mut missing.body else {
            unreachable!()
        };
        for item in &mut protocol.items {
            if let verum_ast::decl::ProtocolItemKind::Function { decl, .. } = &mut item.kind
                && decl.name.as_str() == "finish"
            {
                decl.generic_where_clause
                    .as_mut()
                    .unwrap()
                    .predicates
                    .retain(|predicate| {
                        !matches!(
                            predicate.kind,
                            verum_ast::ty::WherePredicateKind::ConsumedResults(_)
                                | verum_ast::ty::WherePredicateKind::ConsumedReceiverResults(_)
                                | verum_ast::ty::WherePredicateKind::ConsumedReceiverBorrows
                        )
                    });
            }
        }
        verum_ast::source_signature::validate_source_type_declaration(&missing)
            .expect("legacy executable header");
        assert!(
            verum_ast::source_signature::validate_published_source_type_declaration(&missing)
                .unwrap_err()
                .contains("rebuild")
        );
        for name in ["finish_feed", "relay"] {
            let header = metadata
                .functions
                .get(&format!("{OWNER}.{name}").into())
                .and_then(|entry| entry.source_signature.as_ref())
                .unwrap();
            assert_eq!(
                checked_consumed_results(header),
                Some([condition(ConsumedResultSubject::Parameter(0), "finish")].as_slice()),
                "{name}"
            );
        }
        let mut bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
        verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        bytes[6..8].copy_from_slice(&96u16.to_le_bytes());
        assert!(verum_vbc::deserialize::deserialize_module(&bytes).unwrap_err().to_string().contains("2.97"));

        let (previous, wrappers, defaults) = before_applied_consumption(&module);
        assert!(["finish_feed", "relay"].iter().all(|name| wrappers.iter().any(|entry| entry.as_str() == *name)));
        assert_eq!(defaults.as_slice(), &[Text::from("finish")]);
        let mut bytes = verum_vbc::serialize::serialize_module(&previous).unwrap();
        bytes[6..8].copy_from_slice(&95u16.to_le_bytes());
        let legacy = verum_vbc::deserialize::deserialize_module_validated(&bytes)
            .expect("an ordinary zero-argument consuming default remains a 2.95 header");
        assert!(publish(&legacy).unwrap_err().contains("rebuild"));
        bytes[6..8].copy_from_slice(&94u16.to_le_bytes());
        assert!(
            verum_vbc::deserialize::deserialize_module(&bytes)
                .unwrap_err()
                .to_string()
                .contains("2.95")
        );
        let implementations = r#"
            mount archive.equalities.{Feed,finish_feed,relay};
            type Counter is {n:Int};
            implement Feed for Counter {type Item=Int;
                fn read(&mut self)->Int { self.n += 1; self.n }}
            type Stored is {item:&Int,n:Int};
            implement Feed for Stored {type Item=&Int;
                fn read(&mut self)->&Int {self.n += 1; self.item}}
            type Lender is {item:Int};
            implement Feed for Lender {type Item=&Int; fn read(&mut self)->&Int {&self.item}}
            type SliceMeter is {values:&[Int], index:Int};
            implement Feed for SliceMeter {type Item=&Int;
                fn read(&mut self)->&Int {let i=self.index; self.index+=1; &self.values[i]}}
            type FixedMeter is {values:[Int;2]};
            implement Feed for FixedMeter {type Item=&Int;
                fn read(&mut self)->&Int {&self.values[0]}}
            type Override is {item:Int, saved:&Int};
            implement Feed for Override {type Item=&Int;
                fn read(&mut self)->&Int {&self.item}
                fn finish(self)->&Int {self.saved}}
        "#;
        let mut mismatches = List::new();
        for eager in [false, true] {
            for operation in [
                "first.finish()",
                "finish_feed(first)",
                "relay(first)",
                "{let f=relay; f(first)}",
            ] {
                for (setup, returns, valid) in [
                    ("let first=Counter{n:72};", "Int", true),
                    ("let first=Stored{item:outside,n:4};", "&Int", true),
                    ("let first=SliceMeter{values:items,index:0};", "&Int", true),
                    ("let short=[3,7]; let first=SliceMeter{values:&short[..],index:0};", "&Int", false),
                    ("let first=FixedMeter{values:[3,7]};", "&Int", false),
                    ("let first=Override{item:9,saved:outside};", "&Int", true),
                    ("let local=9; let first=Override{item:9,saved:&local};", "&Int", false),
                    ("let first=Lender{item:9};", "&Int", false),
                    (
                        "let local=9; let first=Stored{item:&local,n:0};",
                        "&Int",
                        false,
                    ),
                ] {
                    let client = format!(
                        "{implementations} fn sample(outside:&Int,items:&[Int])->{returns} {{ {setup} {operation} }}"
                    );
                    let failures = consumer_errors(&metadata, &client, eager);
                    let matches = if valid {
                        failures.is_empty()
                    } else {
                        failures.iter().any(|error| error.starts_with("E312 "))
                    };
                    if !matches {
                        mismatches.push(format!("eager={eager} {setup} {operation}: {failures:?}"));
                    }
                }
            }
        }
        assert!(
            mismatches.is_empty(),
            "interface={interface}: {mismatches:#?}"
        );
    }
}

#[test]
fn consuming_methods_with_value_arguments_keep_the_loans_of_the_item_accumulator_and_callback() {
    use verum_ast::source_signature::checked_consumed_results;
    use verum_ast::ty::{ConsumedResultCondition, ConsumedResultSubject};

    let api = r#"
        module archive.equalities;
        public type Packet<T> is Empty | Value(T);
        public type Feed is protocol {
            type Item;
            fn read(&mut self)->Packet<Self.Item>;
            fn combine<B,F:fn(B,Self.Item)->B>(mut self,initial:B,step:F)->B {
                let mut acc=initial;
                while let Packet.Value(item)=self.read() { acc=step(acc,item); }
                acc
            }
        };
        public fn consume<P:Feed,B,F:fn(B,P.Item)->B>(input:P,initial:B,step:F)->B {
            input.combine(initial,step)
        }
        public fn relay<P:Feed,B,F:fn(B,P.Item)->B>(input:P,initial:B,step:F)->B {
            consume(input,initial,step)
        }
    "#;
    let mut ast = parse(api);
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path(OWNER);
    let failures = errors(&mut checker, api);
    assert!(failures.is_empty(), "declaring module: {failures:?}");
    checker.commit_resolved_call_targets(&mut ast);
    let implementations = r#"
        mount archive.equalities.{Feed,Packet,consume,relay};
        type Stored is {item:&Int, seen:Bool};
        implement Feed for Stored {
            type Item=&Int;
            fn read(&mut self)->Packet<&Int> {
                if self.seen {return Packet.Empty;}
                self.seen=true;
                Packet.Value(self.item)
            }
        }
        type Inline is {item:Int};
        implement Feed for Inline {
            type Item=&Int;
            fn read(&mut self)->Packet<&Int> {Packet.Value(&self.item)}
        }
        type Maker is {slot:Int};
        implement Maker {
            fn Value(&self, external:&Int)->Packet<&Int> { Packet.Value(&self.slot) }
        }
        type Shadow is {maker:Maker, external:&Int};
        implement Feed for Shadow {
            type Item=&Int;
            fn read(&mut self)->Packet<&Int> {
                let Packet=&self.maker;
                Packet.Value(self.external)
            }
        }
        type Override is {item:Int};
        implement Feed for Override {
            type Item=&Int;
            fn read(&mut self)->Packet<&Int> {Packet.Value(&self.item)}
            fn combine<B,F:fn(B,Self.Item)->B>(self,initial:B,step:F)->B {initial}
        }
        fn older(a:&Int,b:&Int)->&Int {a}
        fn newer(a:&Int,b:&Int)->&Int {b}
    "#;
    let mut mismatches = List::new();
    for interface in [true, false] {
        let mut code = VbcCodegen::with_config(CodegenConfig::new(OWNER));
        let module = if interface {
            code.collect_declaration_interface(&[&ast])
        } else {
            code.compile_module(&ast)
        }.expect("a checked producer for the declaring module");
        let mut bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
        verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        let (previous, _, defaults) = before_applied_consumption(&module);
        assert!(!defaults.is_empty());
        bytes = verum_vbc::serialize::serialize_module(&previous).unwrap();
        bytes[6..8].copy_from_slice(&96u16.to_le_bytes());
        verum_vbc::deserialize::deserialize_module_validated(&bytes).expect("genuine 2.96 method arguments");
        bytes[6..8].copy_from_slice(&95u16.to_le_bytes());
        assert!(verum_vbc::deserialize::deserialize_module(&bytes).unwrap_err().to_string().contains("2.96"));
        let metadata = publish(&module).expect("independently reopened producer and sidecar");
        let wanted = ConsumedResultCondition {
            subject: ConsumedResultSubject::ParameterCall {parameter:0, arguments:2},
            protocol: "archive.equalities.Feed".into(),
            method: "combine".into(),
        };
        for name in ["consume", "relay"] {
            let header = metadata.functions.get(&format!("{OWNER}.{name}").into())
                .and_then(|entry| entry.source_signature.as_ref()).unwrap();
            assert_eq!(checked_consumed_results(header), Some(std::slice::from_ref(&wanted)), "{name}");
            let mut malformed = header.clone();
            let mut invalid = wanted.clone();
            invalid.subject = ConsumedResultSubject::ParameterCall {parameter:0, arguments:0};
            verum_ast::source_signature::set_checked_consumed_results(&mut malformed, &[invalid]);
            assert!(verum_ast::source_signature::validate_published_source_signature(&malformed, false).is_err());
        }
        let mut wrong_arity = metadata.clone();
        let signature = wrong_arity.functions.get_mut(&Text::from("archive.equalities.consume")).unwrap()
            .source_signature.as_mut().unwrap();
        let mut wrong = wanted.clone();
        wrong.subject = ConsumedResultSubject::ParameterCall {parameter:0, arguments:1};
        verum_ast::source_signature::set_checked_consumed_results(signature, &[wrong]);
        let client = format!("{implementations} fn sample(a:&Int,b:&Int)->&Int {{consume(Stored{{item:b,seen:false}},a,newer)}}");
        let refused = consumer_errors(&wrong_arity, &client, false);
        if !refused.iter().any(|error| error.starts_with("E312 ")
            && error.contains("wrong value-argument count (header 1, declaration 2)"))
        {
            mismatches.push(format!("interface={interface} wrong arity at the selected method: {refused:?}"));
        }
        for eager in [false, true] {
            for operation in ["first.combine(INIT,STEP)", "consume(first,INIT,STEP)", "relay(first,INIT,STEP)"] {
                for (owned, initial, step, accepted) in [
                    ("Stored{item:b,seen:false}", "a", "older", true),
                    ("Stored{item:b,seen:false}", "a", "newer", true),
                    ("Stored{item:b,seen:false}", "a", "|x,y| c", true),
                    ("Override{item:9}", "a", "newer", true),
                    ("Override{item:9}", "&local", "older", false),
                    ("Stored{item:&local,seen:false}", "a", "newer", false),
                    ("Stored{item:b,seen:false}", "&local", "older", false),
                    ("Stored{item:b,seen:false}", "a", "|x,y| &local", false),
                    ("Stored{item:b,seen:false}", "a", "move |x,y| short", false),
                    ("Inline{item:9}", "a", "newer", false),
                    ("Shadow{maker:Maker{slot:9},external:b}", "a", "newer", false),
                ] {
                    let call = operation.replace("INIT", initial).replace("STEP", step);
                    let client = format!("{implementations} fn sample(a:&Int,b:&Int,c:&Int)->&Int {{let local=9; let short=&local; let first={owned}; {call}}}");
                    let failures = consumer_errors(&metadata, &client, eager);
                    let matched = if accepted { failures.is_empty() }
                        else { failures.iter().any(|error| error.starts_with("E312 ")) };
                    if !matched {
                        mismatches.push(format!("interface={interface} eager={eager} {owned} {call}: {failures:?}"));
                    }
                }
            }
            let ignored = format!("{implementations} fn sample(a:&Int)->&Int {{let local=9; let short=&local; let first=Override{{item:7}}; first.combine(a,move |x,y| short)}}");
            let failures = consumer_errors(&metadata, &ignored, eager);
            if !failures.is_empty() {
                mismatches.push(format!("interface={interface} eager={eager} ignored override callback: {failures:?}"));
            }
        }
    }
    assert!(mismatches.is_empty(), "{}", mismatches.as_slice().join("\n"));
}

#[test]
fn an_imported_bounded_identity_uses_the_callers_associated_member() {
    let api = r#"
        module archive.equalities;
        public type Mark is protocol { fn mark(&self)->Int; };
        public fn identity<T:Mark>(value:T)->T {value}
    "#;
    let mut ast = parse(api);
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path(OWNER);
    let failures = errors(&mut checker, api);
    assert!(failures.is_empty(), "{failures:?}");
    checker.commit_resolved_call_targets(&mut ast);
    let mut emitter = VbcCodegen::with_config(CodegenConfig::new(OWNER));
    let interface = emitter.collect_declaration_interface(&[&ast]).unwrap();
    let wire = verum_vbc::serialize::serialize_module(&interface).unwrap();
    let metadata = publish(&verum_vbc::deserialize::deserialize_module_validated(&wire).unwrap()).unwrap();
    for eager in [true, false] {
        for call in ["identity(value)", "identity<Self.Item>(value)"] {
            for constraint in ["where Self.Item:Mark", "where Self.Other:Mark", ""] {
                let client = format!(r#"
                    module caller;
                    mount archive.equalities.{{Mark,identity}};
                    type Foreign is protocol {{ type Item; }};
                    type Boxed<T> is {{ item:T }};
                    implement<T> Foreign for Boxed<T> {{ type Item=T; }}
                    type Stream is protocol {{ type Item; type Other;
                        fn take(self,value:Self.Item)->Self.Item {constraint} {{{call}}}
                    }};
                "#);
                let failures = consumer_errors(&metadata, &client, eager);
                if constraint == "where Self.Item:Mark" {
                    assert!(failures.is_empty(), "{eager} {client}: {failures:?}");
                } else {
                    assert!(failures.iter().any(|entry| entry.starts_with("E405 ")), "{eager} {client}: {failures:?}");
                }
            }
        }
    }
}

#[test]
fn an_imported_method_keeps_its_associated_owner_in_where_clauses() {
    let api = r#"
        module archive.equalities;
        public type Enabled is protocol {};
        public type Supplier is protocol {
            type Item;
            fn guarded(&self)->Int where Self.Item:Enabled { 73 }
        };
        public type Sibling is protocol { type Item; };
    "#;
    for interface in [true, false] {
        let metadata = publish(&produce(api, interface)).expect("reopened method declarations");
        for eager in [false, true] {
            for (chosen, other, valid) in [("First", "Second", true), ("Second", "First", false)] {
                let client = format!(r#"
                    mount archive.equalities.{{Enabled,Supplier,Sibling}};
                    type First is {{ n:Int }};
                    type Second is {{ n:Int }};
                    type Both is {{ n:Int }};
                    implement Enabled for First {{}}
                    implement Supplier for Both {{ type Item={chosen}; }}
                    implement Sibling for Both {{ type Item={other}; }}
                    fn sample()->Int {{ Both{{n:9}}.guarded() }}
                "#);
                let failures = consumer_errors(&metadata, &client, eager);
                if valid {
                    assert!(failures.is_empty(), "selected {chosen}, eager={eager}: {failures:?}");
                } else {
                    assert!(failures.iter().any(|e| e.starts_with("E405 ")),
                        "selected {chosen}, eager={eager}: {failures:?}");
                }
            }
        }
    }
}

#[test]
fn a_fallible_default_keeps_item_loans_on_early_and_normal_returns() {
    let api = r#"
        module archive.equalities;
        public type Part<T> is End | Item(T);
        public type Outcome<T,E> is Kept(T) | Stopped(E);
        public type Walk is protocol {
            type Item;
            fn read(&mut self)->Part<Self.Item>;
            fn attempt<B,E,F:fn(B,Self.Item)->Outcome<B,E>>(mut self,initial:B,step:F)->Outcome<B,E> {
                let mut acc=initial;
                while let Part.Item(value)=self.read() {
                    acc=match step(acc,value) {
                        Outcome.Kept(next)=>next,
                        Outcome.Stopped(reason)=>return Outcome.Stopped(reason),
                    };
                }
                Outcome.Kept(acc)
            }
        };
    "#;
    let mut ast = parse(api);
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path(OWNER);
    let failures = errors(&mut checker, api);
    assert!(failures.is_empty(), "fallible declaring body: {failures:?}");
    checker.commit_resolved_call_targets(&mut ast);
    for interface in [true, false] {
        let mut code = VbcCodegen::with_config(CodegenConfig::new(OWNER));
        let module = if interface {
            code.collect_declaration_interface(&[&ast])
        } else {
            code.compile_module(&ast)
        }.expect("fallible protocol producer");
        let metadata = publish(&module).expect("reopened independent archive");
        for eager in [false, true] {
            for outcome in ["Kept", "Stopped"] {
                for (field, init, valid) in [
                    ("self.external", "outside", true),
                    ("self.external", "&short", false),
                    ("&self.value", "outside", false),
                ] {
                    let client = format!(r#"
                        mount archive.equalities.{{Walk,Part,Outcome}};
                        type Input is {{external:&Int,value:Int}};
                        implement Walk for Input {{
                            type Item=&Int;
                            fn read(&mut self)->Part<&Int> {{ Part.Item({field}) }}
                        }}
                        fn choose(old:&Int,new:&Int)->Outcome<&Int,&Int> {{ Outcome.{outcome}(new) }}
                        fn sample(outside:&Int)->Outcome<&Int,&Int> {{
                            let short=4;
                            Input{{external:{init},value:9}}.attempt(outside,choose)
                        }}
                    "#);
                    let failures = consumer_errors(&metadata, &client, eager);
                    if valid {
                        assert!(failures.is_empty(), "{outcome}, eager={eager}: {failures:?}");
                    } else {
                        assert!(failures.iter().any(|error| error.starts_with("E312 ")),
                            "{outcome} {field} {init}, eager={eager}: {failures:?}");
                    }
                }
            }
        }
    }
}

#[test]
fn a_nested_consuming_default_checks_each_selected_implementation() {
    let api = r#"
        module archive.equalities;
        public type Part<T> is End | Item(T);
        public type StreamItems is protocol {
            type Item;
            fn read(&mut self)->Part<Self.Item>;
            fn combine<B,F:fn(B,Self.Item)->B>(mut self,initial:B,step:F)->B {
                let mut acc=initial;
                while let Part.Item(value)=self.read() { acc=step(acc,value); }
                acc
            }
            fn remaining<F:fn(Self.Item,Self.Item)->Self.Item>(mut self,step:F)->Part<Self.Item> {
                match self.read() {
                    Part.End => Part.End,
                    Part.Item(first) => Part.Item(self.combine(first,step)),
                }
            }
        };
    "#;
    let mut ast = parse(api);
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path(OWNER);
    let failures = errors(&mut checker, api);
    assert!(failures.is_empty(), "declaring protocol: {failures:?}");
    checker.commit_resolved_call_targets(&mut ast);

    for interface in [true, false] {
        let mut code = VbcCodegen::with_config(CodegenConfig::new(OWNER));
        let module = if interface {
            code.collect_declaration_interface(&[&ast])
        } else {
            code.compile_module(&ast)
        }.expect("checked declaration and executable producers");
        let metadata = publish(&module).expect("independent import of the two consuming defaults");
        let part = metadata.types.get(&Text::from("archive.equalities.Part"))
            .expect("the independent archive publishes the result carrier");
        assert!(part.is_public);
        let verum_types::core_metadata::TypeDescriptorKind::Variant { cases } = &part.kind else {
            panic!("the published carrier must retain its variant declarations");
        };
        assert!(cases.iter().any(|case| case.name.as_str() == "Item"));
        let declaration = metadata.types.get(&Text::from("archive.equalities.StreamItems"))
            .and_then(|entry| entry.source_declaration.as_ref()).unwrap();
        let verum_ast::TypeDeclBody::Protocol(protocol) = &declaration.body else { unreachable!() };
        let remaining = protocol.items.iter().find_map(|item| match &item.kind {
            verum_ast::decl::ProtocolItemKind::Function { decl, .. }
                if decl.name.as_str() == "remaining" => Some(decl),
            _ => None,
        }).unwrap();
        let requirements = verum_ast::source_signature::checked_consumed_results(remaining).unwrap();
        assert_eq!(requirements.iter().map(|condition| condition.method.as_str()).collect::<List<_>>().as_slice(),
            ["combine", "read"]);
        for eager in [false, true] {
            for (write, field, body, valid) in [
                ("", "self.external", "", true),
                ("self.value += 1;", "self.external", "", true),
                ("self.value += 1;", "self.external", "fn combine<B,F:fn(B,Self.Item)->B>(self,init:B,step:F)->B {init}", true),
                ("", "&self.value", "", false),
                ("", "&self.value", "fn combine<B,F:fn(B,Self.Item)->B>(self,init:B,step:F)->B {init}", false),
                ("self.external = &self.value;", "self.external", "", false),
            ] {
                let client = format!(r#"
                    mount archive.equalities.{{StreamItems,Part}};
                    type Input is {{external:&Int,value:Int}};
                    implement StreamItems for Input {{type Item=&Int;
                        fn read(&mut self)->Part<&Int> {{ {write} Part.Item({field}) }}
                        {body}
                    }}
                    fn last_input(a:&Int,b:&Int)->&Int {{b}}
                    fn result(external:&Int)->Part<&Int> {{
                        let input=Input{{external:external,value:31}};
                        input.remaining(last_input)
                    }}
                "#);
                let failures = consumer_errors(&metadata, &client, eager);
                if valid {
                    assert!(failures.is_empty(), "{field} {body}, eager={eager}: {failures:?}");
                } else {
                    assert!(failures.iter().any(|error| error.starts_with("E312 ")),
                        "{field} {body}, eager={eager}: {failures:?}");
                }
            }
        }
    }
}

#[test]
fn a_consuming_default_checks_a_borrowed_method_from_its_own_where_clause() {
    let api = r#"
        module archive.equalities;
        public type Twin<T> is { first:T, second:T };
        public type Duplicate is protocol { fn duplicate(&self)->Self; };
        public type Paired is protocol {
            fn pair(self)->Twin<Self> where Self:Duplicate {
                Twin { first:self.duplicate(), second:self }
            }
        };
        public fn pairs<P:Paired + Duplicate>(input:P)->Twin<P> {input.pair()}
    "#;
    let mut ast = parse(api);
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path(OWNER);
    let failures = errors(&mut checker, api);
    assert!(
        failures.is_empty() && !checker.diagnostics().iter().any(|entry| entry.is_error()),
        "provider: {failures:?} {:?}",
        checker.diagnostics()
    );
    checker.commit_resolved_call_targets(&mut ast);
    for interface in [true, false] {
        let mut code = VbcCodegen::with_config(CodegenConfig::new(OWNER));
        let module = if interface {
            code.collect_declaration_interface(&[&ast])
        } else {
            code.compile_module(&ast)
        }
        .expect("real model with two protocols");
        let metadata = publish(&module).expect("checked consuming default");
        let source = metadata
            .types
            .get(&Text::from("archive.equalities.Paired"))
            .and_then(|entry| entry.source_declaration.as_ref())
            .expect("Paired protocol");
        let verum_ast::TypeDeclBody::Protocol(protocol) = &source.body else {
            unreachable!()
        };
        let verum_ast::decl::ProtocolItemKind::Function { decl, .. } = &protocol.items[0].kind
        else {
            unreachable!()
        };
        assert!(
            verum_ast::source_signature::checked_consumed_results(decl).is_some_and(|conditions| {
                conditions.iter().any(|required| {
                    required.protocol.as_str() == "archive.equalities.Duplicate"
                        && required.method.as_str() == "duplicate"
                })
            }),
            "pair header: {:?}",
            decl.generic_where_clause
        );
        for eager in [false, true] {
            for operation in ["first.pair()", "pairs(first)"] {
                for (duplicate, accepted) in [("self.outside", true), ("&self.value", false)] {
                    let client = format!(
                        r#"
                        mount archive.equalities.{{Twin,Duplicate,Paired,pairs}};
                        type Cursor is {{ outside:&Int,value:Int }};
                        implement Paired for Cursor {{}}
                        implement Duplicate for Cursor {{
                            fn duplicate(&self)->Self {{
                                Cursor {{ outside:{duplicate}, value:self.value }}
                            }}
                        }}
                        fn make(outside:&Int)->Twin<Cursor> {{
                            let first=Cursor {{outside:outside,value:19}};
                            {operation}
                        }}
                    "#
                    );
                    let failures = consumer_errors(&metadata, &client, eager);
                    if accepted {
                        assert!(failures.is_empty(), "{operation} {failures:?}");
                    } else {
                        assert!(
                            failures.iter().any(|error| error.starts_with("E312 ")),
                            "{operation} must reject the inline field borrowed by duplicate: {failures:?}"
                        );
                    }
                }
            }
        }
    }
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

#[test]
fn a_body_free_sum_keeps_its_declared_storage_in_lazy_and_eager_consumers() {
    let source = r#"
        module archive.equalities;
        public type MaybeValue<T> is Pending | Ready(T);
        public type Extract is protocol {
            type Item;
            fn read(&mut self)->MaybeValue<Self.Item>;
            fn finish(mut self)->MaybeValue<Self.Item> { self.read() }
        };
        public type ArchivedMeter is { public value:Int };
        implement Extract for ArchivedMeter {
            type Item=Int;
            fn read(&mut self)->MaybeValue<Int> { MaybeValue.Ready(self.value) }
            fn finish(mut self)->MaybeValue<Int> { self.read() }
        }
        public fn consume<F:Extract>(source:F)->MaybeValue<F.Item> { source.finish() }
    "#;
    let mut ast = parse(source);
    let mut checker = TypeChecker::with_minimal_context();
    checker.set_current_module_path(OWNER);
    checker.register_primitives();
    let failures = errors(&mut checker, source);
    assert!(failures.is_empty(), "{failures:?}");
    assert!(!checker.diagnostics().iter().any(|d| d.is_error()), "{:?}", checker.diagnostics());
    checker.commit_resolved_call_targets(&mut ast);
    for interface in [true, false] {
        let mut generator = VbcCodegen::with_config(CodegenConfig::new(OWNER));
        let module = if interface {
            generator.collect_declaration_interface(&[&ast])
        } else {
            generator.compile_module(&ast)
        }.unwrap();
        let metadata = publish(&module).unwrap();
        for eager in [false, true] {
            let archived = consumer_errors(&metadata, r#"
                mount archive.equalities.{MaybeValue,ArchivedMeter,consume};
                fn inspect()->Int {
                    match consume(ArchivedMeter{value:73}) {
                        MaybeValue.Ready(value)=>value,
                        MaybeValue.Pending=>0,
                    }
                }
            "#, eager);
            assert!(archived.is_empty(), "archived implementation, interface={interface}, eager={eager}: {archived:?}");
            for (item, expression, allowed) in [("Int", "self.value", true), ("&Int", "&self.value", false)] {
                let client = format!(r#"
                    mount archive.equalities.{{MaybeValue,Extract,consume}};
                    type Meter is {{ value:Int }};
                    implement Extract for Meter {{
                        type Item={item};
                        fn read(&mut self)->MaybeValue<{item}> {{ MaybeValue.Ready({expression}) }}
                    }}
                    fn inspect()->{item} {{
                        match consume(Meter{{value:73}}) {{
                            MaybeValue.Ready(value)=>value,
                            MaybeValue.Pending=>panic("pending"),
                        }}
                    }}
                "#);
                let diagnostics = consumer_errors(&metadata, &client, eager);
                if allowed {
                    assert!(diagnostics.is_empty(), "interface={interface} eager={eager}: {diagnostics:?}");
                } else {
                    assert!(diagnostics.iter().any(|error| error.starts_with("E312 ")),
                        "interface={interface} eager={eager}: {diagnostics:?}");
                }
            }
        }
    }
}

#[test]
fn a_generic_receiver_application_remains_a_condition_in_a_body_free_import() {
    use verum_ast::ItemKind;
    use verum_ast::source_signature::checked_consumed_applications;
    use verum_ast::ty::{ConsumedApplicationCondition, ConsumedApplicationPart as Part};
    let source = r#"
        module archive.equalities;
        public type MaybeValue<T> is Pending | Ready(T);
        public type Completion<F,V> is Waiting(F) | Finished(V);
        public type Tick is { public step: Int };
        public type Work is protocol {
            fn read(&mut self, clock:&mut Tick)->MaybeValue<Int>;
        };
        public type Driver is protocol {
            fn read_inner(&mut self)->MaybeValue<Int>;
            fn finish(mut self)->Completion<Self,Int> {
                match self.read_inner() {
                    MaybeValue.Ready(value)=>Completion.Finished(value),
                    MaybeValue.Pending=>Completion.Waiting(self),
                }
            }
        };
        public type Both<F> is {work:F, clock:Tick};
        implement<F:Work> Driver for Both<F> {
            fn read_inner(&mut self)->MaybeValue<Int> {self.work.read(&mut self.clock)}
        }
        public fn consume<F:Work>(work:F)->Completion<F,Int> {
            let driver=Both{work:work,clock:Tick{step:1}};
            match driver.finish() {
                Completion.Finished(value)=>Completion.Finished(value),
                Completion.Waiting(pending)=>Completion.Waiting(pending.work),
            }
        }
    "#;
    let source = format!("{source}\n{}", borrowed_slot_applications::provider("Int", true));
    let source = source.as_str();
    let mut ast = parse(source);
    let mut checker = TypeChecker::with_minimal_context();
    checker.set_current_module_path(OWNER);
    checker.register_primitives();
    let failed = errors(&mut checker, source);
    assert!(failed.is_empty(), "declaring provider: {failed:#?}");
    assert!(
        !checker.diagnostics().iter().any(|d| d.is_error()),
        "{:?}",
        checker.diagnostics()
    );
    checker.commit_resolved_call_targets(&mut ast);
    let method = ast
        .items
        .iter()
        .find_map(|item| {
            let ItemKind::Impl(block) = &item.kind else {
                return None;
            };
            block.items.iter().find_map(|it| match &it.kind {
                verum_ast::decl::ImplItemKind::Function(m) if m.name.as_str() == "read_inner" => {
                    Some(m)
                }
                _ => None,
            })
        })
        .unwrap();
    use verum_ast::source_signature::{
        BorrowedCallField, ForwardedBorrowedCall, checked_forwarded_borrowed_call,
    };
    let (proof, receiver) =
        checked_forwarded_borrowed_call(method).expect("a checked call on the worker field");
    assert_eq!(receiver, verum_ast::source_signature::ForwardedReceiver::Field);
    assert_eq!(
        proof,
        &ForwardedBorrowedCall {
            receiver_field: "work".into(),
            mutable_receiver: true,
            protocol: "archive.equalities.Work".into(),
            member: "read".into(),
            arguments: List::from_single(BorrowedCallField {
                field: "clock".into(),
                mutable: true
            }),
        }
    );
    for (field, protocol) in [("work", "archive.equalities.Work"), ("clock", "Work")] {
        let mut candidate =
            verum_ast::source_signature::capture_source_signature(method, true).unwrap();
        let mut invalid = proof.clone();
        invalid.arguments[0].field = field.into();
        invalid.protocol = protocol.into();
        verum_ast::source_signature::set_checked_forwarded_borrowed_call(&mut candidate, invalid, receiver);
        assert!(verum_ast::source_signature::validate_source_signature(&candidate, true).is_err());
    }
    let condition = ConsumedApplicationCondition {
        receiver: List::from_iter([
            Part::Parameter(0),
            Part::Nominal {
                owner: "archive.equalities.Both".into(),
                arguments: 1,
            },
        ]),
        protocol: "archive.equalities.Driver".into(),
        method: "finish".into(),
        arguments: 0,
    };
    let provider = ast
        .items
        .iter()
        .find_map(|i| match &i.kind {
            ItemKind::Function(function) if function.name.name.as_str() == "consume" => {
                Some(function)
            }
            _ => None,
        })
        .unwrap();
    assert_eq!(
        checked_consumed_applications(provider),
        Some(std::slice::from_ref(&condition))
    );
    let scalar = r#"
            type Selected is { value:Int };
            implement Work for Selected {
                fn read(&mut self, _clock:&mut Tick)->MaybeValue<Int> { MaybeValue.Ready(self.value) }
            }
            fn examine()->Int {
                match consume(Selected{value:73}) {
                    Completion.Finished(value)=>value, _=>panic("waiting"),
                }
            }
        "#;
    let retained = r#"
            type Selected is { saved:&Tick };
            implement Work for Selected {
                fn read(&mut self, _clock:&mut Tick)->MaybeValue<Int> { MaybeValue.Pending }
            }
            fn examine(outside:&Tick)->&Tick {
                match consume(Selected{saved:outside}) {
                    Completion.Waiting(stored)=>stored.saved, _=>panic("ready"),
                }
            }
        "#;
    let writing = r#"
            type Selected is { saved:&Tick };
            implement Work for Selected {
                fn read(&mut self, clock:&mut Tick)->MaybeValue<Int> {
                    self.saved=clock;
                    MaybeValue.Pending
                }
            }
            fn examine(outside:&Tick)->&Tick {
                match consume(Selected{saved:outside}) {
                    Completion.Waiting(stored)=>stored.saved, _=>panic("ready"),
                }
            }
        "#;
    for (accepts, client) in [(true, scalar), (true, retained), (false, writing)] {
        let mut checker = TypeChecker::with_minimal_context();
        checker.set_current_module_path(OWNER);
        checker.register_primitives();
        let failures = errors(&mut checker, &format!("{source}\n{client}"));
        let diagnostics = checker.diagnostics();
        if accepts {
            assert!(failures.is_empty() && diagnostics.iter().all(|d| !d.is_error()),
                "source: {failures:#?} {diagnostics:#?}");
        } else {
            assert!(failures.iter().any(|e| e.starts_with("E312 "))
                || diagnostics.iter().any(|d| d.is_error() && d.code() == Some("E312")),
                "source: {failures:#?} {diagnostics:#?}");
        }
    }
    for interface in [true, false] {
        let mut generator = VbcCodegen::with_config(CodegenConfig::new(OWNER));
        let body = if interface {
            generator.collect_declaration_interface(&[&ast])
        } else {
            generator.compile_module(&ast)
        }
        .unwrap();
        let wire = verum_vbc::serialize::serialize_module(&body).expect("checked program");
        // A genuine .105 declaration carries the forwarded method body, before
        // the independent implementation-wide result obligation was introduced.
        let mut legacy_ast = ast.clone();
        for item in &mut legacy_ast.items {
            if let ItemKind::Impl(block) = &mut item.kind
                && let Some(where_clause) = &mut block.generic_where_clause {
                where_clause.predicates.retain(|p| !matches!(&p.kind,
                    verum_ast::ty::WherePredicateKind::ImplementationReceiverApplications(empty)
                        if empty.is_empty()));
            }
        }
        let mut producer = VbcCodegen::with_config(CodegenConfig::new(OWNER));
        let historical = if interface {
            producer.collect_declaration_interface(&[&legacy_ast])
        } else {
            producer.compile_module(&legacy_ast)
        }.unwrap();
        let historical = before_consuming_receiver_borrows(&historical);
        let mut previous = verum_vbc::serialize::serialize_module(&historical).unwrap();
        let previous_minor = verum_vbc::format::FORWARDED_BORROWED_CALL_VERSION - 1;
        previous[6..8].copy_from_slice(&previous_minor.to_le_bytes());
        assert!(
            verum_vbc::deserialize::deserialize_module_validated(&previous)
                .unwrap_err()
                .to_string()
                .contains("2.105"),
            "the previous format cannot carry the projection"
        );
        let decoded = verum_vbc::deserialize::deserialize_module_validated(&wire).unwrap();
        let metadata = publish(&decoded).unwrap();
        borrowed_slot_applications::check_clients(&metadata, false);
        if !interface {
            let client = r#"
                module archive.client;
                mount archive.equalities.{MaybeValue,Completion,Tick,Work,consume};
                type Worker is { outside: &Int };
                implement Work for Worker {
                    fn read(&mut self, _clock: &mut Tick) -> MaybeValue<Int> { MaybeValue.Pending }
                }
                fn recover(outside: &Int) -> &Int {
                    match consume(Worker { outside }) {
                        Completion.Waiting(worker) => worker.outside,
                        Completion.Finished(_) => panic("expected pending"),
                    }
                }
                fn main() -> Int {
                    let first = 41;
                    let second = 32;
                    *recover(&first) + *recover(&second)
                }
            "#;
            let mut consumer = parse(client);
            let mut checker = TypeChecker::new_with_core(Shared::new(metadata.clone()).into_arc());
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
            checker.set_current_module_path("archive.client");
            checker.register_stdlib_types_for_module(&consumer);
            let failed = errors(&mut checker, client);
            assert!(
                failed.is_empty() && checker.diagnostics().iter().all(|d| !d.is_error()),
                "ordinary imported program: {failed:#?} {:?}",
                checker.diagnostics()
            );
            checker.commit_resolved_call_targets(&mut consumer);
            let mut output = VbcCodegen::with_config(CodegenConfig::new("archive.client"));
            import_program(&mut output, &consumer, &decoded);
            output.collect_unit_declarations(&[&consumer]).unwrap();
            output
                .compile_unit_items(&[&consumer], verum_vbc::codegen::ItemFailurePolicy::Strict)
                .unwrap();
            let linked = output.finalize_module_from_state().unwrap();
            let program = verum_vbc::serialize::serialize_module(&linked).unwrap();
            let restored = verum_vbc::deserialize::deserialize_module_validated(&program).unwrap();
            for image in [linked, restored] {
                let entry = image.find_function_by_name("archive.client.main").unwrap();
                let mut vm =
                    verum_vbc::interpreter::Interpreter::try_new_validated(image.into()).unwrap();
                vm.run_global_ctors().unwrap();
                assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
            }
        }

        let mut unchecked_default = body.clone();
        let driver = unchecked_default
            .types
            .iter_mut()
            .filter_map(|ty| ty.source_declaration.as_mut())
            .find(|ty| ty.name.as_str() == "Driver")
            .expect("provider protocol");
        let verum_ast::TypeDeclBody::Protocol(protocol) = &mut driver.body else {
            unreachable!()
        };
        let finish = protocol
            .items
            .iter_mut()
            .find_map(|item| match &mut item.kind {
                verum_ast::decl::ProtocolItemKind::Function { decl, .. }
                    if decl.name.as_str() == "finish" =>
                {
                    Some(decl)
                }
                _ => None,
            })
            .unwrap();
        assert_eq!(checked_consumed_applications(finish), Some([].as_slice()));
        // Both producers register the selected default header. Only the
        // executable producer lowers the inherited body.
        let inherited = body.functions.iter().find(|method| {
            method.parent_type
                .and_then(|id| body.get_type(id))
                .and_then(|owner| body.get_string(owner.name))
                .is_some_and(|name| name.rsplit('.').next() == Some("Both"))
                && method.source_signature.as_ref() == Some(&*finish)
        }).expect("Both.finish must retain the declaration of Driver.finish");
        assert_eq!(inherited.bytecode_length == 0, interface);
        finish
            .generic_where_clause
            .as_mut()
            .unwrap()
            .predicates
            .retain(|p| {
                !matches!(
                    p.kind,
                    verum_ast::ty::WherePredicateKind::ConsumedApplications(_)
                )
            });
        let missing = verum_ast::source_signature::validate_published_source_type_declaration(driver)
            .expect_err("the older default does not attest preservation of its receiver");
        assert!(missing.contains("mutating consumed-receiver"), "{missing}");
        let runtime = verum_vbc::serialize::serialize_module(&unchecked_default).unwrap();
        verum_vbc::deserialize::deserialize_module_validated(&runtime).expect("executable program");
        let archive = verum_vbc::serialize::serialize_archive_member(&unchecked_default).unwrap();
        let incomplete = verum_vbc::deserialize::deserialize_module_validated(&archive).unwrap();
        let error = publish(&incomplete).expect_err("the older consuming default requires source validation");
        // Removing the proof only from Driver.finish separates its header
        // from the inherited declaration before the interface is published.
        assert!(
            error.contains("archive.equalities.Both.finish lacks its declaration-owned implementation header"),
            "interface={interface}: {error}"
        );

        let signature = metadata
            .functions
            .get(&"archive.equalities.consume".into())
            .unwrap()
            .source_signature
            .as_ref()
            .unwrap();
        assert!(signature.body.is_none());
        assert_eq!(
            checked_consumed_applications(signature),
            Some(std::slice::from_ref(&condition))
        );
        for eager in [false, true] {
            for (accepts, client) in [(true, scalar), (true, retained), (false, writing)] {
                let imports = "mount archive.equalities.{MaybeValue,Completion,Tick,Work,consume};";
                let failures = consumer_errors(&metadata, &format!("{imports}\n{client}"), eager);
                if accepts {
                    assert!(failures.is_empty(), "interface={interface} eager={eager}: {failures:#?}");
                } else {
                    assert!(failures.iter().any(|e| e.starts_with("E312 ")),
                        "interface={interface} eager={eager}: {failures:#?}");
                }
            }
        }
    }
}

fn associated_consumption_source() -> &'static str {
    r#"
        module archive.equalities;
        public type MaybeValue<T> is Pending | Ready(T);
        public type Completion<F,V> is Waiting(F) | Finished(V);
        public type Tick is { public step: Int };
        public type Work is protocol {
            type Value;
            fn read(&mut self, clock:&mut Tick)->MaybeValue<Self.Value>;
        };
        public type Driver is protocol {
            type Value;
            fn read_inner(&mut self)->MaybeValue<Self.Value>;
            fn finish(mut self)->Completion<Self,Self.Value> {
                match self.read_inner() {
                    MaybeValue.Ready(value)=>Completion.Finished(value),
                    MaybeValue.Pending=>Completion.Waiting(self),
                }
            }
        };
        public type Both<F> is {work:F, clock:Tick};
        implement<F:Work> Driver for Both<F> {
            type Value=F.Value;
            fn read_inner(&mut self)->MaybeValue<F.Value> {self.work.read(&mut self.clock)}
        }
        public fn consume<F:Work>(work:F)->Completion<F,F.Value> {
            with_driver(Both{work:work,clock:Tick{step:1}})
        }
        public fn with_driver<F:Work>(driver:Both<F>)->Completion<F,F.Value> {
            match driver.finish() {
                Completion.Finished(value)=>Completion.Finished(value),
                Completion.Waiting(pending)=>Completion.Waiting(pending.work),
            }
        }
    "#
}

#[test]
fn a_consuming_application_checks_an_associated_output_across_a_declaration_interface() {
    use verum_ast::ItemKind;
    use verum_ast::source_signature::checked_consumed_applications;
    use verum_ast::ty::{ConsumedApplicationCondition, ConsumedApplicationPart as Part};
    let source = associated_consumption_source();
    let source = format!("{source}\n{}", borrowed_slot_applications::provider("F.Value", false));
    let source = source.as_str();
    let mut ast = parse(source);
    let mut checker = TypeChecker::with_minimal_context();
    checker.set_current_module_path(OWNER);
    checker.register_primitives();
    let failed = errors(&mut checker, source);
    assert!(failed.is_empty(), "declaring provider: {failed:#?}");
    assert!(
        !checker.diagnostics().iter().any(|d| d.is_error()),
        "{:?}",
        checker.diagnostics()
    );
    checker.commit_resolved_call_targets(&mut ast);
    let condition = ConsumedApplicationCondition {
        receiver: List::from_iter([
            Part::Parameter(0),
            Part::Nominal {
                owner: "archive.equalities.Both".into(),
                arguments: 1,
            },
        ]),
        protocol: "archive.equalities.Driver".into(),
        method: "finish".into(),
        arguments: 0,
    };
    let provider = ast
        .items
        .iter()
        .find_map(|i| match &i.kind {
            ItemKind::Function(function) if function.name.name.as_str() == "consume" => {
                Some(function)
            }
            _ => None,
        })
        .unwrap();
    assert_eq!(
        checked_consumed_applications(provider),
        Some(std::slice::from_ref(&condition))
    );
    {
        let interface = true;
        let body = VbcCodegen::with_config(CodegenConfig::new(OWNER))
            .collect_declaration_interface(&[&ast])
            .unwrap();
        let metadata = publish(&body).unwrap();
        borrowed_slot_applications::check_clients(&metadata, true);
        let signature = metadata
            .functions
            .get(&"archive.equalities.consume".into())
            .unwrap()
            .source_signature
            .as_ref()
            .unwrap();
        assert!(signature.body.is_none());
        assert_eq!(
            checked_consumed_applications(signature),
            Some(std::slice::from_ref(&condition))
        );
        let owned = metadata.functions.get(&"archive.equalities.with_driver".into()).unwrap()
            .source_signature.as_ref().unwrap();
        assert!(owned.body.is_none());
        assert_eq!(checked_consumed_applications(owned), Some(std::slice::from_ref(&condition)));
        let mut incomplete = owned.clone();
        incomplete.generic_where_clause.as_mut().unwrap().predicates.retain(|p|
            !matches!(p.kind, verum_ast::ty::WherePredicateKind::ConsumedApplications(_)));
        assert!(verum_ast::source_signature::validate_published_source_signature(&incomplete, false)
            .expect_err("an owned nominal input can have a conditional consuming result")
            .contains("applied consuming"));
        for eager in [false, true] {
            let prefix = "mount archive.equalities.{MaybeValue,Completion,Tick,Work,consume}; type Selected is {value:Int};";
            let allowed = format!(
                "{prefix} implement Work for Selected {{type Value=Int; fn read(&mut self, clock:&mut Tick)->MaybeValue<Int> {{MaybeValue.Ready(self.value)}} }} fn inspect()->Int {{ match consume(Selected{{value:73}}) {{Completion.Finished(n)=>n,_=>0,}} }}"
            );
            let rejected = format!(
                "{prefix} implement Work for Selected {{type Value=&Int; fn read(&mut self, clock:&mut Tick)->MaybeValue<&Int> {{MaybeValue.Ready(&self.value)}} }} fn escape()->&Int {{ match consume(Selected{{value:73}}) {{Completion.Finished(n)=>n,_=>panic(\"pending\"),}} }}"
            );
            let retained = r#"
                mount archive.equalities.{MaybeValue,Completion,Tick,Work,consume};
                type Selected is { outside:&Int };
                implement Work for Selected {
                    type Value=&Int;
                    fn read(&mut self, clock:&mut Tick)->MaybeValue<&Int> {MaybeValue.Ready(self.outside)}
                }
                fn inspect(outside:&Int)->&Int {match consume(Selected{outside}) {
                    Completion.Finished(number)=>number, _=>panic("waiting"),
                }}
            "#;
            let from_clock = rejected.replace("&self.value", "&clock.step");
            let stored_errors = consumer_errors(&metadata, retained, eager);
            assert!(
                stored_errors.is_empty(),
                "eager={eager} external referent: {stored_errors:?}"
            );
            let clock_errors = consumer_errors(&metadata, &from_clock, eager);
            assert!(
                clock_errors.iter().any(|e| e.starts_with("E312 ")),
                "eager={eager} temporary clock: {clock_errors:?}"
            );
            let good = consumer_errors(&metadata, &allowed, eager);
            let bad = consumer_errors(&metadata, &rejected, eager);
            assert!(
                good.is_empty(),
                "interface={interface} eager={eager} owned: {good:#?}"
            );
            assert!(
                bad.iter().any(|e| e.starts_with("E312 ")),
                "interface={interface} eager={eager} borrowed: {bad:#?}"
            );
        }
    }
}

#[test]
fn borrowed_protocol_method_with_a_generic_callable_publishes() {
    let provider = r#"
        module archive.equalities;
        public type Apply is protocol {
            fn apply<F: fn(Int) -> Int>(&mut self, f: F) -> Int { f(73) }
        };
    "#;
    let client = r#"
        module archive.client;
        mount archive.equalities.Apply;
        type Number is ();
        implement Apply for Number {}
        fn identity(value: Int) -> Int { value }
        fn run(input: &mut Number) -> Int { input.apply(identity) }
    "#;
    for interface in [true, false] {
        let bytes = verum_vbc::serialize::serialize_module(&produce(provider, interface)).unwrap();
        let module = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        let metadata = publish(&module).unwrap();
        for eager in [false, true] {
            let errors = consumer_errors(&metadata, client, eager);
            assert!(
                errors.is_empty(),
                "interface={interface} eager={eager}: {errors:?}"
            );
        }
    }
}

#[test]
fn non_declaration_static_init_spawn_and_proof_items_publish_and_preserve_controls() {
    let source = r#"
        module archive.equalities;
        static mut REGISTRY: Int = 7;
        public fn launch(seed: Int) -> Int {
            let _ = spawn { seed + 1 };
            seed
        }
        public fn launch_generic<T>(seed: T) -> Int {
            let _ = spawn { let _ = seed; 1 };
            0
        }
        public theorem trivial(x: Int) -> Bool proof by auto;
        public axiom apply_ax<A, B>(f: fn(A) -> B, x: &A) -> B;
    "#;
    let ast = parse(source);
    let mut generator = VbcCodegen::with_config(CodegenConfig::new(OWNER));
    let raw = generator.compile_module(&ast).expect("compile static + spawn + proof module");
    let bytes = verum_vbc::serialize::serialize_module(&raw).unwrap();
    let module = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();

    let ctor_id = module
        .global_ctors
        .first()
        .map(|(id, _)| *id)
        .expect("static initializer in global_ctors");
    let ctor_name = module
        .get_string(module.get_function(ctor_id).unwrap().name)
        .unwrap()
        .to_string();
    let spawn_fn = module
        .functions
        .iter()
        .find(|f| {
            module
                .get_string(f.name)
                .is_some_and(|n| n.contains("$spawn$"))
        })
        .expect("spawn helper function");
    let spawn_name = module.get_string(spawn_fn.name).unwrap().to_string();

    let metadata = publish(&module).unwrap_or_else(|e| panic!("expected valid publication: {e}"));
    // Neither startup initializers nor spawn helpers may leak into CoreMetadata.
    assert!(
        metadata
            .functions
            .values()
            .all(|f| f.name.as_str() != ctor_name && f.name.as_str() != spawn_name),
        "internal helpers leaked into metadata"
    );

    // Negative control 1: removing a static initializer from global_ctors
    // strips its explicit non-declaration role and must be rejected.
    let mut missing_ctor_role = module.clone();
    missing_ctor_role.global_ctors.clear();
    assert!(
        publish(&missing_ctor_role)
            .unwrap_err()
            .contains("declaration-owned source signature"),
        "orphan __tls_init without global_ctors role must be rejected"
    );

    // Negative control 2: forging a global_ctor role on a parameterized
    // declaration after stripping its source header must be rejected.
    let mut forged_ctor = module.clone();
    let launch_id = forged_ctor
        .functions
        .iter_mut()
        .find(|f| {
            f.source_signature
                .as_ref()
                .is_some_and(|s| s.name.name == "launch")
        })
        .map(|f| {
            f.source_signature = None;
            f.declaration_identity = None;
            f.id
        })
        .unwrap();
    forged_ctor.global_ctors.push((launch_id, 65535));
    assert!(
        publish(&forged_ctor)
            .unwrap_err()
            .contains("declaration-owned source signature"),
        "forged global_ctor on parameterized fn must be rejected"
    );

    // Negative control 3: tampering with a generic spawn helper's type_params
    // so it disagrees with its Spawn instruction's lexical_types must be rejected.
    let mut bad_spawn = module.clone();
    let generic_spawn = bad_spawn
        .functions
        .iter_mut()
        .find(|f| {
            module
                .get_string(f.name)
                .is_some_and(|n| n.contains("launch_generic$spawn$"))
        })
        .expect("generic spawn helper");
    assert!(!generic_spawn.type_params.is_empty());
    generic_spawn.type_params.clear();
    // The archive loader verifies this linkage before source publication.
    let error = publish(&bad_spawn).expect_err("spawn with a missing lexical parameter");
    assert!(
        error.contains("spawn witness count differs from target declaration"),
        "wrong rejection for a mismatched spawn helper: {error}"
    );
}

#[test]
fn bodyless_registered_intrinsics_publish_sound_evidence_and_reject_forged_prototypes() {
    let provider = r#"
        module archive.equalities;
        public type Copy is protocol {};
        public type Hash is protocol {};
        public type Eq is protocol {};
        public type Context is ();
        public type Poll<T> is Ready(T) | Pending;
        public type Future is protocol {
            type Output;
            fn poll(&mut self, cx: &mut Context) -> Poll<Self.Output>;
        };
        public type JoinHandle<T> is { value: T };
        public type ExecutorHandle is { id: Int };
        public type PanicInfo is { msg: Text };
        public type Result<T, E> is Ok(T) | Err(E);
        public type RawScriptEngine is (*const Byte);
        public type RawScriptOutcome is (*const Byte);
        public type List<T> is { item: T };
        public type Map<K, V> is { key: K, value: V };
        @intrinsic("volatile_load")
        public fn volatile_load<T: Copy>(ptr: *volatile T) -> T;
        @intrinsic("volatile_store")
        public fn volatile_store<T: Copy>(ptr: *volatile mut T, value: T);
        @intrinsic("catch_unwind")
        public fn catch_unwind<T>(f: fn() -> T) -> Result<T, PanicInfo>;
        @intrinsic("catch_unwind")
        public fn catch_unwind_generic<T, F: fn() -> T>(f: F) -> Result<T, PanicInfo>;
        @intrinsic("catch_unwind")
        public async fn catch_unwind_async<T>(f: async fn() -> T) -> Result<T, PanicInfo>;
        @intrinsic("script_engine_call_args")
        public fn script_engine_call_args<T>(engine: RawScriptEngine, source: Text, fn_name: Text, args: List<T>) -> RawScriptOutcome;
        @intrinsic("script_global_map")
        public fn script_global_map<K: Hash + Eq, V>(name: Text) -> Map<K, V>;
        @intrinsic("script_set_map")
        public fn script_set_map<K: Hash + Eq, V>(name: Text, value: Map<K, V>);
        @intrinsic("async_spawn")
        public fn spawn_with_env<F: Future>(future: F) -> JoinHandle<F.Output>;
        @intrinsic("async_executor_spawn")
        public fn executor_spawn<F: Future>(executor: &ExecutorHandle, future: F) -> JoinHandle<F.Output>;
        @intrinsic("async_block_on")
        public fn executor_block_on<F: Future>(future: F) -> F.Output;
    "#;
    let module = produce(provider, false);
    let metadata = publish(&module)
        .unwrap_or_else(|e| panic!("registered bodyless intrinsics should publish: {e}"));
    // Verify executor_block_on retained its Future.poll borrowed-parameter obligation.
    let block_on_sig = metadata
        .functions
        .values()
        .find(|f| f.name.as_str() == "executor_block_on" || f.name.ends_with(".executor_block_on"))
        .and_then(|f| f.source_signature.as_ref())
        .expect("executor_block_on source_signature");
    let borrowed = verum_ast::source_signature::checked_borrowed_parameter_results(block_on_sig)
        .expect("executor_block_on must carry checked_borrowed_parameter_results");
    assert!(
        borrowed.iter().any(|c| c.method == "poll" && c.protocol == "core.async.future.Future"),
        "executor_block_on must record Future.poll obligation: {borrowed:?}"
    );

    // Negative control 1: unregistered/unrelated @intrinsic cannot synthesize evidence.
    let forged = r#"
        module archive.equalities;
        public type Word is protocol {};
        @intrinsic("size_of")
        public fn forged_load<T: Word>(address: *volatile T) -> T;
    "#;
    let forged_module = produce(forged, false);
    assert!(
        publish(&forged_module)
            .unwrap_err()
            .contains("lacks checked result mutator requirements"),
        "unrelated intrinsic must not obtain volatile_load mutator clearance"
    );

    // Negative control 2: mismatched pointee on volatile_load must still be refused.
    let bad_pointee = r#"
        module archive.equalities;
        public type Word is protocol {};
        @intrinsic("volatile_load")
        public fn bad_load<T: Word>(address: *volatile Int) -> T;
    "#;
    let bad_pointee_module = produce(bad_pointee, false);
    assert!(
        publish(&bad_pointee_module)
            .unwrap_err()
            .contains("lacks checked result mutator requirements"),
        "mismatched pointee volatile_load must not obtain mutator clearance"
    );
}

#[test]
fn every_stdlib_proof_item_produces_valid_published_source_signature() {
    use verum_ast::ItemKind;
    use verum_ast::decl::FunctionDecl;
    use verum_ast::source_signature;

    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../core");
    let mut stack = vec![root.clone()];
    let mut parsed_modules = Vec::new();
    let empty_bindings = verum_common::OrderedMap::new();
    let mut pure_outputs = source_signature::NominalPureOutputs::new(&empty_bindings, false);
    while let Some(dir) = stack.pop() {
        let Ok(entries) = std::fs::read_dir(&dir) else { continue };
        for entry in entries.flatten() {
            let path = entry.path();
            if path.is_dir() {
                stack.push(path);
                continue;
            }
            if path.extension().and_then(|e| e.to_str()) != Some("vr") {
                continue;
            }
            let Ok(text) = std::fs::read_to_string(&path) else { continue };
            let Ok(module) =
                verum_fast_parser::FastParser::new().parse_module_str(&text, verum_ast::FileId::new(0))
            else {
                continue;
            };
            let rel = path.strip_prefix(&root).unwrap_or(&path);
            let owner = format!(
                "core.{}",
                rel.with_extension("")
                    .to_string_lossy()
                    .replace('/', ".")
            );
            parsed_modules.push((path, owner, module));
        }
    }
    for (_, owner, module) in &parsed_modules {
        for item in &module.items {
            if let ItemKind::Type(ty) = &item.kind {
                let key = verum_common::qualified_name::qualify_module_name(owner, ty.name.as_str());
                pure_outputs.add(key, ty);
            }
        }
    }
    let mut checked = 0usize;
    let mut failures = Vec::new();
    for (path, owner, module) in &parsed_modules {
        for item in &module.items {
            let (name, visibility, generics, params, return_type, span) = match &item.kind {
                ItemKind::Theorem(t) | ItemKind::Lemma(t) | ItemKind::Corollary(t) => (
                    &t.name,
                    &t.visibility,
                    &t.generics,
                    &t.params,
                    t.return_type.as_ref(),
                    t.span,
                ),
                ItemKind::Axiom(a) => (
                    &a.name,
                    &a.visibility,
                    &a.generics,
                    &a.params,
                    a.return_type.as_ref(),
                    a.span,
                ),
                _ => continue,
            };
            checked += 1;
            let mut sig = FunctionDecl {
                visibility: visibility.clone(),
                is_async: false,
                is_meta: false,
                stage_level: 0,
                is_pure: false,
                is_generator: false,
                is_cofix: false,
                is_unsafe: false,
                is_transparent: false,
                extern_abi: verum_common::Maybe::None,
                is_variadic: false,
                name: name.clone(),
                generics: generics.clone(),
                params: params.clone(),
                return_type: return_type.cloned().into(),
                throws_clause: verum_common::Maybe::None,
                std_attr: verum_common::Maybe::None,
                contexts: verum_common::List::new(),
                generic_where_clause: verum_common::Maybe::None,
                meta_where_clause: verum_common::Maybe::None,
                decreases: verum_common::List::new(),
                requires: verum_common::List::new(),
                ensures: verum_common::List::new(),
                attributes: verum_common::List::new(),
                body: verum_common::Maybe::None,
                span,
            };
            if source_signature::needs_checked_receiver_results(&sig) {
                source_signature::set_checked_receiver_results(&mut sig, &[]);
            }
            if source_signature::needs_checked_callable_results(&sig)
                || source_signature::needs_pure_callable_results(&sig)
            {
                source_signature::set_checked_callable_results(&mut sig, &[]);
            }
            if source_signature::needs_checked_consumed_results(&sig) {
                source_signature::set_checked_consumed_results(&mut sig, &[]);
                source_signature::set_checked_borrowed_parameter_results(&mut sig, &[]);
            }
            if !source_signature::borrowed_callback_parameters(&sig).is_empty() {
                source_signature::set_checked_borrowed_callback_results(&mut sig, &[]);
            }
            if source_signature::needs_checked_consumed_results(&sig)
                || source_signature::needs_checked_slot_applications(&sig)
            {
                source_signature::set_checked_consumed_applications(&mut sig, &[]);
            }
            if !source_signature::result_mutator_parameters(&sig).is_empty() {
                source_signature::set_checked_receiver_writes(
                    &mut sig,
                    source_signature::ReceiverWriteContract::default(),
                );
            }
            source_signature::set_pure_write_evidence(
                &mut sig,
                source_signature::PureWriteEvidence::Output,
            );
            if let Err(err) = source_signature::validate_published_source_signature(&sig, false) {
                failures.push(format!("{}:{}: {err}", path.display(), name.name));
            }
            if let Err(err) = pure_outputs.check(owner, &sig, None, false) {
                failures.push(format!("{}:{} (pure-outputs): {err}", path.display(), name.name));
            }
        }
    }
    assert!(checked > 500, "expected >500 stdlib proof items, checked {checked}");
    assert!(failures.is_empty(), "proof signature validation failures ({}/{}):\n{}", failures.len(), checked, failures.join("\n"));
}

#[path = "fixtures/named_callable_inputs.rs"]
mod named_callable_inputs;

#[path = "fixtures/pure_callable_indices.rs"]
mod pure_callable_indices;

#[path = "fixtures/scoped_parameter_borrows.rs"]
mod scoped_parameter_borrows;
