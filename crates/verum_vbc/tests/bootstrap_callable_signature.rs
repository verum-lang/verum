#![cfg(feature = "codegen")]
use verum_common::List;
use verum_fast_parser::Parser;
use verum_vbc::{
    codegen::{CodegenConfig, CodegenErrorKind, CodegenResult, VbcCodegen},
    module::VbcModule,
    types::{TypeId, TypeRef},
};

fn parse(text: &str) -> verum_ast::Module {
    Parser::new(text).parse_module().expect("source")
}
fn producer() -> (VbcModule, VbcCodegen) {
    let source = parse(
        r#"
module alpha.adapters;
type Unused is { data: Int };
public type Payload is { value: Int };
public type Stage<T> is { value: T };
public type Wrapped<I,F> is { owner: I, callback: F };
implement<T> Stage<T> {
 public fn transform<R, F: fn(T) -> R>(self, f: F) -> Wrapped<Self,F> { Wrapped { owner: self, callback: f } }
}
implement<I,F> Wrapped<I,F> { public fn finish<C>(self) -> C { C.default() } }
"#,
    );
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("alpha"));
    let module = cg.compile_module(&source).expect("producer");
    (module, cg)
}

// As in stdlib_bootstrap, import headers and layouts before the nominal pass.
// Only that pass may assign consumer-local type IDs to imported declarations.
fn import_declarations(cg: &mut VbcCodegen, producer: &VbcCodegen) {
    cg.import_protocol_declarations(&producer.export_protocols());
    cg.import_type_layouts(&producer.export_type_layouts());
    cg.import_type_field_names(&producer.export_type_field_names());
}

fn consumer() -> (VbcModule, VbcCodegen) {
    let (provider, exported) = producer();
    let source = parse(
        r#"
module consumer;
mount alpha.adapters.{Stage,Payload};
fn probe(stage: Stage<Payload>) -> Int { stage.transform(|x| x).finish<Int>() }
"#,
    );
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("consumer"));
    cg.import_functions(&exported.export_functions());
    import_declarations(&mut cg, &exported);
    cg.import_bootstrap_nominal_dependencies(&[&source], &[&provider])
        .expect("nominal boundary");
    cg.collect_unit_declarations(&[&source])
        .expect("declarations");
    let module = cg.compile_function_bodies(&source).expect("consumer");
    (module, cg)
}
fn nominal(module: &VbcModule, name: &str) -> TypeRef {
    TypeRef::Concrete(
        module
            .types
            .iter()
            .find(|t| module.strings.get(t.name) == Some(name))
            .expect(name)
            .id,
    )
}
#[test]
fn bootstrap_callable_parameters_have_consumer_nominal_identity() {
    let (module, _) = consumer();
    let closure = module
        .functions
        .iter()
        .find(|f| {
            module
                .strings
                .get(f.name)
                .is_some_and(|s| s.contains("$closure$"))
        })
        .expect("closure");
    assert_eq!(closure.params[1].type_ref, nominal(&module, "Payload"));
    assert_eq!(closure.return_type, nominal(&module, "Payload"));
}
#[test]
fn bootstrap_method_result_and_callable_bindings_remain_structural() {
    let (module, _) = consumer();
    let mut pc = 0;
    let mut found = List::new();
    while pc < module.bytecode.len() {
        if let verum_vbc::instruction::Instruction::CallG {
            func_id, type_args, ..
        } = verum_vbc::bytecode::decode_instruction(&module.bytecode, &mut pc).expect("decode")
        {
            if module.band_reference_name(func_id) == Some("alpha.adapters.Wrapped.finish") {
                found.push(type_args);
            }
        }
    }
    let TypeRef::Concrete(stage) = nominal(&module, "Stage") else {
        panic!("stage")
    };
    let payload = nominal(&module, "Payload");
    let expected = vec![
        TypeRef::Instantiated {
            base: stage,
            args: vec![payload.clone()],
        },
        TypeRef::Function {
            is_async: false,
            params: vec![payload.clone()],
            return_type: Box::new(payload),
            contexts: Default::default(),
        },
        TypeRef::Concrete(TypeId::INT),
    ];
    assert_eq!(found.as_slice(), &[expected]);
}

fn default_producer(owner: &str) -> (VbcModule, VbcCodegen) {
    let source=parse(&r#"
module alpha.adapters;
type Unused is { data: Int };
public type Payload is { value: Int };
public type Wrapped<I,F> is { owner: I, callback: F };
public type Transform is protocol {
 type Item;
 fn transform<R,F: fn(Self.Item) -> R>(self,f:F) -> Wrapped<Self,F> { Wrapped { owner:self,callback:f } }
};
public type Stage<T> is { value:T };
implement<T> Transform for Stage<T> { type Item=T; }
"#.replace("alpha",owner));
    let mut producer = VbcCodegen::with_config(CodegenConfig::new(owner));
    // Match stdlib_bootstrap: default methods precede the per-file body pass.
    producer
        .collect_unit_declarations(&[&source])
        .expect("collect provider");
    producer.resolve_pending_imports();
    producer
        .compile_pending_default_methods()
        .expect("defaults");
    producer
        .compile_items_into_state(&source)
        .expect("provider items");
    let provider = producer.finalize_module_from_state().expect("provider");
    (provider, producer)
}

#[test]
fn staged_default_method_exports_its_compilation_unit_identity() {
    let (provider, producer) = default_producer("alpha");
    let descriptor = provider
        .functions
        .iter()
        .find(|f| provider.strings.get(f.name) == Some("alpha.adapters.Stage.transform"))
        .expect("default method");
    assert_eq!(
        descriptor
            .origin_module
            .and_then(|id| provider.get_string(id)),
        Some("alpha.adapters"),
        "inherited method must retain the source module of its implementation"
    );
    let exported = producer.export_functions();
    assert_eq!(exported["alpha.adapters.Stage.transform"].id, descriptor.id);
    assert!(!exported.contains_key("alpha.Stage.transform"));
}

#[test]
fn staged_default_method_remaps_only_its_source_owned_signature_in_both_orders() {
    let (alpha, ac) = default_producer("alpha");
    let (beta, bc) = default_producer("beta");
    let mut ar = ac.export_functions();
    let mut br = bc.export_functions();
    // Bootstrap's global allocator is independent of archive-local dense IDs.
    for info in ar.values_mut().filter(|info| info.id.0 < 100_000) {
        info.id.0 += 1000;
    }
    for info in br.values_mut().filter(|info| info.id.0 < 100_000) {
        info.id.0 += 2000;
    }
    let caller =
        parse("module consumer; mount alpha.adapters.Stage; fn probe(x:Stage<Int>)->Int { 0 }");
    for reverse in [false, true] {
        let mut cg = VbcCodegen::with_config(CodegenConfig::new("consumer"));
        for registry in if reverse { [&ar, &br] } else { [&br, &ar] } {
            cg.import_functions(registry);
        }
        for producer in if reverse { [&ac, &bc] } else { [&bc, &ac] } {
            import_declarations(&mut cg, producer);
        }
        let beta_before = cg.ctx_mut().functions["beta.adapters.Stage.transform"]
            .return_type
            .clone();
        cg.import_bootstrap_nominal_dependencies(
            &[&caller],
            &if reverse {
                [&alpha, &beta]
            } else {
                [&beta, &alpha]
            },
        )
        .expect("import");
        let alpha_info = cg.ctx_mut().functions["alpha.adapters.Stage.transform"].clone();
        assert_eq!(
            cg.ctx_mut().functions["beta.adapters.Stage.transform"].return_type,
            beta_before,
            "foreign source-pool metadata must not be rewritten"
        );
        assert!(
            !cg.ctx_mut()
                .archive_fn_param_types
                .contains_key(&br["beta.adapters.Stage.transform"].id.0),
            "unselected sibling is not certified in consumer pool"
        );
        let carried = cg.ctx_mut().archive_fn_param_types[&alpha_info.id.0].clone();
        let generic = cg.ctx_mut().archive_fn_parameter_generics[&alpha_info.id.0].clone();
        cg.collect_unit_declarations(&[&caller])
            .expect("declarations");
        let module = cg.compile_function_bodies(&caller).expect("caller");
        let TypeRef::Concrete(stage) = nominal(&module, "Stage") else {
            panic!("stage")
        };
        let TypeRef::Concrete(wrapped) = nominal(&module, "Wrapped") else {
            panic!("wrapped")
        };
        assert_ne!(
            nominal(&alpha, "Stage"),
            nominal(&module, "Stage"),
            "the pin must cross different source and consumer numeric IDs"
        );
        let owner = TypeRef::Instantiated {
            base: stage,
            args: vec![TypeRef::Generic(verum_vbc::types::TypeParamId(0))],
        };
        assert_eq!(
            alpha_info.return_type,
            Some(TypeRef::Instantiated {
                base: wrapped,
                args: vec![
                    owner.clone(),
                    TypeRef::Generic(verum_vbc::types::TypeParamId(2))
                ]
            })
        );
        assert_eq!(carried[0], owner);
        assert!(matches!(&carried[1], TypeRef::Function { params, .. }
                if matches!(params.as_slice(), [TypeRef::AssociatedProjection { base, assoc, .. }]
                    if **base == owner && assoc == "Item")));
        assert_eq!(generic[1], Some(verum_vbc::types::TypeParamId(2)));
    }
}

fn projected_consumer(
    extra: &str,
    associated: &str,
    target: &str,
    actual: &str,
) -> CodegenResult<VbcModule> {
    let source = parse(&format!(
        r#"
module alpha.adapters;
public type Payload is {{ value:Int }};
public type Envelope<T> is {{ value:T }};
public type Stage<T> is {{ value:T }};
public type Wrapped<I,F> is {{ owner:I, callback:F }};
public type Transform is protocol {{
 type {associated};
 fn transform<R,F:fn(Self.{associated})->R>(self,f:F)->Wrapped<Self,F> {{ Wrapped {{owner:self,callback:f}} }}
}};
implement<T> Transform for Stage<T> {{ type {associated}={target}; }}
implement<I,F> Wrapped<I,F> {{ public fn finish<C>(self)->C {{ C.default() }} }}
{extra}
"#
    ));
    let mut producer = VbcCodegen::with_config(CodegenConfig::new("alpha"));
    producer
        .collect_unit_declarations(&[&source])
        .expect("provider declarations");
    producer.resolve_pending_imports();
    producer.compile_pending_default_methods()?;
    producer
        .compile_items_into_state(&source)
        .expect("provider bodies");
    let provider = producer.finalize_module_from_state().expect("provider");
    let caller = parse(&format!(
        "module consumer; mount alpha.adapters.{{Stage,Payload}}; fn probe(stage:{actual})->Int {{ stage.transform(|x|x).finish<Int>() }}"
    ));
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("consumer"));
    cg.import_functions(&producer.export_functions());
    import_declarations(&mut cg, &producer);
    cg.import_bootstrap_nominal_dependencies(&[&caller], &[&provider])
        .expect("nominal boundary");
    cg.collect_unit_declarations(&[&caller])?;
    cg.compile_function_bodies(&caller)
}
fn callable(module: &VbcModule) -> &verum_vbc::module::FunctionDescriptor {
    module
        .functions
        .iter()
        .find(|f| {
            module
                .strings
                .get(f.name)
                .is_some_and(|n| n.contains("$closure$"))
        })
        .expect("closure")
}
fn finish_witness(module: &VbcModule) -> List<TypeRef> {
    let mut pc = 0;
    while pc < module.bytecode.len() {
        if let verum_vbc::instruction::Instruction::CallG {
            func_id, type_args, ..
        } = verum_vbc::bytecode::decode_instruction(&module.bytecode, &mut pc).expect("decode")
        {
            if module.band_reference_name(func_id) == Some("alpha.adapters.Wrapped.finish") {
                return type_args.into();
            }
        }
    }
    panic!("finish witness")
}
#[test]
fn default_associated_callable_parameter_reaches_the_following_method() {
    let module =
        projected_consumer("", "Item", "T", "Stage<Payload>").expect("identity projection");
    let payload = nominal(&module, "Payload");
    assert_eq!(callable(&module).params[1].type_ref, payload);
    assert_eq!(callable(&module).return_type, payload);
    assert_eq!(
        finish_witness(&module)[1],
        TypeRef::Function {
            is_async: false,
            params: vec![payload.clone()],
            return_type: Box::new(payload),
            contexts: Default::default()
        }
    );
}
#[test]
fn arbitrary_nested_associated_binding_does_not_depend_on_iterator_names() {
    let module = projected_consumer("", "Argument", "Envelope<T>", "Stage<Payload>")
        .expect("nested projection");
    let TypeRef::Concrete(base) = nominal(&module, "Envelope") else {
        panic!("envelope")
    };
    let expected = TypeRef::Instantiated {
        base,
        args: vec![nominal(&module, "Payload")],
    };
    assert_eq!(callable(&module).params[1].type_ref, expected);
    assert_eq!(callable(&module).return_type, expected);
    assert!(
        matches!(&finish_witness(&module)[1],TypeRef::Function{params,..} if params==&[expected])
    );
}
#[test]
fn ambiguous_associated_binding_cannot_certify_a_callable() {
    let extra = "public type Other is protocol { type Item; }; implement<T> Other for Stage<T> { type Item=Int; }";
    let err = projected_consumer(extra, "Item", "T", "Stage<Payload>")
        .expect_err("two incompatible Item declarations cannot select first");
    assert_eq!(err.context.as_deref(), Some("in function probe"));
    assert!(
        matches!(&err.kind, CodegenErrorKind::TypeInference(message)
            if message.contains("conflicting source argument evidence for `f` (argument 2)")
                && message.contains("AssociatedProjection")
                && message.contains("assoc: \"Item\"")),
        "{err:?}"
    );
}

#[test]
fn malformed_owner_arity_cannot_partially_instantiate_projection() {
    let err = projected_consumer("", "Item", "T", "Stage<Payload,Int>")
        .expect_err("Stage takes exactly one argument");
    assert_eq!(
        err.context.as_deref(),
        Some("nominal application of 'alpha.adapters.Stage'")
    );
    assert!(
        matches!(&err.kind, CodegenErrorKind::InvalidSourceSignature(message)
            if message == "nominal application has 2 arguments for 1 declared parameters"),
        "{err:?}"
    );
}

#[test]
fn recursive_associated_binding_is_rejected_in_the_inherited_default() {
    let err = projected_consumer("", "Item", "Self.Item", "Stage<Payload>")
        .expect_err("Item cannot be defined in terms of itself");
    assert!(
        err.context
            .as_deref()
            .is_some_and(|ctx| ctx.starts_with("in inherited default Stage.transform ")),
        "{err:?}"
    );
    assert!(
        matches!(&err.kind, CodegenErrorKind::InvalidSourceSignature(message)
            if message == "cyclic declared type equality"),
        "{err:?}"
    );
}

#[test]
fn protocol_defaults_instantiate_callback_bounds_before_method_bodies_exist() {
    let source = parse(r#"
        module consumer;
        type State is Idle | Active;
        type Feed<T> is { item: T };
        type Probe is { state: State };
        type Inspect is protocol {
            fn read(&self) -> Feed<State>;
            fn active(&self) -> Bool { self.read().test(|item| item is Active) }
        };
        implement Inspect for Probe {
            fn read(&self) -> Feed<State> { Feed { item: self.state } }
        }
        implement<T> Feed<T> {
            fn test<F: fn(T) -> Bool>(self, f: F) -> Bool { f(self.item) }
        }
    "#);
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("consumer"));
    cg.collect_unit_declarations(&[&source]).unwrap();
    cg.resolve_pending_imports();
    cg.compile_default_methods_with_policy(verum_vbc::codegen::ItemFailurePolicy::Strict).unwrap();
    let module = cg.finalize_module_from_state().unwrap();
    let closure = module.functions.iter().find(|f| module.get_string(f.name)
        .is_some_and(|name| name.contains("active$closure$"))).expect("default's predicate");
    assert_eq!(closure.params[1].type_ref, nominal(&module, "State"));
}

// A blanket's for-type is a binder for the nominal receiver. Its default
// method uses Item from the protocol hierarchy, even when another protocol
// on the destination type declares a different member named Item.
fn imported_blanket_consumer(arg: &str, extra: &str, bootstrap: bool) -> CodegenResult<()> {
    use verum_vbc::{FunctionId, codegen::ItemFailurePolicy};
    let source = parse(&format!(
        r#"
module alpha;
public type Source is protocol {{ type Item; }};
public type Derived is protocol extends Source {{
    fn combine<R, F: fn(Self.Item) -> R>(self, f: F) -> Int {{ 73 }}
}};
implement<S: Source> Derived for S {{}}
public type Cell<T> is {{ v: T }};
implement<T> Source for Cell<T> {{ type Item = T; }}
{extra}
"#
    ));
    let caller = parse(&format!(
        r#"
module client;
mount alpha.{{Cell, Source, Derived}};
fn accept(n: {arg}) -> Int {{ 1 }}
fn run() -> Int {{
    let c: Cell<Int> = Cell {{ v: 3 }};
    c.combine(accept)
}}
"#
    ));
    let mut producer = VbcCodegen::with_config(CodegenConfig::new("alpha"));
    let built = producer.compile_module(&source)?;
    let bytes = verum_vbc::serialize::serialize_module(&built).unwrap();
    let module = verum_vbc::deserialize::deserialize_module(&bytes).unwrap();
    let imports = producer.export_functions();
    let mut client = VbcCodegen::with_config(CodegenConfig::new("client"));
    client.initialize();
    if bootstrap {
        client.import_functions(&imports);
        import_declarations(&mut client, &producer);
        client.import_bootstrap_nominal_dependencies(&[&caller], &[&module])?;
    } else {
        let mut remap = verum_common::Map::new();
        for f in &module.functions {
            let owner = f
                .origin_module
                .and_then(|id| module.get_string(id))
                .unwrap_or(&module.name);
            let name =
                verum_vbc::module::qualify_module_name(owner, module.get_string(f.name).unwrap());
            let id = FunctionId(f.id.0 + 5000);
            let mut info = imports[&name].clone();
            info.id = id;
            client.ctx_mut().register_function(name, info);
            client.record_archive_function_descriptor(&module, f, id);
            remap.insert(f.id.0, id);
        }
        client.import_archive_module_types(&module);
        client.check_source_declaration_error()?;
        let count = client.merge_archive_function_bodies(&module, &remap.into_iter().collect());
        client.check_source_declaration_error()?;
        assert_eq!(count, module.functions.len());
    }
    client.collect_unit_declarations(&[&caller])?;
    client.compile_unit_items(&[&caller], ItemFailurePolicy::Strict)?;
    client.check_source_declaration_error()?;
    // Bootstrap compiles against a declaration-only dependency. Executable
    // assembly also needs the selected body supplied by the runtime archive.
    if !bootstrap {
        let module = client.finalize_module()?;
        let id = module.find_function_by_name("client.run").unwrap();
        let mut vm = verum_vbc::interpreter::Interpreter::try_new_validated(module.into()).unwrap();
        assert_eq!(vm.execute_function(id).unwrap().try_as_i64(), Some(73));
    }
    Ok(())
}

#[test]
fn imported_blanket_callback_uses_the_declaring_superprotocol() {
    let sibling = "public type Other is protocol { type Item; }; implement<T> Other for Cell<T> { type Item = Bool; }";
    for extra in ["", sibling] {
        for bootstrap in [false, true] {
            imported_blanket_consumer("Int", extra, bootstrap).expect("source member");
            let err = imported_blanket_consumer("Bool", extra, bootstrap)
                .expect_err("a sibling associated type cannot certify the callback");
            assert!(
                matches!(&err.kind,CodegenErrorKind::TypeInference(text)
                if text.contains("conflicting source argument evidence for `f`")),
                "{err:?}"
            );
        }
    }
}
