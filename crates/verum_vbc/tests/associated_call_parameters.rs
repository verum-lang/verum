//! A call's declaring protocol owns the member in both parameter and result.
use verum_fast_parser::Parser;
use verum_vbc::codegen::{CodegenConfig, CodegenError, ItemFailurePolicy, VbcCodegen};
use verum_vbc::interpreter::Interpreter;
use verum_vbc::module::VbcModule;
use verum_vbc::{deserialize::deserialize_module_validated, serialize::serialize_module};

#[test]
fn closed_equations_are_selected_by_both_protocol_arguments() {
    use verum_vbc::associated_types::resolve_projection;
    use verum_vbc::types::{ProtocolApplication, ProtocolId, TypeId, TypeRef};

    let api = Parser::new(r#"module applied.api;
        public type For<Input, Key> is protocol {
            type Part;
            fn part(&self) -> Self.Part;
        };
    "#).parse_module().unwrap();
    let client = Parser::new(r#"module applied.client;
        mount applied.api.For;
        type Packet is { n: Int };
        type Reader is {};
        type Open is {};
        implement For<Int, Int> for Reader {
            type Part = Int;
            fn part(&self) -> Int { 42 }
        }
        implement For<Int, Bool> for Reader {
            type Part = Packet;
            fn part(&self) -> Packet { Packet { n: 23 } }
        }
        implement<T> For<Int, T> for Open { type Part = Int; fn part(&self) -> Int { 5 } }
    "#).parse_module().unwrap();
    let units = [("applied.client", &client), ("applied.api", &api)];
    let mut compiler = VbcCodegen::with_config(CodegenConfig::new("applied.client"));
    compiler.initialize();
    compiler.collect_owned_unit_declarations(&units).unwrap();
    compiler.resolve_pending_imports();
    compiler.compile_owned_unit_items(&units, ItemFailurePolicy::Strict).unwrap();
    let source = compiler.finalize_module().unwrap();
    let wire = deserialize_module_validated(&serialize_module(&source).unwrap()).unwrap();

    for mut module in [source, wire] {
        let id = |name| module.types.iter().find(|ty| {
            module.get_string(ty.name).and_then(|n| n.rsplit('.').next()) == Some(name)
        }).unwrap().id;
        let reader = TypeRef::Concrete(id("Reader"));
        let open = TypeRef::Concrete(id("Open"));
        let packet = TypeRef::Concrete(id("Packet"));
        let protocol = ProtocolId(id("For").0);
        let integer = TypeRef::Concrete(TypeId::I64);
        let boolean = TypeRef::Concrete(TypeId::BOOL);
        let application = |args| ProtocolApplication { protocol, args };
        let ints = application(vec![integer.clone(), integer.clone()]);
        let mixed = application(vec![integer.clone(), boolean.clone()]);
        let reversed = application(vec![boolean, integer.clone()]);
        let resolve = |receiver, qualifier, family_args: &[TypeRef]| {
            resolve_projection(&module, receiver, qualifier, "Part", family_args).unwrap()
        };
        assert_eq!(resolve(&reader, Some(&ints), &[]), Some(integer.clone()));
        assert_eq!(resolve(&reader, Some(&mixed), &[]), Some(packet));
        assert_eq!(resolve(&reader, Some(&reversed), &[]), None);
        assert_eq!(resolve(&reader, None, &[]), None);
        assert_eq!(resolve(&reader, Some(&ints), &[integer]), None);
        assert_eq!(resolve(&open, Some(&ints), &[]), None);

        let owner = module.types.iter_mut().find(|ty| Some(ty.id) == reader.base_type_id()).unwrap();
        let row = owner.protocols.iter_mut().find(|row| row.application.as_ref()
            .is_some_and(|head| head.arguments == mixed.args)).unwrap();
        row.application.as_mut().unwrap().arguments = ints.args.clone();
        assert_eq!(resolve_projection(&module, &reader, Some(&ints), "Part", &[]).unwrap(), None);
    }
}

fn compile_client(client: &str) -> Result<VbcModule, CodegenError> {
    let nominal = Parser::new("module fixture.data; public type Packet<A> is { public item:A };")
        .parse_module()
        .unwrap();
    let families = Parser::new(r#"module fixture.families;
        mount fixture.data.Packet;
        public type First is protocol { type Part; };
        public type Second is protocol { type Part; };
        implement First for Packet<Int> { type Part = Int; }
        implement Second for Packet<Int> { type Part = Bool; }
        public type Owned is protocol { type Part; fn extract(x:Self.Part) -> Int; };
        implement Owned for Packet<Int> { type Part = Packet<Int>; fn extract(x:Packet<Int>) -> Int { x.item } }
        implement Owned for Packet<Bool> { type Part = Bool; fn extract(x:Bool) -> Int { if x { 9 } else { 4 } } }
        public fn extract_owned<T:Owned>(x:T.Part) -> Int { T.extract(x) }
        public fn take_first<T:First>(value:T.Part) -> T.Part { value }
        public fn take_second<T>(value:T.Part) -> T.Part where T:Second { value }
    "#).parse_module().unwrap();
    let consumer = format!(
        "module fixture.app; mount fixture.data.Packet; mount fixture.families.{{take_first, take_second, extract_owned}}; {client}"
    );
    let app = Parser::new(&consumer).parse_module().unwrap();
    let units = [
        ("fixture.app", &app),
        ("fixture.families", &families),
        ("fixture.data", &nominal),
    ];
    let mut compiler = VbcCodegen::with_config(CodegenConfig::new("fixture.app"));
    compiler.initialize();
    compiler.collect_owned_unit_declarations(&units)?;
    compiler.resolve_pending_imports();
    compiler.compile_owned_unit_items(&units, ItemFailurePolicy::Strict)?;
    compiler.finalize_module()
}

#[test]
fn specialized_parameters_use_the_callees_own_associated_member() {
    let source = compile_client(
        r#"fn probe() -> Int {
        let n:Int = take_first<Packet<Int>>(23);
        let flag:Bool = take_second<Packet<Int>>(true);
        if flag { n + 4 } else { 0 }
    }"#,
    )
    .unwrap();
    let wire = deserialize_module_validated(&serialize_module(&source).unwrap()).unwrap();
    for module in [source, wire] {
        let entry = module.find_function_by_name("fixture.app.probe").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(27));
    }
}

#[test]
fn another_protocol_or_specialization_cannot_supply_a_parameter() {
    for expression in [
        "take_first<Packet<Int>>(true)",
        "take_second<Packet<Int>>(23)",
        "take_first<Packet<Bool>>(23)",
    ] {
        let client = format!("fn probe() -> Int {{ let value = {expression}; 27 }}");
        let error = compile_client(&client)
            .expect_err("a different equation cannot prove the argument type");
        assert!(
            error.to_string().contains("argument"),
            "{expression}: {error}"
        );
    }
}

#[test]
fn factory_method_closures_receive_the_selected_associated_witness() {
    let methods = r#"
        mount fixture.families.{First, Second};
        type Runner is {};
        fn packet() -> Packet<Int> { Packet { item: 23 } }
        implement Runner {
            fn first<F, T>(&self, make: fn() -> F) -> Int where type F: First<Part = T> {
                let observe = move || -> Int { let _ = make(); T.size };
                observe()
            }
            fn second<F: Second<Part = T>, T>(&self, make: fn() -> F) -> Int {
                let observe = move || -> Int { let _ = make(); T.size };
                observe()
            }
        }
    "#;
    let program = format!("{methods} fn probe() -> Int {{
        let runner = Runner {{}};
        runner.first(packet) * 10 + runner.second(packet)
    }}");
    let source = compile_client(&program).unwrap();
    let wire = deserialize_module_validated(&serialize_module(&source).unwrap()).unwrap();
    for module in [source, wire] {
        let entry = module.find_function_by_name("fixture.app.probe").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(81));
    }

    let conflict = format!("{methods} fn probe() -> Int {{
        let runner = Runner {{}};
        runner.first<Packet<Int>, Bool>(packet)
    }}");
    assert!(compile_client(&conflict).is_err());
}

#[test]
fn generic_cleanup_uses_only_the_matching_concrete_receiver_equation() {
    let source = compile_client(
        r#"fn probe() -> Int {
        let data: Packet<Int> = Packet { item:32 };
        extract_owned<Packet<Int>>(data) + extract_owned<Packet<Bool>>(true)
    }"#,
    )
    .unwrap();
    let wire = deserialize_module_validated(&serialize_module(&source).unwrap()).unwrap();
    for module in [source, wire] {
        let entry = module.find_function_by_name("fixture.app.probe").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(41));
    }
}

#[test]
fn a_closed_assignment_requires_the_receiver_in_its_declaring_scope() {
    use verum_vbc::associated_types::resolve_projection;
    use verum_vbc::types::{ProtocolApplication, ProtocolId, TypeId, TypeRef};
    let module = compile_client("fn probe() -> Int { 1 }").unwrap();
    let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    for mut module in [module, wire] {
        let named = |leaf: &str| {
            module
                .types
                .iter()
                .find(|ty| {
                    module
                        .get_string(ty.name)
                        .is_some_and(|n| n.rsplit('.').next() == Some(leaf))
                })
                .unwrap()
                .id
        };
        let packet = named("Packet");
        let actual = TypeRef::instantiated(packet, [TypeRef::Concrete(TypeId::I64)]);
        let application = ProtocolApplication {
            protocol: ProtocolId(named("Owned").0),
            args: Default::default(),
        };
        assert_eq!(
            resolve_projection(&module, &actual, Some(&application), "Part", &[]).unwrap(),
            Some(actual.clone())
        );
        let bindings = module
            .declaration_type_bindings
            .get_mut(&verum_common::Text::from("fixture.families"))
            .unwrap();
        let mounted = bindings.insert("Packet".into(), None).flatten().unwrap();
        assert_eq!(
            resolve_projection(&module, &actual, Some(&application), "Part", &[]).unwrap(),
            None
        );
        module
            .declaration_type_bindings
            .get_mut(&verum_common::Text::from("fixture.families"))
            .unwrap()
            .insert("Packet".into(), Some(mounted));
        let ty = module.types.iter_mut().find(|ty| ty.id == packet).unwrap();
        let slot_for = |receiver: &str| {
            ty.protocols
                .iter()
                .position(|row| {
                    if row.protocol != application.protocol {
                        return false;
                    }
                    let declaration = row
                        .source_implementation
                        .as_ref()
                        .unwrap()
                        .declaration()
                        .unwrap();
                    let verum_ast::decl::ImplKind::Protocol { for_type, .. } = declaration.kind
                    else {
                        return false;
                    };
                    verum_ast::pretty::format_type(&for_type) == receiver
                })
                .unwrap()
        };
        let int = slot_for("Packet<Int>");
        let boolean = slot_for("Packet<Bool>");
        ty.protocols[int].source_implementation =
            ty.protocols[boolean].source_implementation.clone();
        assert_eq!(
            resolve_projection(&module, &actual, Some(&application), "Part", &[]).unwrap(),
            None
        );
    }
}

#[test]
fn omitted_associated_assignments_use_the_selected_protocols_own_default() {
    use verum_vbc::associated_types::resolve_projection;
    use verum_vbc::types::{ProtocolApplication, ProtocolId, TypeId, TypeRef};

    let api = Parser::new(r#"
        module fixture.api;
        public type Message is { public n: Int };
        public type Family is protocol { type Part = Message; };
        public type Required is protocol { type Part; };
        public type Eligible is protocol {};
    "#).parse_module().unwrap();
    let shapes = Parser::new(r#"
        module fixture.shapes;
        mount fixture.api.{Family, Required, Eligible};
        type Message is { flag: Bool };
        type First is { n: Int };
        type Changed is { n: Int };
        type Plain is { n: Int };
        type Carrier<T> is { value: T };
        type Conditional<T> is { value: T };
        type Rival is protocol { type Part = Bool; };
        implement Family for First {}
        implement Rival for First {}
        implement Required for First {}
        implement Eligible for First {}
        implement Family for Changed { type Part = Message; }
        implement Family for Carrier<Int> {}
        implement Family for Carrier<Bool> { type Part = Bool; }
        implement<T: Eligible> Family for Conditional<T> {}
    "#).parse_module().unwrap();
    let units = [("fixture.shapes", &shapes), ("fixture.api", &api)];
    let mut compiler = VbcCodegen::with_config(CodegenConfig::new("fixture.shapes"));
    compiler.initialize();
    compiler.collect_owned_unit_declarations(&units).unwrap();
    compiler.resolve_pending_imports();
    compiler.compile_owned_unit_items(&units, ItemFailurePolicy::Strict).unwrap();
    let source = compiler.finalize_module().unwrap();
    let wire = deserialize_module_validated(&serialize_module(&source).unwrap()).unwrap();

    for mut module in [source, wire] {
        let id = |origin: &str, name: &str| {
            module.types.iter().find(|ty| {
                module.get_string(ty.name).and_then(|n| n.rsplit('.').next()) == Some(name)
                    && ty.origin_module.and_then(|m| module.get_string(m)) == Some(origin)
            }).unwrap().id
        };
        let family = ProtocolApplication { protocol: ProtocolId(id("fixture.api", "Family").0), args: vec![] };
        let required = ProtocolApplication { protocol: ProtocolId(id("fixture.api", "Required").0), args: vec![] };
        let canonical = TypeRef::Concrete(id("fixture.api", "Message"));
        let local = |name| TypeRef::Concrete(id("fixture.shapes", name));
        let first = local("First");
        let changed = local("Changed");
        let plain = local("Plain");
        let boolean = TypeRef::Concrete(TypeId::BOOL);
        let carrier = id("fixture.shapes", "Carrier");
        let conditional = id("fixture.shapes", "Conditional");
        let cases = [
            (first.clone(), Some(canonical.clone())),
            (changed.clone(), Some(local("Message"))),
            (plain.clone(), None),
            (TypeRef::instantiated(carrier, [TypeRef::Concrete(TypeId::I64)]), Some(canonical.clone())),
            (TypeRef::instantiated(carrier, [boolean.clone()]), Some(boolean)),
            (TypeRef::instantiated(conditional, [first.clone()]), Some(canonical)),
            (TypeRef::instantiated(conditional, [plain]), None),
        ];
        for (receiver, expected) in cases {
            assert_eq!(resolve_projection(&module, &receiver, Some(&family), "Part", &[]).unwrap(),
                expected, "receiver {receiver:?}");
        }
        assert_eq!(resolve_projection(&module, &first, None, "Part", &[]).unwrap(), None);
        assert_eq!(resolve_projection(&module, &first, Some(&required), "Part", &[]).unwrap(), None);

        // A missing compact equation does not erase the explicit override from source.
        let owner = module.types.iter_mut().find(|ty| Some(ty.id) == changed.base_type_id()).unwrap();
        owner.protocols.iter_mut().find(|row| row.protocol == family.protocol).unwrap().associated_types.clear();
        assert_eq!(resolve_projection(&module, &changed, Some(&family), "Part", &[]).unwrap(), None);

        let part = module.intern_string("Part");
        let owner = module.types.iter_mut().find(|ty| ty.id == carrier).unwrap();
        let inherited = owner.protocols.iter_mut().find(|row| {
            let source = row.source_implementation.as_ref().unwrap().declaration().unwrap();
            let verum_ast::decl::ImplKind::Protocol { for_type, .. } = source.kind else { return false; };
            verum_ast::pretty::format_type(&for_type) == "Carrier<Int>"
        }).unwrap();
        inherited.associated_types.push((part, TypeRef::Concrete(TypeId::BOOL)));
        let specialized = TypeRef::instantiated(carrier, [TypeRef::Concrete(TypeId::I64)]);
        assert_eq!(resolve_projection(&module, &specialized, Some(&family), "Part", &[]).unwrap(), None);
    }
}

#[test]
fn a_checked_receiver_method_preserves_its_implementations_associated_item() {
    fn compile(premise: &str, component: &str) -> Result<VbcModule, CodegenError> {
        let source = format!(r#"
            module fixture.selected;
            type Allowed is protocol {{}};
            type Source is protocol {{ type Element; fn observe(&mut self) -> Int; }};
            type Packet<T> is {{ item: T }};
            implement<T> Source for Packet<T> {premise} {{
                type Element = T;
                fn observe(&mut self) -> Int {{ 0 }}
            }}
            fn selected<T, S: Source<Element = T>>(source: S) -> Int {{ 73 }}
            fn probe() -> Int {{
                let packet: Packet<Int> = Packet {{ item: 7 }};
                selected<{component}, Packet<Int>>(packet)
            }}
        "#);
        let mut module = Parser::new(&source).parse_module().unwrap();
        let implementation = module.items.iter_mut().find_map(|item| match &mut item.kind {
            verum_ast::ItemKind::Impl(implementation) => Some(implementation),
            _ => None,
        }).unwrap();
        verum_ast::source_signature::set_checked_implementation_applications(
            implementation, Default::default(),
        );
        VbcCodegen::with_config(CodegenConfig::new("fixture.selected")).compile_module(&module)
    }
    let source = compile("", "Int").expect("the selected item's declaration applies to every T");
    let wire = deserialize_module_validated(&serialize_module(&source).unwrap()).unwrap();
    for module in [source, wire] {
        let probe = module.find_function_by_name("fixture.selected.probe").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        assert_eq!(vm.execute_function(probe).unwrap().try_as_i64(), Some(73));
    }
    for (premise, component) in [("", "Bool"), ("where type T: Allowed", "Int")] {
        let error = compile(premise, component)
            .expect_err("a method contract cannot override a different item or a missing prerequisite");
        assert!(error.to_string().contains("argument"), "{premise} {component}: {error}");
    }
}

#[test]
fn conditional_impl_with_checked_receiver_contract_proves_associated_item() {
    fn compile(attach_impl: bool, attach_delegated: bool, component: &str) -> Result<VbcModule, CodegenError> {
        let impl_allowed = if attach_impl {
            "implement Allowed for Token {}"
        } else {
            ""
        };
        let source = format!(r#"
            module fixture.conditional_selected;
            type Allowed is protocol {{}};
            type Token is {{ tag: Int }};
            {impl_allowed}
            type Source is protocol {{
                type Element;
                fn observe(&mut self) -> Int;
                fn forward<U>(self, value: U) -> U;
            }};
            type Packet<C> is {{ cancel: C }};
            implement<C: Allowed> Source for Packet<C> {{
                type Element = Int;
                fn observe(&mut self) -> Int {{ 0 }}
                fn forward<U>(self, value: U) -> U {{ value }}
            }}
            fn selected<T, S: Source<Element = T>>(source: S) -> Int {{ 89 }}
            fn probe() -> Int {{
                let packet: Packet<Token> = Packet {{ cancel: Token {{ tag: 1 }} }};
                selected<{component}, Packet<Token>>(packet)
            }}
        "#);
        let mut module = Parser::new(&source).parse_module().unwrap();
        let implementation = module.items.iter_mut().find_map(|item| match &mut item.kind {
            verum_ast::ItemKind::Impl(implementation)
                if matches!(&implementation.kind, verum_ast::decl::ImplKind::Protocol { protocol, .. }
                    if protocol.to_string().ends_with("Source")) => Some(implementation),
            _ => None,
        }).unwrap();
        if attach_delegated {
            verum_ast::source_signature::set_checked_delegated_results(
                implementation, Default::default(),
            );
        } else {
            verum_ast::source_signature::set_checked_implementation_applications(
                implementation, Default::default(),
            );
        }
        VbcCodegen::with_config(CodegenConfig::new("fixture.conditional_selected")).compile_module(&module)
    }

    // Positive controls: both ImplementationReceiverApplications and
    // DelegatedReceiverResults on a conditional `implement<C: Allowed>` must
    // still discharge `C: Allowed` and prove `Packet<Token>.Element == Int`.
    for attach_delegated in [false, true] {
        let source = compile(true, attach_delegated, "Int")
            .expect("conditional impl with checked receiver contract must prove Element = Int");
        let wire = deserialize_module_validated(&serialize_module(&source).unwrap()).unwrap();
        for module in [source, wire] {
            let probe = module.find_function_by_name("fixture.conditional_selected.probe").unwrap();
            let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
            assert_eq!(vm.execute_function(probe).unwrap().try_as_i64(), Some(89));
        }
    }

    // Negative controls: missing `Allowed` impl on `Token` or mismatched
    // associated type `Bool` must still fail closed.
    for (attach_impl, attach_delegated, component) in [
        (false, false, "Int"),
        (false, true, "Int"),
        (true, false, "Bool"),
        (true, true, "Bool"),
    ] {
        let error = compile(attach_impl, attach_delegated, component)
            .expect_err("missing prerequisite or mismatched associated type must fail closed");
        assert!(error.to_string().contains("argument"), "{error}");
    }
}
