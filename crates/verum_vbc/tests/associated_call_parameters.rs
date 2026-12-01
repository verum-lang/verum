//! A call's declaring protocol owns the member in both parameter and result.
use verum_fast_parser::Parser;
use verum_vbc::codegen::{CodegenConfig, CodegenError, ItemFailurePolicy, VbcCodegen};
use verum_vbc::interpreter::Interpreter;
use verum_vbc::module::VbcModule;
use verum_vbc::{deserialize::deserialize_module_validated, serialize::serialize_module};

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
