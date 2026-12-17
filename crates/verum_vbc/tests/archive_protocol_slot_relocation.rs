//! Archive-local method IDs cannot authorize a different implementation.
#![cfg(feature = "codegen")]
use verum_common::Map;
use verum_fast_parser::Parser;
use verum_vbc::{
    FunctionId, Instruction, TypeRef, VbcModule,
    codegen::VbcCodegen,
    instruction::{Reg, RegRange},
    mono::{InstantiationGraph, discover_call_instantiations},
    types::TypeId,
};

fn wire(module: &VbcModule) -> VbcModule {
    let bytes = verum_vbc::serialize::serialize_module(module).unwrap();
    verum_vbc::deserialize::deserialize_module(&bytes).unwrap()
}

fn produce() -> VbcModule {
    let source = Parser::new(
        r#"
        module sample;
        type Step is protocol { fn advance(&mut self) -> Int; };
        type Cursor<T> is { value: T };
        implement Step for Cursor<Int> { fn advance(&mut self) -> Int { 11 } }
        implement Step for Cursor<UInt64> { fn advance(&mut self) -> Int { 73 } }
        fn step<T: Step>(cursor: &mut T) -> Int { cursor.advance() }
    "#,
    )
    .parse_module()
    .unwrap();
    wire(&VbcCodegen::new().compile_module(&source).unwrap())
}

fn import(module: &VbcModule, omit: Option<FunctionId>) -> VbcModule {
    let mut consumer = VbcCodegen::new();
    consumer.import_archive_module_types(module);
    let ids: Map<_, _> = module
        .functions
        .iter()
        .filter(|f| Some(f.id) != omit)
        .map(|f| (f.id.0, FunctionId(4000 + f.id.0)))
        .collect();
    assert!(consumer.merge_archive_function_bodies(module, &ids.into()) > 0);
    wire(&consumer.finalize_module_from_state().unwrap())
}

fn cursor(module: &VbcModule) -> TypeId {
    module
        .types
        .iter()
        .find(|ty| module.get_string(ty.name) == Some("Cursor"))
        .unwrap()
        .id
}

fn binding(module: &VbcModule, argument: TypeId) -> Result<FunctionId, verum_common::Text> {
    let receiver = TypeRef::instantiated(cursor(module), [TypeRef::Concrete(argument)]);
    let method = module.strings.lookup("dyn:sample.Step.advance").unwrap();
    let instructions = [
        Instruction::BindMethodReceiver {
            type_ref: receiver.clone(),
        },
        Instruction::CallM {
            dst: Reg::new(1),
            receiver: Reg::new(0),
            method_id: method.0,
            args: RegRange::new(Reg::new(1), 0),
        },
    ];
    discover_call_instantiations(module, &instructions, 0, &mut InstantiationGraph::new())
        .map_err(|error| verum_common::Text::from(error.to_string()))?;
    let (function, arguments) = module
        .try_bound_method(&receiver, method, 0)
        .unwrap()
        .unwrap();
    assert!(arguments.is_empty());
    assert_eq!(
        module
            .get_function(function)
            .unwrap()
            .source_receiver
            .as_ref(),
        Some(&receiver)
    );
    Ok(function)
}

#[test]
fn explicit_protocol_slots_survive_relocation_per_receiver() {
    let source = produce();
    let imported = import(&source, None);
    for argument in [TypeId::INT, TypeId::U64] {
        let original = source
            .get_function(binding(&source, argument).unwrap())
            .unwrap();
        let body = imported
            .get_function(binding(&imported, argument).unwrap())
            .unwrap();
        assert!(original.source_definition.is_some());
        assert_eq!(body.source_definition, original.source_definition);
        assert!(body.has_source_body && body.has_definition());
    }
    assert!(
        binding(&imported, TypeId::BOOL)
            .unwrap_err()
            .contains("sample.Step.advance")
    );
}

#[test]
fn a_missing_body_or_same_named_sibling_cannot_supply_a_slot() {
    let mut source = produce();
    let signed = binding(&source, TypeId::INT).unwrap();
    let unsigned = binding(&source, TypeId::U64).unwrap();
    assert_ne!(signed, unsigned);
    let partial = import(&source, Some(signed));
    binding(&partial, TypeId::U64).unwrap();
    assert!(
        binding(&partial, TypeId::INT)
            .unwrap_err()
            .contains("sample.Step.advance")
    );

    let id = cursor(&source);
    let owner = source.types.iter_mut().find(|ty| ty.id == id).unwrap();
    let row = owner
        .protocols
        .iter_mut()
        .find(|row| row.methods.first() == Some(&signed.0))
        .unwrap();
    row.methods[0] = unsigned.0;
    let corrupted = import(&source, None);
    assert!(
        binding(&corrupted, TypeId::INT)
            .unwrap_err()
            .contains("sample.Step.advance")
    );
    let owner = corrupted.get_type(cursor(&corrupted)).unwrap();
    let original = source
        .get_function(signed)
        .unwrap()
        .source_definition
        .unwrap();
    let row = owner
        .protocols
        .iter()
        .find(|row| {
            row.application.as_ref().map(|head| head.scope) == original.implementation_scope
        })
        .unwrap();
    assert!(row.methods.is_empty() || row.methods[0] == u32::MAX);
}


#[test]
fn inherited_slot_requires_both_the_protocol_default_and_its_materialized_body() {
    let source = Parser::new(r#"
        module sample;
        type Step is protocol {
            fn seed(&self) -> Int;
            fn advance(&self) -> Int { self.seed() }
        };
        type Cursor is { value: Int };
        implement Step for Cursor { fn seed(&self) -> Int { self.value } }
        type Sibling is { value: Int };
        implement Step for Sibling { fn seed(&self) -> Int { self.value } }
        fn step<T: Step>(cursor: &T) -> Int { cursor.advance() }
    "#).parse_module().unwrap();
    let source = wire(&VbcCodegen::new().compile_module(&source).unwrap());
    let select = |module: &VbcModule| {
        let selector = module.strings.lookup("dyn:sample.Step.advance").unwrap();
        module.try_bound_method(&TypeRef::Concrete(cursor(module)), selector, 0)
    };
    let (own, _) = select(&source).unwrap().unwrap();
    let imported = import(&source, None);
    let (selected, arguments) = select(&imported).unwrap().unwrap();
    assert!(arguments.is_empty());
    assert_eq!(
        imported.get_function(selected).unwrap().source_definition,
        source.get_function(own).unwrap().source_definition,
    );
    let refuses = |module: &VbcModule| assert!(select(module).is_err());
    refuses(&import(&source, Some(own)));

    let owner = cursor(&source);
    let sibling = source.find_function_by_name("sample.Sibling.advance").unwrap();
    let mut swapped = source.clone();
    let row = swapped.types.iter_mut().find(|ty| ty.id == owner).unwrap()
        .protocols.iter_mut().find(|row| row.methods.get(1) == Some(&own.0)).unwrap();
    let protocol = row.protocol;
    row.methods[1] = sibling.0;
    refuses(&import(&swapped, None));

    let mut changed = source.clone();
    changed.get_function_mut(own).unwrap().source_definition.as_mut().unwrap()
        .implementation_scope = Some([7; 32]);
    refuses(&import(&changed, None));

    let mut abstract_member = source;
    let declaration = abstract_member.types.iter_mut().find(|ty| ty.id.0 == protocol.0)
        .unwrap().source_declaration.as_mut().unwrap();
    let verum_ast::decl::TypeDeclBody::Protocol(body) = &mut declaration.body else { unreachable!() };
    body.declared_default_methods.clear();
    refuses(&import(&abstract_member, None));
}

#[test]
fn implicit_iteration_keeps_the_relocated_generic_method_without_mounting_its_name() {
    use verum_vbc::codegen::{CodegenConfig, ItemFailurePolicy};

    let source = Parser::new(
        r#"
        module core.base.iterator;
        public type Maybe<T> is None | Some(T);
        public type Iterator is protocol {
            type Item;
            fn next(&mut self) -> Maybe<Self.Item>;
        };
        public type IntoIterator is protocol {
            type Item;
            type IntoIter: Iterator<Item = Self.Item>;
            fn into_iter(self) -> Self.IntoIter;
        };
        public type Cursor<T> is { item: T };
        implement<T> Iterator for Cursor<T> {
            type Item = T;
            fn next(&mut self) -> Maybe<T> { Maybe.None }
        }
        implement<T> IntoIterator for Cursor<T> {
            type Item = T;
            type IntoIter = Cursor<T>;
            fn into_iter(self) -> Cursor<T> { self }
        }
        public type Source<T> is { public cursor: Cursor<T> };
        "#,
    )
    .parse_module()
    .unwrap();
    let mut producer = VbcCodegen::with_config(CodegenConfig::new("core.base.iterator"));
    let provider = wire(&producer.compile_module(&source).unwrap());
    let method = provider
        .functions
        .iter()
        .find(|function| {
            function.has_source_body
                && function
                    .declaration_identity
                    .as_ref()
                    .and_then(|identity| provider.get_string(identity.source_name))
                    == Some("into_iter")
        })
        .unwrap();
    let id = FunctionId(4000 + method.id.0);
    let client = Parser::new(
        r#"
        module client;
        mount core.base.iterator.Source;
        fn into_iter(value: Int) -> Int { value }
        fn consume(source: Source<Int>) {
            for item in source.cursor { let _ = item; }
        }
        "#,
    )
    .parse_module()
    .unwrap();

    for omit in [false, true] {
        let mut consumer = VbcCodegen::with_config(CodegenConfig::new("client"));
        consumer.import_archive_module_types(&provider);
        let ids: Map<_, _> = provider
            .functions
            .iter()
            .filter(|f| !omit || f.id != method.id)
            .map(|f| (f.id.0, FunctionId(4000 + f.id.0)))
            .collect();
        assert!(consumer.merge_archive_function_bodies(&provider, &ids.into()) > 0);
        consumer.check_source_declaration_error().unwrap();
        consumer.collect_unit_declarations(&[&client]).unwrap();
        assert!(consumer.ctx_mut().lookup_function_by_id(id).is_none());
        let result = consumer.compile_unit_items(&[&client], ItemFailurePolicy::Strict);
        if omit {
            let error = result.unwrap_err();
            assert!(error.to_string().contains("no into_iter body"), "{error}");
            continue;
        }
        result.unwrap();
        assert!(
            consumer
                .ctx_mut()
                .functions
                .values()
                .all(|info| info.id != id)
        );
        let linked = wire(&consumer.finalize_module_from_state().unwrap());
        let caller = linked.find_function_by_name("client.consume").unwrap();
        let descriptor = linked.get_function(caller).unwrap();
        let start = descriptor.bytecode_offset as usize;
        let code = verum_vbc::bytecode::decode_instructions(
            &linked.bytecode[start..start + descriptor.bytecode_length as usize],
        )
        .unwrap();
        assert!(
            code.iter().any(|op| matches!(op,
                Instruction::CallG { func_id, type_args, .. }
                    if type_args.as_slice() == [TypeRef::Concrete(TypeId::INT)]
                        && linked.get_function(FunctionId(*func_id))
                            .is_some_and(|f| f.source_definition == method.source_definition)
            )),
            "{code:?}"
        );
    }
}
