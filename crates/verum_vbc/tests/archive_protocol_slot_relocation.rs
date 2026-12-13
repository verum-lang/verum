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
