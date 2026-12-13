//! An inapplicable default leaves an empty slot in the interface and producer.
#![cfg(feature = "codegen")]
use verum_common::{Map, Text};
use verum_fast_parser::Parser;
use verum_vbc::{
    FunctionId, TypeRef, VbcModule,
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    deserialize::deserialize_module,
    serialize::serialize_module,
    types::{TypeDescriptor, TypeId},
};

const SOURCE: &str = r#"
module sample;
public type Step is protocol {
   type Item;
   fn advance(&mut self) -> Int;
   fn status(&self) -> Int { 4 }
   fn optional<T>(&self) -> Int where Self.Item = &T { 5 }
};
public type Cursor<T> is { value:T };
implement Step for Cursor<Int> {
    type Item = Int;
    fn advance(&mut self) -> Int { 11 }
}
implement Step for Cursor<UInt64> {
    type Item = UInt64;
    fn advance(&mut self) -> Int { 73 }
}
public fn step<T: Step>(cursor: &mut T) -> Int { cursor.advance() }
"#;

fn cursor(module: &VbcModule) -> &TypeDescriptor {
    module
        .types
        .iter()
        .find(|ty| module.get_string(ty.name) == Some("Cursor"))
        .unwrap()
}

fn produce(stale: bool) -> VbcModule {
    let source = Parser::new(SOURCE).parse_module().unwrap();
    let sources = [("sample", &source)];
    let mut declarations = VbcCodegen::with_config(CodegenConfig::new("core"));
    let mut interface = declarations
        .collect_owned_declaration_interface(&sources)
        .unwrap();
    let exported = declarations.export_function_view();
    let mut registry = Map::new();
    for f in &interface.functions {
        if f.parent_type.is_none() || !f.has_source_body {
            continue;
        }
        let owner = f
            .origin_module
            .and_then(|id| interface.get_string(id))
            .unwrap();
        let name = interface.get_string(f.name).unwrap();
        let key = verum_vbc::module::qualify_module_name(owner, name);
        let mut forward = (*exported.get(&Text::from(key.as_str())).unwrap()).clone();
        forward.id = FunctionId(verum_vbc::stub_ranges::STAGE1_BASE - registry.len() as u32);
        forward.callable_signature = None;
        forward.return_type = None;
        forward.yield_type = None;
        registry.insert(key, forward);
    }
    let id = cursor(&interface).protocols[0].methods[0];
    if stale {
        // The scope, name, signature and receiver still agree. Only the
        // witness for the selected method's source input has changed.
        let f = interface.get_function_mut(FunctionId(id)).unwrap();
        f.source_definition.as_mut().unwrap().digest[0] ^= 1;
    }
    let mut producer = VbcCodegen::with_config(CodegenConfig::new("sample"));
    producer.import_functions(&registry.into());
    producer.import_protocol_declarations(&declarations.export_protocols());
    producer
        .import_owned_bootstrap_nominal_dependencies_with_resolver(&sources, &[&interface], |_| {
            None
        })
        .unwrap();
    producer.collect_owned_unit_declarations(&sources).unwrap();
    producer.resolve_pending_imports();
    producer
        .compile_default_methods_with_policy(ItemFailurePolicy::Strict)
        .unwrap();
    producer
        .compile_owned_unit_items(&sources, ItemFailurePolicy::Strict)
        .unwrap();
    producer.finalize_module_from_state().unwrap()
}

fn select(module: &VbcModule, item: TypeId) -> Result<FunctionId, Text> {
    let receiver = TypeRef::instantiated(cursor(module).id, [TypeRef::Concrete(item)]);
    let selector = module.strings.lookup("dyn:sample.Step.advance").unwrap();
    let (id, args) = module.try_bound_method(&receiver, selector, 0)?.unwrap();
    assert!(args.is_empty());
    let function = module.get_function(id).unwrap();
    assert_eq!(function.source_receiver.as_ref(), Some(&receiver));
    assert!(function.has_definition());
    Ok(id)
}

#[test]
fn shared_inapplicable_default_does_not_keep_forward_slots_alive() {
    let source = produce(false);
    let restored = deserialize_module(&serialize_module(&source).unwrap()).unwrap();
    for module in [source, restored] {
        let rows = &cursor(&module).protocols;
        assert_eq!(rows.len(), 2);
        for row in rows {
            assert_eq!(row.methods.len(), 3);
            assert!(
                module
                    .get_function(FunctionId(row.methods[1]))
                    .unwrap()
                    .has_definition()
            );
            assert_eq!(row.methods[2], u32::MAX);
        }
        let signed = select(&module, TypeId::INT).unwrap();
        let unsigned = select(&module, TypeId::U64).unwrap();
        assert_ne!(signed, unsigned);
        assert!(
            select(&module, TypeId::BOOL)
                .unwrap_err()
                .contains("sample.Step.advance")
        );
    }
}

#[test]
fn differing_source_definition_cannot_be_pruned_as_a_forward() {
    let module = produce(true);
    assert_eq!(cursor(&module).protocols.len(), 3);
    let error = select(&module, TypeId::INT).unwrap_err();
    assert!(error.contains("no local definition"), "{error}");
}

#[test]
fn an_unknown_slot_cannot_be_ignored_beside_a_valid_row() {
    let mut module = produce(false);
    let id = cursor(&module).id;
    let receiver = module.types.iter_mut().find(|ty| ty.id == id).unwrap();
    let mut forged = receiver.protocols[0].clone();
    forged.methods[0] = verum_vbc::stub_ranges::STAGE1_BASE - 10_000;
    receiver.protocols.insert(0, forged);
    let error = select(&module, TypeId::INT).unwrap_err();
    assert!(error.contains("no local definition"), "{error}");
}
