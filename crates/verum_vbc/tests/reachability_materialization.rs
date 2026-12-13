//! Analysis controls only: no native ABI or foreign function is executed here.
use verum_common::List;
use verum_vbc::instruction::{Instruction, Reg, RegRange};
use verum_vbc::module::{FunctionDescriptor, FunctionId, VbcModule};
use verum_vbc::reachability;
use verum_vbc::types::{TypeDescriptor, TypeId, TypeKind, TypeRef};

const RECORD: TypeId = TypeId(700);

fn call(id: u32) -> Instruction {
    Instruction::Call {
        dst: Reg(0),
        func_id: id,
        args: RegRange { start: Reg(0), count: 0 },
    }
}

fn fixture() -> VbcModule {
    let mut module = VbcModule::new("materialized_receiver".into());
    for (name, instructions) in [
        ("main", List::new()),
        ("foreign.Gadget.tick", List::from_iter([call(3)])),
        ("foreign.make_gadget", List::new()),
        ("method_dependency", List::new()),
        ("foreign.Gadget.uncalled", List::new()),
        ("dead_function", List::new()),
    ] {
        let mut function = FunctionDescriptor::new(module.intern_string(name));
        function.id = FunctionId(module.functions.len() as u32);
        function.register_count = 1;
        function.instructions = Some(instructions.into());
        module.functions.push(function);
    }
    let mut descriptor = TypeDescriptor::default();
    descriptor.id = RECORD;
    descriptor.name = module.intern_string("foreign.Gadget");
    descriptor.kind = TypeKind::Record;
    module.types.push(descriptor);
    module.functions[1].parent_type = Some(RECORD);
    module.functions[1].source_receiver = Some(TypeRef::Concrete(RECORD));
    module.functions[4].parent_type = Some(RECORD);
    let method = module.intern_string("tick");
    module.functions[0].instructions = Some(List::from_iter([Instruction::CallM {
        dst: Reg(0),
        receiver: Reg(0),
        method_id: method.0,
        args: RegRange { start: Reg(0), count: 0 },
    }]).into());
    module
}

fn assert_callm_closure(module: &VbcModule) {
    let reached = reachability::analyze(module).unwrap();
    assert!(reached.reachable_ids.contains(&1), "record method must remain a CallM candidate");
    assert!(reached.reachable_ids.contains(&3), "candidate body dependencies must be followed");
    assert!(!reached.reachable_ids.contains(&4), "a method with an uncalled name is not a root");
    assert!(!reached.reachable_ids.contains(&5), "an unrelated function is not a root");
    assert!(!reached.reachable_type_ids.contains(&RECORD.0), "this fixture has no local construction");
}

#[test]
fn conservative_callm_keeps_never_constructed_record_methods() {
    // Restore the original T0392 oracle through today's analysis entry point.
    // The receiver is unknown to this function-level walk. An absent New is
    // not proof that a record cannot arrive through a parameter or foreign ABI.
    assert_callm_closure(&fixture());
}

#[test]
fn a_declared_record_return_does_not_require_local_construction() {
    let mut module = fixture();
    let producer = &mut module.functions[2];
    producer.instructions = None;
    producer.return_type = TypeRef::Concrete(RECORD);
    producer.semantic_return = Some(TypeRef::Concrete(RECORD));
    module.functions[0].instructions.as_mut().unwrap().insert(0, call(2));
    assert_callm_closure(&module);
    assert!(reachability::analyze(&module).unwrap().reachable_ids.contains(&2));
}

fn named_call(qualifier: &str, arity: u8, prefix: Option<Instruction>) -> VbcModule {
    use verum_fast_parser::Parser;
    use verum_vbc::codegen::VbcCodegen;
    let source = r#"
        type First is { number: Int };
        type Second is { number: Int };
        implement First { fn tick(&self) -> Int { self.number } }
        implement Second { fn tick(&self) -> Int { self.number + 1 } }
        fn invoke(x: &First) -> Int { x.tick() }
    "#;
    let ast = Parser::new(source).parse_module().unwrap();
    let mut image = VbcCodegen::new().compile_module(&ast).unwrap();
    let id = image.find_function_by_name("invoke").unwrap();
    let method = image.intern_string(qualifier);
    let mut body = List::new();
    if let Some(instruction) = prefix {
        body.push(instruction);
    }
    body.push(Instruction::CallM {
        receiver: Reg(0),
        method_id: method.0,
        dst: Reg(1),
        args: RegRange {
            start: Reg(0),
            count: arity,
        },
    });
    body.push(Instruction::Ret { value: Reg(1) });
    let descriptor = image.get_function_mut(id).unwrap();
    descriptor.instructions = Some(body.into());
    image
}

fn assert_named_call(image: &VbcModule, exact: bool) {
    let caller = image.find_function_by_name("invoke").unwrap();
    let first = image.find_function_by_name("First.tick").unwrap();
    let other = image.find_function_by_name("Second.tick").unwrap();
    let result = reachability::analyze_with_roots(image, &[caller.0]).unwrap();
    assert!(
        result.reachable_ids.contains(&first.0),
        "{:?}",
        result.reachable_names
    );
    assert_eq!(
        result.reachable_ids.contains(&other.0),
        !exact,
        "{:?}",
        result.reachable_names
    );
    assert_eq!(result.called_method_names.contains("tick"), !exact);
}

#[test]
fn an_exact_instance_without_sidecars_follows_the_same_body_as_native_lowering() {
    for previous in [None, Some(Instruction::Nop)] {
        let image = named_call("First.tick", 0, previous);
        assert!(image.source_instance_method("First.tick", 0).is_some());
        assert_named_call(&image, true);
    }
}

#[test]
fn a_bare_dynamic_or_incomplete_selector_remains_conservative() {
    for (selector, count) in [
        ("tick", 0),
        ("dyn:First.tick", 0),
        ("First.tick", 1),
        ("foreign.First.tick", 0),
    ] {
        assert_named_call(&named_call(selector, count, None), false);
    }
    let mut image = named_call("First.tick", 0, None);
    let id = image.find_function_by_name("First.tick").unwrap();
    image.get_function_mut(id).unwrap().source_receiver = None;
    assert_named_call(&image, false);
}

#[test]
fn unresolved_receiver_evidence_cannot_be_bypassed_by_a_qualified_selector() {
    let witness = Instruction::BindMethodReceiver {
        type_ref: TypeRef::Generic(verum_vbc::types::TypeParamId(0)),
    };
    assert_named_call(&named_call("First.tick", 0, Some(witness)), false);
}
