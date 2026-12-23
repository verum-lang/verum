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

#[test]
fn native_open_qualified_witness_does_not_seed_bare_dispatch() {
    use verum_vbc::types::TypeParamId;
    let mut module = fixture();
    let open = TypeRef::Generic(TypeParamId(0));
    let produce = |m: &mut VbcModule, selector: &str, ty: TypeRef| {
        let method_id = m.intern_string(selector).0;
        vec![
            Instruction::SetCallWitness {
                type_args: vec![ty],
            },
            Instruction::CallM {
                dst: Reg(0),
                receiver: Reg(0),
                method_id,
                args: RegRange {
                    start: Reg(0),
                    count: 0,
                },
            },
        ]
    };
    let qualified = produce(&mut module, "app.Emitter.tick", open.clone());
    module.functions[0].instructions = Some(qualified.clone());
    assert_callm_closure(&module);
    let native = |m: &VbcModule| reachability::analyze_native_bodies(m, &[0], None).unwrap();
    let reached = native(&module);
    assert!(!reached.reachable_ids.contains(&1));
    assert!(!reached.reachable_ids.contains(&3));
    for (name, ty) in [
        ("tick", open.clone()),
        ("dyn:other.Stream.tick", open),
        ("app.Emitter.tick", TypeRef::Concrete(TypeId::INT)),
    ] {
        let mut calls = qualified.clone();
        calls.extend(produce(&mut module, name, ty));
        module.functions[0].instructions = Some(calls);
        let reached = native(&module);
        assert!(reached.reachable_ids.contains(&1), "{name}");
        assert!(reached.reachable_ids.contains(&3), "{name}");
    }
    let mut calls = qualified;
    calls.push(call(1));
    module.functions[0].instructions = Some(calls);
    assert!(native(&module).reachable_ids.contains(&3));
}

#[test]
fn native_open_binding_never_dispatches_but_alternative_entries_do() {
    use verum_vbc::types::TypeParamId;

    let mut module = fixture();
    let tick = module.functions[0].instructions.as_ref().unwrap()[0].clone();
    let open = TypeRef::Generic(TypeParamId(0));
    let concrete = TypeRef::Concrete(RECORD);
    let binding = Instruction::BindMethodReceiver {
        type_ref: concrete.clone(),
    };
    let check = |m: &mut VbcModule, code: List<Instruction>, keep| {
        m.functions[0].instructions = Some(code.into());
        assert_callm_closure(m);
        let result = reachability::analyze_native_bodies(m, &[0], None).unwrap();
        for id in [1, 3] {
            assert_eq!(result.reachable_ids.contains(&id), keep, "body {id}");
        }
    };

    for bind in [
        Instruction::BindMethodReceiver { type_ref: open.clone() },
        Instruction::BindProtocolReceiver {
            receiver: open.clone(),
            application: concrete.clone(),
        },
        Instruction::BindProtocolReceiver {
            receiver: concrete.clone(),
            application: open.clone(),
        },
    ] {
        check(&mut module, List::from_iter([bind.clone(), tick.clone()]), false);
        check(&mut module, List::from_iter([
            Instruction::TryBegin { handler_offset: 2 }, bind.clone(), tick.clone(),
        ]), true);
        check(&mut module, List::from_iter([bind, tick.clone(), call(1)]), true);
    }
    let witness = Instruction::SetCallWitness {
        type_args: List::from_iter([open]).into(),
    };
    // A jump to the binding bypasses the generic argument. A jump to
    // the argument does not, and a jump to the call bypasses both.
    for (offset, keep) in [(1, false), (2, true), (3, true)] {
        check(&mut module, List::from_iter([
            Instruction::JmpIf { cond: Reg(0), offset },
            witness.clone(),
            binding.clone(),
            tick.clone(),
        ]), keep);
    }
}

#[test]
fn native_callm_alternative_entries_preserve_dispatch() {
    use verum_vbc::types::TypeParamId;
    let mut module = fixture();
    let method_id = module.intern_string("app.Emitter.tick").0;
    let witness = Instruction::SetCallWitness {
        type_args: vec![TypeRef::Generic(TypeParamId(0))],
    };
    let call = Instruction::CallM {
        dst: Reg(0),
        receiver: Reg(0),
        method_id,
        args: RegRange {
            start: Reg(0),
            count: 0,
        },
    };
    let check = |m: &mut VbcModule, body: Vec<Instruction>, expected: bool| {
        m.functions[0].instructions = Some(body);
        let reached = reachability::analyze_native_bodies(m, &[0], None).unwrap();
        for id in [1, 3] {
            assert_eq!(reached.reachable_ids.contains(&id), expected, "id {id}");
        }
    };
    for incoming in [
        Instruction::Jmp { offset: 2 },
        Instruction::JmpIf {
            cond: Reg(0),
            offset: 2,
        },
        Instruction::JmpNot {
            cond: Reg(0),
            offset: 2,
        },
        Instruction::TryBegin { handler_offset: 2 },
        Instruction::Guard { reg: Reg(0), expected_type: 0, deopt_offset: 2 },
        Instruction::CtxProvide { ctx_type: 0, value: Reg(0), body_offset: 2 },
        Instruction::Switch {
            value: Reg(0),
            default_offset: 1,
            cases: vec![(0, 2)],
        },
        Instruction::Switch {
            value: Reg(0),
            default_offset: 2,
            cases: vec![(0, 1)],
        },
    ] {
        check(
            &mut module,
            vec![incoming, witness.clone(), call.clone()],
            true,
        );
    }
    // A back edge to CallM matters even when discovered after the call.
    check(
        &mut module,
        vec![
            Instruction::Jmp { offset: 3 },
            witness.clone(),
            call.clone(),
            Instruction::Jmp { offset: -1 },
        ],
        true,
    );
    // Entering the witness itself does not bypass it.
    check(
        &mut module,
        vec![Instruction::Jmp { offset: 1 }, witness, call],
        false,
    );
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

#[cfg(feature = "codegen")]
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

#[cfg(feature = "codegen")]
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

#[cfg(feature = "codegen")]
#[test]
fn an_exact_instance_without_sidecars_follows_the_same_body_as_native_lowering() {
    for previous in [None, Some(Instruction::Nop)] {
        let image = named_call("First.tick", 0, previous);
        assert!(image.source_instance_method("First.tick", 0).is_some());
        assert_named_call(&image, true);
    }
}

#[cfg(feature = "codegen")]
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

#[cfg(feature = "codegen")]
#[test]
fn unresolved_receiver_evidence_cannot_be_bypassed_by_a_qualified_selector() {
    let witness = Instruction::BindMethodReceiver {
        type_ref: TypeRef::Generic(verum_vbc::types::TypeParamId(0)),
    };
    assert_named_call(&named_call("First.tick", 0, Some(witness)), false);
}

#[test]
fn construction_keeps_drop_but_clone_and_other_methods_require_a_call() {
    use verum_vbc::types::{ProtocolId, ProtocolImpl};

    for allocation in [
        Instruction::New { dst: Reg(0), type_id: RECORD.0, field_count: 0 },
        Instruction::NewG { dst: Reg(0), type_id: RECORD.0, type_args: vec![Reg(0)] },
    ] {
        let mut module = fixture();
        let owner = module.types.iter_mut().find(|ty| ty.id == RECORD).unwrap();
        owner.drop_fn = Some(2);
        owner.clone_fn = Some(5);
        owner.protocols.push(ProtocolImpl {
            source_implementation: None,
            protocol: ProtocolId(701),
            methods: vec![1, 4],
            associated_types: Default::default(),
            application: None,
            protocol_args_text: Default::default(),
            type_param_fn_bounds: Default::default(),
        });

        let clone = module.intern_string("clone");
        module.functions[5].name = module.intern_string("foreign.Gadget.clone");
        module.functions[5].parent_type = Some(RECORD);
        module.functions[5].source_receiver = Some(TypeRef::Concrete(RECORD));
        let body = module.functions[0].instructions.as_mut().unwrap();
        let dispatch = body.pop().unwrap();
        body.push(allocation);
        let built = reachability::analyze(&module).unwrap();
        assert!(built.reachable_type_ids.contains(&RECORD.0));
        assert!(built.reachable_ids.contains(&2), "missing drop glue");
        for id in [1, 3, 4, 5] {
            assert!(!built.reachable_ids.contains(&id), "construction reached {id}");
        }

        // Restoring the original dynamic tick must pull its transitive dependency,
        // while leaving its neighbour in the same protocol table uncalled.
        module.functions[0].instructions.as_mut().unwrap().push(dispatch);
        let called = reachability::analyze(&module).unwrap();
        assert!(called.reachable_ids.contains(&1));
        assert!(called.reachable_ids.contains(&3));
        assert!(!called.reachable_ids.contains(&4));
        assert!(!called.reachable_ids.contains(&5));

        module.functions[0].instructions.as_mut().unwrap().push(Instruction::CallM {
            dst: Reg(0),
            receiver: Reg(0),
            method_id: clone.0,
            args: RegRange { start: Reg(0), count: 0 },
        });
        let cloned = reachability::analyze(&module).unwrap();
        assert!(cloned.reachable_ids.contains(&5));
    }
}

#[test]
fn virtual_call_follows_the_selected_slot_even_for_unconstructed_receivers() {
    use verum_vbc::types::{ProtocolId, ProtocolImpl};

    let mut module = fixture();
    for (receiver, implementation) in [(RECORD, 1), (TypeId(701), 2)] {
        let mut descriptor = TypeDescriptor {
            id: receiver,
            kind: TypeKind::Record,
            ..Default::default()
        };
        for (index, slot) in [4, implementation].into_iter().enumerate() {
            descriptor.protocols.push(ProtocolImpl {
                source_implementation: None,
                protocol: ProtocolId(80 + index as u32),
                methods: vec![5, slot],
                associated_types: Default::default(),
                application: None,
                protocol_args_text: Default::default(),
                type_param_fn_bounds: Default::default(),
            });
        }
        if receiver == RECORD {
            let first = module.types.iter_mut().find(|ty| ty.id == RECORD).unwrap();
            first.protocols = descriptor.protocols;
        } else {
            module.types.push(descriptor);
        }
    }

    module.functions[0].instructions = Some(List::from_single(Instruction::CallV {
        dst: Reg(0),
        receiver: Reg(0),
        vtable_slot: (1 << 16) | 1,
        args: RegRange { start: Reg(0), count: 0 },
    }).into());
    let reach = reachability::analyze(&module).unwrap();
    assert!(reach.reachable_type_ids.is_empty());
    for provider_or_dependency in [1, 2, 3] {
        assert!(reach.reachable_ids.contains(&provider_or_dependency));
    }
    assert!(!reach.reachable_ids.contains(&4), "unrelated protocol");
    assert!(!reach.reachable_ids.contains(&5), "unrelated method slot");
}

// T5381: two implementation modules may extend the same scalar. Neither
// declaration is a reason to instantiate the same method on a different type.
#[cfg(feature = "codegen")]
fn scalar_extensions() -> VbcModule {
    use verum_fast_parser::Parser;
    use verum_vbc::codegen::VbcCodegen;
    let source = r#"
        module one { implement Int { public fn adjust(self) -> Int { self } } }
        module two { implement Int { fn adjust(&self) -> Int { *self } } }
        module wide {
            fn bounded<T>(x: T) -> T { @intrinsic("saturating_add", x, x) }
            implement Int128 { public fn adjust(self) -> Int128 { bounded(self) } }
            implement UInt128 { public fn adjust(self) -> UInt128 { bounded(self) } }
        }
        fn main() -> Int { 0 }
    "#;
    let ast = Parser::new(source).parse_module().unwrap();
    let mut image = VbcCodegen::new().compile_module(&ast).unwrap();
    let method = image.intern_string("Int.adjust");
    let entry = image.find_function_by_name("main").unwrap();
    let body = [
        Instruction::LoadI {
            dst: Reg(0),
            value: 7,
        },
        Instruction::CallM {
            dst: Reg(1),
            receiver: Reg(0),
            method_id: method.0,
            args: RegRange {
                start: Reg(0),
                count: 0,
            },
        },
        Instruction::Ret { value: Reg(1) },
    ];
    let offset = image.bytecode.len();
    let length = verum_vbc::bytecode::encode_instructions_with_fixup(&body, &mut image.bytecode);
    let main = image.get_function_mut(entry).unwrap();
    main.bytecode_offset = offset as u32;
    main.bytecode_length = length as u32;
    main.register_count = 2;
    main.instructions = Some(body.into());
    image
}

#[cfg(feature = "codegen")]
#[test]
fn ambiguous_scalar_dispatch_retains_both_declarations_and_only_live_specializations() {
    use verum_vbc::module::Constant;
    use verum_vbc::mono::program_instantiations;

    let source = scalar_extensions();
    let bytes = verum_vbc::serialize::serialize_module(&source).unwrap();
    let decoded = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for mut image in [source, decoded] {
        let id = |name| image.find_function_by_name(name).unwrap();
        let a = id("one.Int.adjust");
        let b = id("two.Int.adjust");
        let signed = id("wide.Int128.adjust");
        let unsigned = id("wide.UInt128.adjust");
        let generic = id("wide.bounded");
        assert!(image.source_instance_method("Int.adjust", 0).is_none());
        let live = reachability::analyze(&image).unwrap();
        for expected in [a, b] {
            assert!(live.reachable_ids.contains(&expected.0));
        }
        for dead in [signed, unsigned] {
            assert!(!live.reachable_ids.contains(&dead.0));
        }
        assert!(!live.called_method_names.contains("adjust"));
        let graph = program_instantiations(&image, None).unwrap();
        assert!(graph.get_instantiations(generic).is_none());

        // The function reference is an independent root. Its unsupported
        // arithmetic remains visible with the exact signed 128-bit witness.
        image.constants.push(Constant::Function(signed));
        let live = reachability::analyze(&image).unwrap();
        assert!(live.reachable_ids.contains(&signed.0));
        assert!(!live.reachable_ids.contains(&unsigned.0));
        let graph = program_instantiations(&image, None).unwrap();
        assert!(graph.contains(generic, &[TypeRef::Concrete(TypeId::I128)]));
        assert!(!graph.contains(generic, &[TypeRef::Concrete(TypeId::U128)]));
    }
}

#[cfg(feature = "codegen")]
#[test]
fn ambiguous_scalar_dispatch_with_unresolved_evidence_stays_conservative() {
    let mut image = scalar_extensions();
    let id = image.find_function_by_name("main").unwrap();
    let first = image.find_function_by_name("wide.Int128.adjust").unwrap();
    let other = image.find_function_by_name("wide.UInt128.adjust").unwrap();
    let second = image.find_function_by_name("two.Int.adjust").unwrap();
    let mut conflict = image.clone();
    conflict.get_function_mut(second).unwrap().parent_type = Some(TypeId::U128);
    assert!(conflict.scalar_instance_method("Int.adjust", 0).is_none());
    let live = reachability::analyze(&conflict).unwrap();
    assert!(live.called_method_names.contains("adjust"));
    assert!(live.reachable_ids.contains(&first.0));
    assert!(live.reachable_ids.contains(&other.0));

    let body = image
        .get_function_mut(id)
        .unwrap()
        .instructions
        .as_mut()
        .unwrap();
    body.insert(
        1,
        Instruction::BindMethodReceiver {
            type_ref: TypeRef::Generic(verum_vbc::types::TypeParamId(0)),
        },
    );
    let live = reachability::analyze(&image).unwrap();
    assert!(live.called_method_names.contains("adjust"));
    for wide in [first, other] {
        assert!(live.reachable_ids.contains(&wide.0));
    }
}

#[cfg(feature = "codegen")]
#[test]
fn a_witnessed_generic_method_retains_its_declaration_before_specialization() {
    use verum_fast_parser::Parser;
    use verum_vbc::codegen::VbcCodegen;
    let source = r#"
        type Slot<T> is { item: T };
        implement<T> Slot<T> { fn fetch(self) -> T { self.item } }
        type Other is { item: Int };
        implement Other { fn fetch(self) -> Int { self.item } }
        fn read(slot: Slot<Int>) -> Int { slot.fetch() }
    "#;
    let ast = Parser::new(source).parse_module().unwrap();
    let mut image = VbcCodegen::new().compile_module(&ast).unwrap();
    let caller = image.find_function_by_name("read").unwrap();
    let generic = image.find_function_by_name("Slot.fetch").unwrap();
    let unrelated = image.find_function_by_name("Other.fetch").unwrap();
    let method = image.intern_string("Slot.fetch");
    let actual = TypeRef::Concrete(TypeId::INT);
    let selected = image
        .witnessed_source_method(method, 0, std::slice::from_ref(&actual))
        .unwrap()
        .unwrap();
    assert_eq!(selected.0, generic);
    assert!(
        image
            .specialized_function_id(generic, &selected.1)
            .is_none()
    );

    for (ty, exact) in [
        (actual, true),
        (TypeRef::Generic(verum_vbc::types::TypeParamId(0)), false),
    ] {
        image.get_function_mut(caller).unwrap().instructions = Some(vec![
            Instruction::SetCallWitness {
                type_args: vec![ty],
            },
            Instruction::CallM {
                dst: Reg(1),
                receiver: Reg(0),
                method_id: method.0,
                args: RegRange {
                    start: Reg(0),
                    count: 0,
                },
            },
            Instruction::Ret { value: Reg(1) },
        ]);
        let live = reachability::analyze_with_roots(&image, &[caller.0]).unwrap();
        assert!(live.reachable_ids.contains(&generic.0));
        assert_eq!(live.reachable_ids.contains(&unrelated.0), !exact);
        assert_eq!(live.called_method_names.contains("fetch"), !exact);
    }
}

#[test]
fn t5582_callm_arity_filter_narrows_candidates_and_preserves_defaults_and_free_fns() {
    use verum_vbc::module::{FunctionDescriptor, FunctionId, ParamDescriptor, VbcModule};
    use verum_vbc::types::TypeRef;

    let mut module = VbcModule::new("arity_narrow".into());
    let make_params = |m: &mut VbcModule, n: usize, has_default: bool| -> Vec<ParamDescriptor> {
        (0..n)
            .map(|i| ParamDescriptor {
                name: m.intern_string(&format!("p{i}")),
                type_ref: TypeRef::Concrete(TypeId::INT),
                is_mut: false,
                default: (has_default && i + 1 == n).then_some(verum_vbc::module::ConstId(0)),
                type_name: verum_vbc::types::StringId::EMPTY,
            })
            .collect()
    };
    let add_fn = |m: &mut VbcModule, id: u32, name: &str, params: Vec<ParamDescriptor>, instrs: Vec<Instruction>| {
        let mut f = FunctionDescriptor::new(m.intern_string(name));
        f.id = FunctionId(id);
        f.params = params.into();
        f.instructions = Some(instrs);
        m.functions.push(f);
    };

    let push_sym = module.intern_string("push");
    let main_body = vec![
        Instruction::CallM {
            dst: Reg(1),
            receiver: Reg(0),
            method_id: push_sym.0,
            args: RegRange { start: Reg(0), count: 2 },
        },
        Instruction::Ret { value: Reg(1) },
    ];
    add_fn(&mut module, 0, "main", vec![], main_body);

    let p0 = make_params(&mut module, 0, false);
    let p2 = make_params(&mut module, 2, false);
    let p3 = make_params(&mut module, 3, false);
    let p5 = make_params(&mut module, 5, false);
    let p5_def = make_params(&mut module, 5, true);
    let p0_free = make_params(&mut module, 0, false);
    add_fn(&mut module, 1, "A.push", p0, vec![Instruction::RetV]);
    add_fn(&mut module, 2, "B.push", p2, vec![Instruction::RetV]);
    add_fn(&mut module, 3, "C.push", p3, vec![Instruction::RetV]);
    add_fn(&mut module, 4, "D.push", p5, vec![Instruction::RetV]);
    add_fn(&mut module, 5, "E.push", p5_def, vec![Instruction::RetV]);
    add_fn(&mut module, 6, "push", p0_free, vec![Instruction::RetV]);

    let live = reachability::analyze(&module).unwrap();
    assert!(!live.reachable_ids.contains(&1), "0-param method must be excluded for ac=2");
    assert!(live.reachable_ids.contains(&2), "pc==ac (2) must be kept");
    assert!(live.reachable_ids.contains(&3), "pc==ac+1 (3) must be kept");
    assert!(!live.reachable_ids.contains(&4), "5-param method without defaults must be excluded");
    assert!(live.reachable_ids.contains(&5), "default-param method must be kept");
    assert!(live.reachable_ids.contains(&6), "exact dotless free function must be kept");
}

#[test]
fn t5582_callm_collect_and_from_iter_keep_next_reachable() {
    use verum_vbc::module::{FunctionDescriptor, FunctionId, ParamDescriptor, VbcModule};
    use verum_vbc::types::TypeRef;

    for selector in ["collect", "from_iter"] {
        let mut module = VbcModule::new("collect_drain".into());
        let sym = module.intern_string(selector);
        let mut main_fn = FunctionDescriptor::new(module.intern_string("main"));
        main_fn.id = FunctionId(0);
        main_fn.instructions = Some(vec![
            Instruction::CallM {
                dst: Reg(1),
                receiver: Reg(0),
                method_id: sym.0,
                args: RegRange { start: Reg(0), count: 0 },
            },
            Instruction::Ret { value: Reg(1) },
        ]);
        module.functions.push(main_fn);

        let mut next_fn = FunctionDescriptor::new(module.intern_string("Iter.next"));
        next_fn.id = FunctionId(1);
        next_fn.params = vec![ParamDescriptor {
            name: module.intern_string("self"),
            type_ref: TypeRef::Concrete(TypeId::INT),
            is_mut: true,
            default: None,
            type_name: verum_vbc::types::StringId::EMPTY,
        }]
        .into();
        next_fn.instructions = Some(vec![Instruction::RetV]);
        module.functions.push(next_fn);

        let live = reachability::analyze(&module).unwrap();
        assert!(
            live.reachable_ids.contains(&1),
            "{selector} must keep 1-param *.next reachable for emit_collect_drain"
        );
    }
}

#[test]
fn t5582_escape_analyzer_analyze_module_matches_analyze_and_scopes_to_reachable() {
    use std::collections::HashSet;
    use verum_vbc::cbgr_analysis::VbcEscapeAnalyzer;
    use verum_vbc::module::{FunctionDescriptor, FunctionId, VbcFunction, VbcModule};

    let mut module = VbcModule::new("escape_scope".into());
    let mut f_live = FunctionDescriptor::new(module.intern_string("live"));
    f_live.id = FunctionId(0);
    f_live.instructions = Some(vec![
        Instruction::LoadI { dst: Reg(0), value: 42 },
        Instruction::Ref { dst: Reg(1), src: Reg(0) },
        Instruction::Deref { dst: Reg(2), ref_reg: Reg(1) },
        Instruction::Ret { value: Reg(2) },
    ]);
    let mut f_dead = FunctionDescriptor::new(module.intern_string("dead"));
    f_dead.id = FunctionId(1);
    f_dead.instructions = Some(vec![
        Instruction::LoadI { dst: Reg(0), value: 7 },
        Instruction::Ref { dst: Reg(1), src: Reg(0) },
        Instruction::Ret { value: Reg(1) },
    ]);
    module.functions.push(f_live.clone());
    module.functions.push(f_dead.clone());

    let analyzer = VbcEscapeAnalyzer::new();
    let all_funcs = vec![
        VbcFunction::new(f_live.clone(), f_live.instructions.clone().unwrap()),
        VbcFunction::new(f_dead.clone(), f_dead.instructions.clone().unwrap()),
    ];
    let full = analyzer.analyze(&all_funcs);
    let full_mod = analyzer.analyze_module(&module, None);
    assert_eq!(full.decisions, full_mod.decisions);
    assert_eq!(full_mod.stats.functions_analyzed, 2);

    let reachable: HashSet<u32> = [0u32].into_iter().collect();
    let scoped = analyzer.analyze_module(&module, Some(&reachable));
    assert_eq!(scoped.stats.functions_analyzed, 1);
    assert_eq!(
        scoped.decisions.get(&(FunctionId(0), 1)),
        full.decisions.get(&(FunctionId(0), 1))
    );
    assert!(
        scoped.decisions.get(&(FunctionId(1), 1)).is_none(),
        "unreachable function must not be analyzed"
    );
}

#[cfg(feature = "codegen")]
#[test]
fn t5635_dyn_protocol_callm_narrows_to_declared_protocol_implementors_only() {
    use verum_fast_parser::Parser;
    use verum_vbc::codegen::VbcCodegen;

    let source = r#"
        type Speaker is protocol {
            fn speak(&self) -> Int;
        };
        type Dog is { id: Int };
        type Cat is { id: Int };
        type Unrelated is { id: Int };
        implement Speaker for Dog {
            fn speak(&self) -> Int { self.id + 1 }
        }
        implement Speaker for Cat {
            fn speak(&self) -> Int { self.id + 2 }
        }
        implement Unrelated {
            fn speak(&self) -> Int { self.id + 99 }
        }
        fn call_dyn(s: &dyn Speaker) -> Int {
            s.speak()
        }
    "#;
    let ast = Parser::new(source).parse_module().unwrap();
    let image = VbcCodegen::new().compile_module(&ast).unwrap();
    let caller = image.find_function_by_name("call_dyn").unwrap();
    let dog = image.find_function_by_name("Dog.speak").unwrap();
    let cat = image.find_function_by_name("Cat.speak").unwrap();
    let unrelated = image.find_function_by_name("Unrelated.speak").unwrap();

    // 1. Witnessed `&dyn Speaker` dispatch narrows to declared Speaker implementors.
    let witnessed = reachability::analyze_with_roots(&image, &[caller.0]).unwrap();
    assert!(witnessed.reachable_ids.contains(&dog.0), "Dog.speak must be reachable");
    assert!(witnessed.reachable_ids.contains(&cat.0), "Cat.speak must be reachable");
    assert!(
        !witnessed.reachable_ids.contains(&unrelated.0),
        "Unrelated.speak (non-Speaker) must be excluded from witnessed dyn:Speaker dispatch"
    );

    // 2. Unwitnessed `dyn:Speaker.speak` (without BindMethodReceiver) also narrows
    //    via nominal_protocol_receiver + object_method_candidates while keeping
    //    `called_method_names` recording `"speak"`.
    let mut unwitnessed = image.clone();
    let dyn_speaker_speak = unwitnessed.intern_string("dyn:Speaker.speak");
    unwitnessed.get_function_mut(caller).unwrap().instructions = Some(vec![
        Instruction::CallM {
            dst: Reg(1),
            receiver: Reg(0),
            method_id: dyn_speaker_speak.0,
            args: RegRange { start: Reg(0), count: 0 },
        },
        Instruction::Ret { value: Reg(1) },
    ]);
    let nominal = reachability::analyze_with_roots(&unwitnessed, &[caller.0]).unwrap();
    assert!(nominal.reachable_ids.contains(&dog.0), "Dog.speak must be reachable");
    assert!(nominal.reachable_ids.contains(&cat.0), "Cat.speak must be reachable");
    assert!(
        !nominal.reachable_ids.contains(&unrelated.0),
        "Unrelated.speak (non-Speaker) must be excluded from nominal dyn:Speaker dispatch"
    );
    assert!(nominal.called_method_names.contains("speak"));

    // 3. Negative control: `dyn:Dog.speak` names a Record, not a Protocol, so
    //    narrowing must NOT fire and conservative bare-name closure retains Unrelated.speak.
    let mut non_proto = image.clone();
    let dyn_dog_speak = non_proto.intern_string("dyn:Dog.speak");
    non_proto.get_function_mut(caller).unwrap().instructions = Some(vec![
        Instruction::CallM {
            dst: Reg(1),
            receiver: Reg(0),
            method_id: dyn_dog_speak.0,
            args: RegRange { start: Reg(0), count: 0 },
        },
        Instruction::Ret { value: Reg(1) },
    ]);
    let conservative = reachability::analyze_with_roots(&non_proto, &[caller.0]).unwrap();
    assert!(
        conservative.reachable_ids.contains(&unrelated.0),
        "non-protocol dyn:Dog.speak must remain conservative"
    );
}

#[cfg(feature = "codegen")]
#[test]
fn concrete_loadt_static_callm_narrows_to_exact_owner_and_fails_closed() {
    use verum_fast_parser::Parser;
    use verum_vbc::codegen::VbcCodegen;

    let source = r#"
        type First is { seed: Int };
        type Second is { seed: Int };
        implement First {
            fn make() -> First { First { seed: 1 } }
            fn instance_make(&self) -> Int { self.seed }
        }
        implement Second {
            fn make() -> Second { Second { seed: 2 } }
        }
        fn entry() -> Int { 0 }
    "#;
    let ast = Parser::new(source).parse_module().unwrap();
    let base = VbcCodegen::new().compile_module(&ast).unwrap();
    let entry = base.find_function_by_name("entry").unwrap();
    let first_make = base.find_function_by_name("First.make").unwrap();
    let second_make = base.find_function_by_name("Second.make").unwrap();
    let first_tid = base
        .types
        .iter()
        .find(|td| base.get_string(td.name) == Some("First"))
        .expect("First descriptor")
        .id;

    let build = |prefix: Instruction, selector: &str, argc: u8| -> VbcModule {
        let mut image = base.clone();
        let sym = image.intern_string(selector);
        image.get_function_mut(entry).unwrap().instructions = Some(vec![
            prefix,
            Instruction::CallM {
                dst: Reg(2),
                receiver: Reg(1),
                method_id: sym.0,
                args: RegRange {
                    start: Reg(0),
                    count: argc,
                },
            },
            Instruction::Ret { value: Reg(2) },
        ]);
        image
    };

    // Positive: adjacent `LoadT { dst: Reg(1), Concrete(First) }` + `CallM("First.make", argc=0)`
    // narrows exclusively to `First.make` without bare-name fanout to `Second.make`.
    assert_eq!(
        base.source_static_type_method(first_tid, "First.make", 0),
        Some(first_make)
    );
    assert_eq!(base.source_static_type_method(first_tid, "make", 0), None);
    assert_eq!(
        base.source_static_type_method(first_tid, "Second.make", 0),
        None
    );
    let narrowed = reachability::analyze_with_roots(
        &build(
            Instruction::LoadT {
                dst: Reg(1),
                type_ref: TypeRef::Concrete(first_tid),
            },
            "First.make",
            0,
        ),
        &[entry.0],
    )
    .unwrap();
    assert!(narrowed.reachable_ids.contains(&first_make.0));
    assert!(
        !narrowed.reachable_ids.contains(&second_make.0),
        "concrete LoadT static CallM must not pull unrelated Second.make"
    );
    assert!(!narrowed.called_method_names.contains("make"));

    // Negative control 1: bare selector `"make"` stays conservative.
    let bare = reachability::analyze_with_roots(
        &build(
            Instruction::LoadT {
                dst: Reg(1),
                type_ref: TypeRef::Concrete(first_tid),
            },
            "make",
            0,
        ),
        &[entry.0],
    )
    .unwrap();
    assert!(bare.reachable_ids.contains(&second_make.0));

    // Negative control 2: mismatched `LoadT` register (`Reg(3)` != `receiver: Reg(1)`) stays conservative.
    let wrong_reg = reachability::analyze_with_roots(
        &build(
            Instruction::LoadT {
                dst: Reg(3),
                type_ref: TypeRef::Concrete(first_tid),
            },
            "First.make",
            0,
        ),
        &[entry.0],
    )
    .unwrap();
    assert!(wrong_reg.reachable_ids.contains(&second_make.0));

    // Negative control 3: unresolved generic `LoadT(Generic(T))` stays conservative.
    let generic_recv = reachability::analyze_with_roots(
        &build(
            Instruction::LoadT {
                dst: Reg(1),
                type_ref: TypeRef::Generic(verum_vbc::types::TypeParamId(0)),
            },
            "First.make",
            0,
        ),
        &[entry.0],
    )
    .unwrap();
    assert!(generic_recv.reachable_ids.contains(&second_make.0));

    // Negative control 4: mismatched selector owner (`Second.make` with `LoadT(First)`) stays conservative.
    let wrong_owner = reachability::analyze_with_roots(
        &build(
            Instruction::LoadT {
                dst: Reg(1),
                type_ref: TypeRef::Concrete(first_tid),
            },
            "Second.make",
            0,
        ),
        &[entry.0],
    )
    .unwrap();
    assert!(wrong_owner.reachable_ids.contains(&first_make.0));
    assert!(wrong_owner.reachable_ids.contains(&second_make.0));

    // Negative control 5: arity mismatch stays conservative.
    let wrong_arity = reachability::analyze_with_roots(
        &build(
            Instruction::LoadT {
                dst: Reg(1),
                type_ref: TypeRef::Concrete(first_tid),
            },
            "First.make",
            1,
        ),
        &[entry.0],
    )
    .unwrap();
    assert!(wrong_arity.called_method_names.contains("make"));

    // Negative control 6: duplicate suffix `.First.make` from another module fails closed.
    let mut ambiguous = build(
        Instruction::LoadT {
            dst: Reg(1),
            type_ref: TypeRef::Concrete(first_tid),
        },
        "First.make",
        0,
    );
    let dup_name = ambiguous.intern_string("other.First.make");
    let mut dup = FunctionDescriptor::new(dup_name);
    dup.id = FunctionId(ambiguous.functions.len() as u32);
    dup.has_source_body = true;
    dup.instructions = Some(vec![Instruction::RetV]);
    ambiguous.functions.push(dup);
    let ambig_res = reachability::analyze_with_roots(&ambiguous, &[entry.0]).unwrap();
    assert!(
        ambig_res.reachable_ids.contains(&second_make.0),
        "ambiguous .First.make suffix must fail closed to conservative closure"
    );
}

#[test]
fn trace_distinguishes_deferred_selector_and_concrete_edge_without_affecting_roots() {
    const CHILD: &str = "VERUM_TEST_NATIVE_REACH_CHILD";
    if std::env::var_os(CHILD).is_some() {
        let mut module = fixture();
        // A second reachable name would be incorrectly attributed to the
        // last body visited if the pending selector did not carry its site.
        module.functions[0].instructions.as_mut().unwrap().push(call(2));
        let result = reachability::analyze_native_bodies(&module, &[0], None).unwrap();
        for id in 0..6 {
            assert_eq!(result.reachable_ids.contains(&id), id < 4);
        }
        return;
    }

    let run = |target: &str| {
        let child = std::process::Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "trace_distinguishes_deferred_selector_and_concrete_edge_without_affecting_roots",
                "--nocapture",
            ])
            .env(CHILD, "1")
            .env("VERUM_TRACE_REACH_TO", target)
            .output()
            .unwrap();
        assert!(child.status.success(), "child failed: {child:?}");
        verum_common::Text::from(std::str::from_utf8(&child.stderr).unwrap())
    };
    let live = run("method_dependency");
    let mut lines = live.as_str().lines().filter(|line| line.starts_with("[reach-to]"));
    assert_eq!(lines.next(), Some(r#"[reach-to] root entry/thread-static #0 "main""#));
    assert_eq!(lines.next(), Some(r#"[reach-to] #0 "main" pc=0 CallM by-name "tick"/0 prefix=none -> #1 "foreign.Gadget.tick""#));
    assert_eq!(lines.next(), Some(r#"[reach-to] #1 "foreign.Gadget.tick" pc=0 direct local -> #3 "method_dependency""#));
    assert!(lines.next().is_none());
    let dead = run("dead_function");
    assert!(dead.as_str().contains(r#"[reach-to] #5 "dead_function" not retained"#));
    assert!(!dead.as_str().contains(" -> "));
}
