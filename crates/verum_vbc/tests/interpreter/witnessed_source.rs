//! The VM caches the source declaration, never the caller's concrete types.
use super::{
    Arc, BoundCache, FunctionDescriptor, FunctionId, Instance, SLOTS, StringId, VbcModule,
};
use crate::bytecode::encode_instruction;
use crate::instruction::{Instruction, Opcode, Reg, RegRange};
use crate::interpreter::{InterpreterError, InterpreterState, dispatch_table::DISPATCH_TABLE};
use crate::module::ParamDescriptor;
use crate::types::{TypeId, TypeParamDescriptor, TypeParamId, TypeRef};
use crate::value::Value;
use verum_ast::{ItemKind, source_signature::capture_source_signature};
use verum_common::Heap;
use verum_fast_parser::Parser;

const INT: TypeRef = TypeRef::Concrete(TypeId::INT);
const SELECTOR: &str = "packet.Cell.retain";
const BODY: FunctionId = FunctionId(1);

// One argument, no named receiver. Use the real generic signature and the
// same qualified selector that an imported static method carries.
fn image() -> (VbcModule, StringId, u32) {
    let mut m = VbcModule::new("packet".into());
    let selector = m.intern_string(SELECTOR);
    let mut caller = FunctionDescriptor::new(m.intern_string("caller"));
    caller.id = FunctionId(0);
    caller.register_count = 3;
    encode_instruction(
        &Instruction::CallM {
            dst: Reg(0),
            receiver: Reg(1),
            method_id: selector.0,
            args: RegRange::new(Reg(2), 1),
        },
        &mut m.bytecode,
    );
    let resume = m.bytecode.len() as u32;
    encode_instruction(&Instruction::Ret { value: Reg(0) }, &mut m.bytecode);
    caller.bytecode_length = m.bytecode.len() as u32;
    m.add_function(caller);

    let mut ast = Parser::new("fn retain<T>(item: T) -> T { item }")
        .parse_module()
        .unwrap();
    let ItemKind::Function(decl) = ast.items.remove(0).kind else {
        panic!("missing source signature")
    };
    let mut body = FunctionDescriptor::new(selector);
    body.id = BODY;
    body.origin_module = Some(m.intern_string("packet"));
    body.source_signature = Some(capture_source_signature(&decl, false).unwrap().into());
    body.source_receiver = Some(TypeRef::Concrete(TypeId(700)));
    body.has_source_body = true;
    body.is_generic = true;
    body.type_params.push(TypeParamDescriptor {
        name: m.intern_string("T"),
        id: TypeParamId(0),
        ..Default::default()
    });
    body.params.push(ParamDescriptor {
        name: m.intern_string("item"),
        type_ref: TypeRef::Generic(TypeParamId(0)),
        ..Default::default()
    });
    body.return_type = TypeRef::Generic(TypeParamId(0));
    body.register_count = 1;
    body.bytecode_offset = m.bytecode.len() as u32;
    encode_instruction(&Instruction::Ret { value: Reg(0) }, &mut m.bytecode);
    body.bytecode_length = m.bytecode.len() as u32 - body.bytecode_offset;
    assert_eq!(m.add_function(body), BODY);
    (m, selector, resume)
}

fn start(m: VbcModule) -> InterpreterState {
    let mut s = InterpreterState::new(Arc::new(m));
    s.call_stack
        .push_frame(FunctionId(0), 3, 0, Reg(0))
        .unwrap();
    s.registers.push_frame(3);
    s.set_reg(Reg(1), Value::from_i64(-1));
    s
}

fn invoke(s: &mut InterpreterState, ty: TypeRef, value: Value) -> Result<(), InterpreterError> {
    s.set_pc(1);
    s.set_reg(Reg(2), value);
    s.pending_call_witness = Some([ty].into());
    let result = DISPATCH_TABLE[Opcode::CallM as usize](s);
    assert!(s.pending_call_witness.is_none());
    result.map(|_| ())
}

#[test]
fn one_resolution_many_distinct_callers_values_and_type_arguments() {
    let (m, selector, resume) = image();
    let mut s = start(m);
    for i in 0..64 {
        let (ty, value) = if i % 2 == 0 {
            (INT, Value::from_i64(i))
        } else {
            (
                TypeRef::Concrete(TypeId::BOOL),
                Value::from_bool(i % 4 == 1),
            )
        };
        let (id, arguments) = s
            .module
            .witnessed_source_method(selector, 1, std::slice::from_ref(&ty))
            .unwrap()
            .unwrap();
        assert_eq!(id, BODY);
        assert_eq!(arguments.as_slice(), std::slice::from_ref(&ty));
        invoke(&mut s, ty, value).unwrap();
        assert_eq!(
            s.call_stack.current_generic_witnesses(),
            Some(arguments.as_slice())
        );
        assert_eq!(s.get_reg(Reg(0)).bits(), value.bits());
        let frame = s.call_stack.pop_frame().unwrap();
        assert_eq!(frame.function, id);
        assert_eq!(frame.return_pc, resume);
        s.registers.pop_frame(frame.reg_base);
        assert!(s.call_stack.current_generic_witnesses().is_none());
        assert_eq!(s.bound_cache.witness_scans, 1);
    }
    let err = invoke(&mut s, TypeRef::Generic(TypeParamId(0)), Value::unit()).unwrap_err();
    assert!(
        matches!(err, InterpreterError::InvalidBytecode { pc: 0, message }
        if message.contains("concrete type witness"))
    );
    assert_eq!(s.pc(), resume);
    assert_eq!(s.call_stack.depth(), 1);
    assert_eq!(s.bound_cache.witness_scans, 1);
}

#[test]
fn a_warm_selector_must_not_mask_an_ambiguous_replacement() {
    let (m, selector, resume) = image();
    let mut s = start(m);
    assert_eq!(
        s.bound_cache
            .witnessed_declaration(&s.module, selector, 1)
            .unwrap()
            .unwrap()
            .0,
        BODY
    );
    let m = Arc::make_mut(&mut s.module);
    let mut duplicate = m.functions[1].clone();
    duplicate.id = FunctionId(2);
    m.add_function(duplicate);
    let expected = m.witnessed_source_method(selector, 1, &[]).unwrap_err();
    assert!(expected.contains("competing source method declarations"));
    for count in [2, 3] {
        let err = invoke(&mut s, INT, Value::from_i64(41)).unwrap_err();
        assert!(matches!(err, InterpreterError::Panic { message } if message == expected));
        assert_eq!(s.pc(), resume);
        assert_eq!(s.call_stack.depth(), 1);
        assert_eq!(s.bound_cache.witness_scans, count);
    }
    let (replacement, _, _) = image();
    s.module = Arc::new(replacement);
    invoke(&mut s, INT, Value::from_i64(42)).unwrap();
    assert_eq!(s.call_stack.current().unwrap().function, BODY);
    assert_eq!(s.bound_cache.witness_scans, 4);
}

#[test]
fn arity_and_colliding_misses_do_not_transfer_declarations() {
    let (mut m, selector, _) = image();
    let collision = (0..4096)
        .map(|i| m.intern_string(&format!("other.A.n{i}")))
        .find(|&id| Instance::slot(id, 1) == Instance::slot(selector, 1))
        .unwrap();
    let m = Arc::new(m);
    let mut cache = BoundCache::default();
    for arity in [0, 2] {
        assert!(
            cache
                .witnessed_declaration(&m, selector, arity)
                .unwrap()
                .is_none()
        );
    }
    for expected in [3, 5] {
        for _ in 0..2 {
            assert_eq!(
                cache
                    .witnessed_declaration(&m, selector, 1)
                    .unwrap()
                    .unwrap()
                    .0,
                BODY
            );
            assert_eq!(cache.witness_scans, expected);
        }
        for _ in 0..2 {
            assert!(
                cache
                    .witnessed_declaration(&m, collision, 1)
                    .unwrap()
                    .is_none()
            );
            assert_eq!(cache.witness_scans, expected + 1);
        }
    }
    assert_eq!(cache.witnessed.len(), SLOTS);
}

#[test]
fn instance_and_witness_queries_never_substitute_for_one_another() {
    let (mut m, selector, _) = image();
    let mut cache = BoundCache::default();
    let name = m.intern_string("self");
    let body = &mut m.functions[1];
    body.params.insert(
        0,
        ParamDescriptor {
            name,
            type_ref: INT,
            ..Default::default()
        },
    );
    body.register_count = 2;
    let signature = body.source_signature.take();
    let mut m = Arc::new(m);
    for _ in 0..2 {
        assert_eq!(cache.declared_instance(&m, selector, 1).unwrap().0, BODY);
        assert!(
            cache
                .witnessed_declaration(&m, selector, 1)
                .unwrap()
                .is_none()
        );
    }
    assert_eq!(cache.witness_scans, 1);
    Arc::make_mut(&mut m).functions[1].source_signature = signature;
    assert_eq!(
        cache
            .witnessed_declaration(&m, selector, 1)
            .unwrap()
            .unwrap()
            .0,
        BODY
    );
    assert_eq!(
        m.witnessed_source_method(selector, 1, &[INT])
            .unwrap()
            .unwrap()
            .0,
        BODY
    );
    assert_eq!(cache.witness_scans, 2);
}

#[test]
fn identity_sidecar_keeps_the_exact_table_across_the_call_boundary() {
    use crate::interpreter::WitnessTable;

    let (mut m, _, resume) = image();
    let binder = m.functions[1].type_params[0].clone();
    let previous = std::mem::take(&mut m.bytecode);
    encode_instruction(
        &Instruction::SetCallWitness {
            type_args: [TypeRef::Generic(binder.id)].into(),
        },
        &mut m.bytecode,
    );
    let call_pc = m.bytecode.len() as u32;
    m.bytecode.extend_from_slice(&previous);
    m.functions[0].is_generic = true;
    m.functions[0].type_params.push(binder);
    m.functions[0].bytecode_length += call_pc;
    m.functions[1].bytecode_offset += call_pc;
    let mut s = start(m);
    s.transient.admit(&s.module, 1);
    s.call_stack.current_mut().unwrap().parameter_convention_checked = true;
    s.registers.prepare_entry();
    for (ty, value) in [
        (INT, Value::from_i64(73)),
        (TypeRef::Concrete(TypeId::BOOL), Value::from_bool(false)),
    ] {
        let table: Arc<[TypeRef]> = [ty].into();
        s.call_stack.clear_current_generic_witnesses();
        s.call_stack.attach_witnesses(WitnessTable::Shared(table.clone()));
        s.set_reg(Reg(2), value);
        s.set_pc(1);
        DISPATCH_TABLE[Opcode::Extended as usize](&mut s).unwrap();
        assert_eq!(s.pc(), call_pc);
        assert!(std::ptr::eq(s.pending_call_witness.as_deref().unwrap(), table.as_ref()));
        s.set_pc(call_pc + 1);
        DISPATCH_TABLE[Opcode::CallM as usize](&mut s).unwrap();
        assert!(s.pending_call_witness.is_none());
        assert_eq!(s.get_reg(Reg(0)).bits(), value.bits());
        let active = s.call_stack.current_generic_witnesses().unwrap();
        assert!(std::ptr::eq(active, table.as_ref()));
        let frame = s.call_stack.pop_frame().unwrap();
        assert_eq!(frame.function, BODY);
        assert_eq!(frame.return_pc, resume + call_pc);
        s.registers.pop_frame(frame.reg_base);
    }
}

#[test]
fn warm_selector_resolves_the_current_shadow_even_after_a_missing_witness() {
    let (mut m, _, resume) = image();
    let parent = m.functions[1].type_params[0].clone();
    let shadow = TypeParamDescriptor {
        id: TypeParamId(0x8000),
        ..parent.clone()
    };
    let requested = TypeRef::Generic(shadow.id);
    m.functions[0].is_generic = true;
    m.functions[0].type_params.extend([parent, shadow]);

    // Keep the exact same physical CallM site. Only the caller's witness
    // table changes. A missing shadow must never resolve to its namesake.
    let previous = std::mem::take(&mut m.bytecode);
    encode_instruction(
        &Instruction::SetCallWitness {
            type_args: [requested.clone()].into(),
        },
        &mut m.bytecode,
    );
    let call_pc = m.bytecode.len() as u32;
    m.bytecode.extend_from_slice(&previous);
    m.functions[0].bytecode_length += call_pc;
    m.functions[1].bytecode_offset += call_pc;
    let mut state = start(m);
    let boolean = TypeRef::Concrete(TypeId::BOOL);
    for (outer, inner, value) in [
        (INT, Some(boolean.clone()), Value::from_bool(true)),
        (INT, None, Value::unit()),
        (boolean, Some(INT), Value::from_i64(73)),
    ] {
        let table: Heap<[TypeRef]> = if let Some(arg) = &inner {
            Heap::new([outer, arg.clone()])
        } else {
            Heap::new([outer])
        };
        state.call_stack.set_generic_witnesses(table.clone());
        state.set_reg(Reg(2), value);
        state.set_pc(1);
        DISPATCH_TABLE[Opcode::Extended as usize](&mut state).unwrap();
        assert_eq!(state.pc(), call_pc);
        let expected = inner.as_ref().unwrap_or(&requested);
        assert_eq!(
            state.pending_call_witness.as_deref(),
            Some(std::slice::from_ref(expected))
        );
        state.set_pc(call_pc + 1);
        let outcome = DISPATCH_TABLE[Opcode::CallM as usize](&mut state);
        assert!(state.pending_call_witness.is_none());
        if inner.is_some() {
            outcome.unwrap();
            assert_eq!(state.get_reg(Reg(0)).bits(), value.bits());
            assert_eq!(
                state.call_stack.current_generic_witnesses(),
                Some(std::slice::from_ref(expected))
            );
            let frame = state.call_stack.pop_frame().unwrap();
            assert_eq!(frame.function, BODY);
            assert_eq!(frame.return_pc, resume + call_pc);
            state.registers.pop_frame(frame.reg_base);
        } else {
            assert!(
                matches!(outcome, Err(InterpreterError::InvalidBytecode { pc, message })
                if pc == call_pc as usize && message.contains("concrete type witness"))
            );
            assert_eq!(state.pc(), resume + call_pc);
        }
        assert_eq!(state.call_stack.depth(), 1);
        assert_eq!(
            state.call_stack.current_generic_witnesses(),
            Some(table.as_ref())
        );
        assert_eq!(state.bound_cache.witness_scans, 1);
        state.call_stack.clear_current_generic_witnesses();
    }
}

#[test]
fn changed_source_authority_or_mixed_instance_forces_fresh_resolution() {
    let (mut m, selector, _) = image();
    let foreign = m.intern_string("pack");
    let self_name = m.intern_string("self");
    let original = m.functions[1].clone();
    let mut m = Arc::new(m);
    let mut cache = BoundCache::default();
    for change in 0..=4 {
        let body = Arc::make_mut(&mut m).get_function_mut(BODY).unwrap();
        *body = original.clone();
        match change {
            1 => body.source_receiver = None,
            // A common prefix without the module separator is foreign.
            2 => body.origin_module = Some(foreign),
            3 => body.type_params.clear(),
            _ => {}
        }
        let expected = matches!(change, 0 | 4).then_some(BODY);
        for _ in 0..2 {
            assert_eq!(
                cache
                    .witnessed_declaration(&m, selector, 1)
                    .unwrap()
                    .map(|(id, _)| id),
                expected
            );
        }
        assert_eq!(cache.witness_scans, change + 1);
    }
    let mut instance = original;
    instance.id = FunctionId(2);
    instance.params.insert(
        0,
        ParamDescriptor {
            name: self_name,
            type_ref: TypeRef::Concrete(TypeId(700)),
            ..Default::default()
        },
    );
    instance.register_count = 2;
    Arc::make_mut(&mut m).add_function(instance);
    let expected = m.witnessed_source_method(selector, 1, &[]).unwrap_err();
    assert!(expected.contains("competing source method declarations"));
    for scans in [6, 7] {
        let error = cache.witnessed_declaration(&m, selector, 1).unwrap_err();
        assert_eq!(error.as_str(), expected.as_str());
        assert_eq!(cache.witness_scans, scans);
    }
}
