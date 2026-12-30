//! Exercise the actual selection before stepping the warm and counted paths.
use super::*;
use crate::{
    VbcModule,
    bytecode::encode_instructions_with_fixup,
    instruction::RegRange,
    interpreter::{
        Interpreter, InterpreterConfig, InterpreterImage,
        dispatch_table::{DISPATCH_TABLE, DispatchResult, validate_frame_parameter_convention},
    },
    module::{FunctionId, ParamDescriptor},
    serialize::serialize_module,
    types::{FieldDescriptor, TypeDescriptor},
};

const ROOT: FunctionId = FunctionId(0);
const FORWARD: FunctionId = FunctionId(1);
const ID: TypeId = TypeId(TypeId::FIRST_USER);
const TY: TypeRef = TypeRef::Concrete(ID);
const WIDTH: u16 = 4;

fn body() -> List<I> {
    List::from_iter([
        I::TryBegin { handler_offset: 5 },
        I::Mov {
            dst: Reg(2),
            src: Reg(0),
        },
        I::Mov {
            dst: Reg(1),
            src: Reg(2),
        },
        I::TryEnd,
        I::Ret { value: Reg(1) },
        I::DropTyped {
            src: Reg(0),
            type_ref: TY,
        },
        I::RethrowException,
    ])
}

fn cold_with_main(main: &[I], ops: &[I]) -> Interpreter {
    cold_with_slots(main, ops, WIDTH)
}

fn cold_with_slots(main: &[I], ops: &[I], slots: u16) -> Interpreter {
    let mut m = VbcModule::new("move_chain".into());
    let mut ty = TypeDescriptor {
        id: ID,
        name: m.intern_string("Record"),
        kind: TypeKind::Record,
        ..Default::default()
    };
    ty.fields.push(FieldDescriptor {
        name: m.intern_string("field"),
        type_ref: TypeRef::Concrete(TypeId::INT),
        declaration_type: Some(TypeRef::Concrete(TypeId::INT)),
        ..Default::default()
    });
    m.types.push(ty);
    m.header.type_table_count = 1;
    for (id, name, code) in [(ROOT, "outer", main), (FORWARD, "forward", ops)] {
        let mut f = FunctionDescriptor::new(m.intern_string(name));
        f.id = id;
        f.has_source_body = true;
        f.owned_value_parameters = true;
        f.params.push(ParamDescriptor {
            name: m.intern_string("input"),
            type_ref: TY,
            ..Default::default()
        });
        f.return_type = TY;
        f.semantic_params = Some(List::from_iter([Some(TY)]));
        f.semantic_return = Some(TY);
        f.register_count = if id == ROOT { slots } else { WIDTH };
        f.bytecode_offset = m.bytecode.len() as u32;
        f.bytecode_length = encode_instructions_with_fixup(code, &mut m.bytecode) as u32;
        m.add_function(f);
    }
    m.header.function_table_count = 2;
    let mut vm = InterpreterImage::decode(&serialize_module(&m).unwrap())
        .unwrap()
        .instantiate(InterpreterConfig::default())
        .unwrap();
    vm.state.config.count_instructions = false;
    vm
}

fn cold(dst: Reg, ops: &[I]) -> Interpreter {
    let main = [
        I::Call {
            dst,
            func_id: FORWARD.0,
            args: RegRange::new(Reg(0), 1),
        },
        I::Ret { value: dst },
    ];
    cold_with_main(&main, ops)
}

fn warm(dst: Reg) -> Interpreter {
    let mut vm = cold(dst, &body());
    for _ in 0..3 {
        let v = Value::from_ptr(vm.state.heap.alloc(ID, 8).unwrap().as_ptr());
        let got = vm.execute_function_with_args(ROOT, &[v]).unwrap();
        assert_eq!(v.to_bits(), got.to_bits());
    }
    vm
}

fn enter(vm: &mut Interpreter, v: Value) -> &mut InterpreterState {
    let s = &mut vm.state;
    assert!(!s.transient.enter(0, &s.module));
    let width = s.module.get_function(ROOT).unwrap().register_count;
    s.call_stack.push_frame(ROOT, width, 0, Reg(0)).unwrap();
    s.registers.push_frame(width);
    s.set_reg(Reg(0), v);
    s.global_instruction_count = 100;
    s
}

fn step(s: &mut InterpreterState) {
    validate_frame_parameter_convention(s).unwrap();
    let f = s
        .module
        .get_function(s.call_stack.current().unwrap().function)
        .unwrap();
    let op = s.module.bytecode[(f.bytecode_offset + s.pc()) as usize];
    s.set_pc(s.pc() + 1);
    s.global_instruction_count += 1;
    assert!(matches!(
        DISPATCH_TABLE[op as usize](s).unwrap(),
        DispatchResult::Continue
    ));
}

#[test]
fn forwarding_owns_the_same_object_through_aliases_and_retires_exactly_one_frame() {
    for dst in [Reg(0), Reg(1)] {
        let mut fast = warm(dst);
        let mut wire = warm(dst);
        let a = Value::from_ptr(fast.state.heap.alloc(ID, 8).unwrap().as_ptr());
        let b = Value::from_ptr(wire.state.heap.alloc(ID, 8).unwrap().as_ptr());
        let f = enter(&mut fast, a);
        let w = enter(&mut wire, b);
        w.config.count_instructions = true;
        f.config.max_instructions = 106;
        let live = f.heap.object_count();
        step(f);
        for _ in 0..6 {
            step(w);
        }
        assert_eq!(f.call_stack.depth(), 1);
        assert_eq!(f.global_instruction_count, 106);
        assert_eq!(f.global_instruction_count, w.global_instruction_count);
        assert_eq!(f.pc(), w.pc());
        assert_eq!(f.heap.object_count(), live);
        assert!(f.heap.contains(a.as_ptr()));
        assert_eq!(f.get_reg(dst).to_bits(), a.to_bits());
        assert_eq!(w.get_reg(dst).to_bits(), b.to_bits());
        assert_eq!(f.exception_handlers.len(), 0);
        // get() can inspect the flat physical window. A fresh push clears
        // the old bits, including the slot untouched by the callee.
        let base = u32::from(WIDTH);
        for i in 0..WIDTH {
            let bits = |s: &InterpreterState| s.registers.get(base, Reg(i)).to_bits();
            assert_eq!(bits(f), if i < 3 { a } else { Value::unit() }.to_bits());
            assert_eq!(bits(w), if i < 3 { b } else { Value::unit() }.to_bits());
        }
        f.registers.push_frame(WIDTH);
        w.registers.push_frame(WIDTH);
        for i in 0..u32::from(WIDTH) * 2 {
            assert_eq!(
                f.registers.get_generation_epoch(i),
                w.registers.get_generation_epoch(i)
            );
        }
    }
}

#[test]
fn insufficient_fuel_or_wrong_carrier_keeps_the_physical_call_and_landing_pad() {
    let dst = Reg(0);
    for (id, bytes, insufficient) in [
        (ID, 8, true),
        (TypeId::INT, 8, false),
        (ID, 16, false),
        (ID, 4, false),
    ] {
        let mut vm = warm(dst);
        let value = Value::from_ptr(vm.state.heap.alloc(id, bytes).unwrap().as_ptr());
        let s = enter(&mut vm, value);
        if insufficient {
            s.config.max_instructions = 105;
        }
        step(s);
        assert_eq!(s.call_stack.depth(), 2);
        assert_eq!(s.pc(), 0);
        assert_eq!(s.global_instruction_count, 101);
        assert_eq!(s.get_reg(Reg(0)).to_bits(), value.to_bits());
        step(s);
        assert_eq!(s.exception_handlers.len(), 1);
    }
}

#[test]
fn transfer_rejects_mutation_uninitialized_inputs_and_unmatched_scopes() {
    for op in [
        I::SetF {
            obj: Reg(0),
            field_idx: 0,
            value: Reg(0),
        },
        I::Mov {
            dst: Reg(2),
            src: Reg(1),
        },
        I::TryEnd,
    ] {
        let mut changed = body();
        changed[1] = op;
        let vm = cold(Reg(0), &changed);
        let f = vm.state.module.get_function(FORWARD).unwrap();
        assert!(Transfer::build(&vm.state, f).is_none());
    }
    for handler_offset in [4, 6] {
        let mut changed = body();
        changed[0] = I::TryBegin { handler_offset };
        // A typed cleanup ending in Rethrow must be targeted at its
        // first DropTyped. Use ordinary valid boundaries here to exercise
        // plan admission after the independent image verifier.
        changed[6] = I::RetV;
        let vm = cold(Reg(0), &changed);
        let f = vm.state.module.get_function(FORWARD).unwrap();
        assert!(Transfer::build(&vm.state, f).is_none());
    }
    let vm = cold(Reg(0), &body());
    let mut f = vm.state.module.get_function(FORWARD).unwrap().clone();
    assert!(Transfer::build(&vm.state, &f).is_some());
    f.semantic_return = Some(TypeRef::Concrete(TypeId::PTR));
    assert!(Transfer::build(&vm.state, &f).is_none());
    f.semantic_return = Some(TY);
    f.owned_value_parameters = false;
    assert!(Transfer::build(&vm.state, &f).is_none());

    // Matching annotations cannot instantiate a non-generic descriptor.
    f.owned_value_parameters = true;
    let wrong = TypeRef::Instantiated {
        base: ID,
        args: [TypeRef::Concrete(TypeId::INT)].into(),
    };
    f.params[0].type_ref = wrong.clone();
    f.return_type = wrong.clone();
    f.semantic_return = Some(wrong.clone());
    f.semantic_params = Some(List::from_iter([Some(wrong)]));
    assert!(Transfer::build(&vm.state, &f).is_none());
}

#[test]
fn only_in_place_transfers_can_suspend_caller_ownership() {
    for (dst, marker, admitted) in [(Reg(0), 1, true), (Reg(1), 1, false), (Reg(0), 2, false)] {
        let mut vm = warm(dst);
        let arg = Value::from_ptr(vm.state.heap.alloc(ID, 8).unwrap().as_ptr());
        let s = enter(&mut vm, arg);
        validate_frame_parameter_convention(s).unwrap();
        // Probe selected_call directly after resolution. A cold unresolved
        // Call would itself clear the parent's marker before this guard.
        s.transient.local_lists.deferred.depth = marker;
        let version = s.registers.get_generation_epoch(0);
        let steps = s.global_instruction_count;
        assert_eq!(
            super::super::selected_call(s, FORWARD, None, RegRange::new(Reg(0), 1), dst),
            admitted
        );
        assert_eq!(s.transient.local_lists.deferred.depth, marker);
        assert_eq!(s.registers.get_generation_epoch(0), version);
        assert_eq!(s.get_reg(Reg(0)).to_bits(), arg.to_bits());
        assert_eq!(s.get_reg(Reg(1)).to_bits(), Value::unit().to_bits());
        assert_eq!(
            s.global_instruction_count,
            steps + if admitted { 5 } else { 0 }
        );
        assert_eq!(s.call_stack.depth(), 1);
    }
}

#[test]
fn in_place_transfer_cannot_hide_stack_pressure_or_a_mutable_poll() {
    use crate::interpreter::{CallStack, dispatch_table::POLL_MASK};
    use std::sync::{Arc, atomic::AtomicBool};

    for poll in [false, true] {
        let mut vm = warm(Reg(0));
        if !poll {
            vm.state.call_stack = CallStack::with_max_depth(1);
        }
        let arg = Value::from_ptr(vm.state.heap.alloc(ID, 8).unwrap().as_ptr());
        let s = enter(&mut vm, arg);
        validate_frame_parameter_convention(s).unwrap();
        s.transient.local_lists.deferred.depth = 1;
        if poll {
            s.global_instruction_count = POLL_MASK;
            s.config.timeout_ms = 0;
            s.config.cancel_flag = Some(Arc::new(AtomicBool::new(false)));
        }
        let version = s.registers.get_generation_epoch(0);
        let steps = s.global_instruction_count;
        let top = s.registers.top();
        assert!(!super::super::selected_call(
            s,
            FORWARD,
            None,
            RegRange::new(Reg(0), 1),
            Reg(0),
        ));
        assert_eq!(s.transient.local_lists.deferred.depth, 1);
        assert_eq!(s.registers.get_generation_epoch(0), version);
        assert_eq!(s.get_reg(Reg(0)).to_bits(), arg.to_bits());
        assert_eq!(s.registers.top(), top);
        assert_eq!(s.call_stack.depth(), 1);
        assert_eq!(s.global_instruction_count, steps);
        if poll {
            s.config.cancel_flag = None;
            assert!(super::super::selected_call(
                s,
                FORWARD,
                None,
                RegRange::new(Reg(0), 1),
                Reg(0),
            ));
        }
    }
}

fn setup() -> List<I> {
    List::from_iter([
        I::New {
            dst: Reg(1),
            type_id: ID.0,
            field_count: 1,
        },
        I::LoadI {
            dst: Reg(2),
            value: -13,
        },
        I::SetF {
            obj: Reg(1),
            field_idx: 0,
            value: Reg(2),
        },
        I::Call {
            dst: Reg(1),
            func_id: FORWARD.0,
            args: RegRange::new(Reg(1), 1),
        },
        I::Mov {
            dst: Reg(3),
            src: Reg(1),
        },
        I::TryBegin { handler_offset: 3 },
        I::TryEnd,
        I::Ret { value: Reg(3) },
        I::RethrowException,
    ])
}

fn at_new(vm: &mut Interpreter) -> &mut InterpreterState {
    let s = enter(vm, Value::unit());
    validate_frame_parameter_convention(s).unwrap();
    let mut pc = 0;
    assert!(matches!(
        crate::bytecode::decode_instruction(&s.module.bytecode, &mut pc).unwrap(),
        I::New { .. }
    ));
    s.set_pc(pc as u32);
    s.global_instruction_count += 1;
    s
}

fn warm_setup(ir: &[I]) -> Interpreter {
    let mut vm = cold_with_main(ir, &body());
    for _ in 0..3 {
        let _ = vm
            .execute_function_with_args(ROOT, &[Value::unit()])
            .unwrap();
    }
    vm
}

#[test]
fn prefix_reads_no_physical_owner_and_agrees_with_real_entry() {
    let mut vm = warm_setup(&setup());
    let s = at_new(&mut vm);
    let issued = s.heap.stats().total_allocs;
    let pc = s.pc();
    let plan = constructor::preview(s, Reg(1), ID, 1).unwrap();
    assert_eq!(plan.transfer, FORWARD);
    assert_eq!(plan.transfer_width, WIDTH);
    assert_eq!(plan.fields[0].try_as_i64(), Some(-13));
    assert_eq!(plan.writes, 0b1110);
    assert_eq!(plan.aliases, 0b1010);
    assert!(plan.consumed_by(Reg(3), Reg(1)));
    assert!(!plan.consumed_by(Reg(3), Reg(3)));
    assert!(!plan.consumed_by(Reg(3), Reg(2)));
    assert!(plan.landing > plan.header);
    assert_eq!(plan.end, 111);
    assert_eq!((s.pc(), s.global_instruction_count), (pc, 101));
    assert_eq!(s.heap.stats().total_allocs, issued);
    assert_eq!(s.exception_handlers.len(), 0);
    assert!(s.get_reg(Reg(1)).is_unit());
    s.config.count_instructions = true;
    s.set_pc(0);
    s.global_instruction_count -= 1;
    for _ in 0..11 {
        step(s);
    }
    assert_eq!(
        (s.pc(), s.global_instruction_count),
        (plan.header, plan.end)
    );
    assert_eq!(
        s.exception_handlers.peek().unwrap().handler_pc,
        plan.landing as usize
    );
    assert_eq!(s.heap.stats().total_allocs, issued + 1);
    assert_eq!(s.get_reg(Reg(3)).bits(), s.get_reg(Reg(1)).bits());
    let v = s.get_reg(Reg(3));
    let obj = s
        .heap
        .get_object(v.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE))
        .unwrap();
    assert_eq!(
        obj.data_slice(),
        plan.fields[0].bits().to_ne_bytes().as_slice()
    );
}

#[test]
fn prefix_refuses_cold_changed_or_observable_edges_before_issuing_a_slot() {
    let mut cold = cold_with_main(&setup(), &body());
    assert!(constructor::preview(at_new(&mut cold), Reg(1), ID, 1).is_none());
    let mut vm = warm_setup(&setup());
    let s = at_new(&mut vm);
    let pc = s.pc();
    let issued = s.heap.stats().total_allocs;
    let ok = |s: &mut InterpreterState| constructor::preview(s, Reg(1), ID, 1).is_some();
    assert!(ok(s));
    assert!(constructor::preview(s, Reg(1), ID, 2).is_none());
    assert!(constructor::preview(s, Reg(2), ID, 1).is_none());
    s.config.max_instructions = 110;
    assert!(!ok(s));
    s.config.max_instructions = 111;
    assert!(ok(s));
    s.config.max_instructions = 0;
    s.config.count_instructions = true;
    assert!(!ok(s));
    s.config.count_instructions = false;
    s.global_instruction_count = 249;
    s.config.cancel_flag = Some(std::sync::Arc::new(std::sync::atomic::AtomicBool::new(
        false,
    )));
    assert!(!ok(s));
    s.global_instruction_count = 101;
    s.config.cancel_flag = None;
    assert!(ok(s));
    s.intercept_verdicts.clear();
    assert!(!ok(s));
    assert_eq!((s.pc(), s.global_instruction_count), (pc, 101));
    assert_eq!(s.heap.stats().total_allocs, issued);
    assert!(s.get_reg(Reg(1)).is_unit());
    assert_eq!(s.exception_handlers.len(), 0);
}

#[test]
fn prefix_refuses_exposure_but_preserves_all_names_of_the_owner() {
    let mut ir = setup();
    ir[4] = I::Mov {
        dst: Reg(3),
        src: Reg(1),
    };
    ir.insert(
        5,
        I::Mov {
            dst: Reg(0),
            src: Reg(1),
        },
    );
    let mut vm = warm_setup(&ir);
    let plan = constructor::preview(at_new(&mut vm), Reg(1), ID, 1).unwrap();
    assert_eq!(plan.aliases, 0b1011);
    assert!(!plan.consumed_by(Reg(3), Reg(1)));
    let mut ir = setup();
    ir[1] = I::Mov {
        dst: Reg(2),
        src: Reg(1),
    };
    let mut vm = warm_setup(&ir);
    assert!(constructor::preview(at_new(&mut vm), Reg(1), ID, 1).is_none());
    let mut ir = setup();
    ir[1] = I::Mov {
        dst: Reg(2),
        src: Reg(0),
    };
    let mut vm = warm_setup(&ir);
    assert!(constructor::preview(at_new(&mut vm), Reg(1), ID, 1).is_none());
}

#[test]
fn prefix_distinguishes_high_owners_and_fields_across_mask_collisions() {
    for [owner, field, receiver] in [[77, 78, 81], [77, 141, 205]] {
        let mut ir = setup();
        ir[0] = I::New {
            dst: Reg(owner),
            type_id: ID.0,
            field_count: 1,
        };
        ir[1] = I::LoadI {
            dst: Reg(field),
            value: -13,
        };
        ir[2] = I::SetF {
            obj: Reg(owner),
            field_idx: 0,
            value: Reg(field),
        };
        ir[3] = I::Call {
            dst: Reg(owner),
            func_id: FORWARD.0,
            args: RegRange::new(Reg(owner), 1),
        };
        ir[4] = I::Mov {
            dst: Reg(receiver),
            src: Reg(owner),
        };
        ir[7] = I::Ret { value: Reg(receiver) };
        let mut vm = cold_with_slots(&ir, &body(), receiver + 1);
        for _ in 0..3 {
            vm.execute_function_with_args(ROOT, &[Value::unit()]).unwrap();
        }
        let s = at_new(&mut vm);
        let plan = constructor::preview(s, Reg(owner), ID, 1).unwrap();
        assert_eq!(plan.fields[0].try_as_i64(), Some(-13));
        assert_eq!(plan.writes.count_ones(), 3);
        assert!(plan.consumed_by(Reg(receiver), Reg(owner)));
        assert!(!plan.consumed_by(Reg(receiver), Reg(field)));
        assert!(!plan.consumed_by(Reg(receiver), Reg(owner % 64)));
        assert!(!plan.consumed_by(Reg(receiver % 64), Reg(owner)));
    }
}
