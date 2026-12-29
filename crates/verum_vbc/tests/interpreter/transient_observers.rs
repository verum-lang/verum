//! The same decoded program through real projection and both method calls.
//! Check frame-local ownership at the second observer, not just the result.
use super::*;
use crate::{
    Value,
    bytecode::{decode_instruction, encode_instructions_with_fixup},
    instruction::{BinaryFloatOp, CompareOp, Instruction as I, Reg, RegRange},
    interpreter::{
        Interpreter, InterpreterConfig, InterpreterImage,
        dispatch_table::{DISPATCH_TABLE, DispatchResult},
    },
    module::{Constant, FunctionDescriptor, FunctionId, ParamDescriptor, VbcModule},
    serialize::serialize_module,
    types::{
        FieldDescriptor, TypeDescriptor, TypeId, TypeKind, TypeRef, VariantDescriptor, VariantKind,
    },
};

const ITEM: TypeId = TypeId(TypeId::FIRST_USER);
const FLOAT: TypeRef = TypeRef::Concrete(TypeId::FLOAT);
const INT: TypeRef = TypeRef::Concrete(TypeId::INT);
const MAIN: FunctionId = FunctionId(0);
const OWNER: Reg = Reg(2);
const WIDTH: u16 = 11;
const OUTER: Reg = Reg(10);

fn add(m: &mut VbcModule, mut f: FunctionDescriptor, ops: &[I]) {
    f.id = FunctionId(m.functions.len() as u32);
    f.has_source_body = true;
    f.semantic_return = Some(f.return_type.clone());
    f.semantic_params = Some(f.params.iter().map(|p| Some(p.type_ref.clone())).collect());
    f.bytecode_offset = m.bytecode.len() as u32;
    f.bytecode_length = encode_instructions_with_fixup(ops, &mut m.bytecode) as u32;
    m.add_function(f);
}

fn machine_with_branch(branch: Maybe<CompareOp>) -> Interpreter {
    fixture(branch, false)
}

fn fixture(branch: Maybe<CompareOp>, nested: bool) -> Interpreter {
    let mut m = VbcModule::new("project".into());
    let mut ty = TypeDescriptor {
        id: ITEM,
        name: m.intern_string("Item"),
        kind: TypeKind::Sum,
        ..Default::default()
    };
    ty.variants.push(VariantDescriptor {
        name: m.intern_string("End"),
        tag: 0,
        ..Default::default()
    });
    let mut item = VariantDescriptor {
        name: m.intern_string("Present"),
        tag: 1,
        kind: VariantKind::Tuple,
        arity: 1,
        payload: Some(INT),
        ..Default::default()
    };
    item.fields.push(FieldDescriptor {
        name: m.intern_string("_0"),
        type_ref: INT,
        declaration_type: Some(INT),
        ..Default::default()
    });
    ty.variants.push(item);
    m.types.push(ty);
    m.header.type_table_count = 1;
    let constant = m.add_constant(Constant::Float(2.0));
    let selector = m.intern_string("Float.project");
    let mut main = FunctionDescriptor::new(m.intern_string("main"));
    main.register_count = WIDTH;
    main.return_type = FLOAT;
    let call = |dst| I::CallM {
        receiver: Reg(7),
        dst,
        method_id: selector.0,
        args: RegRange::default(),
    };
    let read = I::GetE {
        dst: Reg(6),
        arr: Reg(0),
        idx: Reg(5),
    };
    let mut ops = verum_common::List::from_iter([
        I::NewList {
            dst: Reg(0),
            capacity_hint: 1,
        },
        I::LoadK {
            dst: Reg(6),
            const_id: constant.0,
        },
        I::ListPush {
            list: Reg(0),
            val: Reg(6),
        },
        I::LoadI {
            dst: Reg(1),
            value: 0,
        },
        I::Call {
            dst: OWNER,
            func_id: 1,
            args: RegRange::new(Reg(1), 1),
        },
        I::IsVar {
            dst: Reg(3),
            value: OWNER,
            tag: 0,
        },
        I::JmpIf {
            cond: Reg(3),
            offset: if branch.is_some() { 13 } else { 10 },
        },
        I::GetVariantData {
            dst: Reg(4),
            variant: OWNER,
            field: 0,
        },
        I::Mov {
            dst: Reg(5),
            src: Reg(4),
        },
        read.clone(),
        I::BinaryF {
            op: BinaryFloatOp::Add,
            dst: Reg(7),
            a: Reg(6),
            b: Reg(6),
        },
        call(Reg(8)),
        read,
        I::BinaryF {
            op: BinaryFloatOp::Add,
            dst: Reg(7),
            a: Reg(6),
            b: Reg(8),
        },
        call(Reg(9)),
        I::Ret { value: Reg(9) },
        I::Ret { value: Reg(6) },
    ]);
    if let Some(op) = branch {
        let _ = ops.splice(
            12..12,
            [
                I::CmpF {
                    op,
                    dst: Reg(3),
                    a: Reg(8),
                    b: Reg(6),
                },
                I::JmpNot {
                    cond: Reg(3),
                    offset: 2,
                },
                I::Ret { value: Reg(8) },
            ],
        );
    }
    if nested {
        assert!(branch.is_none());
        // A backedge targeting the inner producer makes the first
        // projection live across any number of inner dynamic calls.
        let _ = ops.splice(
            4..4,
            [
                I::Call {
                    dst: OUTER,
                    func_id: 1,
                    args: RegRange::new(Reg(1), 1),
                },
                I::IsVar {
                    dst: Reg(3),
                    value: OUTER,
                    tag: 0,
                },
                I::JmpIf {
                    cond: Reg(3),
                    offset: 17,
                },
                I::GetVariantData {
                    dst: Reg(4),
                    variant: OUTER,
                    field: 0,
                },
                // Three plain observers span the outer lifetime. Its proof must
                // stay deferred through both inner calls and the backedge.
                I::Mov {
                    dst: Reg(7),
                    src: Reg(6),
                },
                call(Reg(8)),
            ],
        );
        ops[12] = I::JmpIf {
            cond: Reg(3),
            offset: 11,
        };
        ops.insert(
            21,
            I::JmpIf {
                cond: Reg(3),
                offset: -11,
            },
        );
    }
    add(&mut m, main, &ops);
    let mut produce = FunctionDescriptor::new(m.intern_string("produce"));
    produce.register_count = 3;
    produce.return_type = TypeRef::Concrete(ITEM);
    produce.params.push(ParamDescriptor {
        name: m.intern_string("value"),
        type_ref: INT,
        ..Default::default()
    });
    add(
        &mut m,
        produce,
        &[
            I::MakeVariantTyped {
                dst: Reg(1),
                type_id: ITEM.0,
                tag: 1,
                field_count: 1,
            },
            I::SetVariantData {
                variant: Reg(1),
                field: 0,
                value: Reg(0),
            },
            I::Mov {
                dst: Reg(2),
                src: Reg(1),
            },
            I::Ret { value: Reg(2) },
        ],
    );
    let mut f = FunctionDescriptor::new(selector);
    f.register_count = 2;
    f.return_type = FLOAT;
    f.params.push(ParamDescriptor {
        name: m.intern_string("self"),
        type_ref: FLOAT,
        ..Default::default()
    });
    add(
        &mut m,
        f,
        &[
            I::BinaryF {
                op: BinaryFloatOp::Add,
                dst: Reg(1),
                a: Reg(0),
                b: Reg(0),
            },
            I::Ret { value: Reg(1) },
        ],
    );
    m.header.function_table_count = 3;
    let mut vm = InterpreterImage::decode(&serialize_module(&m).unwrap())
        .unwrap()
        .instantiate(InterpreterConfig::default())
        .unwrap();
    vm.state.config.count_instructions = false;
    for _ in 0..3 {
        let expected = if matches!(branch, Some(CompareOp::Gt)) {
            8.0
        } else {
            20.0
        };
        assert_eq!(
            vm.execute_function(MAIN).unwrap().try_as_f64(),
            Some(expected)
        );
    }
    vm
}

fn step(s: &mut InterpreterState) -> DispatchResult {
    let f = s
        .module
        .get_function(s.call_stack.current().unwrap().function)
        .unwrap();
    // The three full runs already validated these exact entries. Only
    // by-value primitive arguments are used in this wire-step fixture.
    assert!(
        f.params
            .iter()
            .all(|p| p.type_ref == INT || p.type_ref == FLOAT)
    );
    s.call_stack
        .current_mut()
        .unwrap()
        .parameter_convention_checked = true;
    let opcode = s.module.bytecode[(f.bytecode_offset + s.pc()) as usize];
    s.global_instruction_count += 1;
    s.set_pc(s.pc() + 1);
    DISPATCH_TABLE[usize::from(opcode)](s).unwrap()
}

fn project(s: &mut InterpreterState, budget: u64) -> u32 {
    assert!(!s.transient.enter(0, &s.module));
    s.call_stack.push_frame(MAIN, WIDTH, 0, Reg(0)).unwrap();
    s.registers.push_frame(WIDTH);
    for _ in 0..11 {
        assert!(matches!(step(s), DispatchResult::Continue));
    }
    let mut pc = s.pc() as usize;
    assert!(matches!(
        decode_instruction(&s.module.bytecode, &mut pc).unwrap(),
        I::GetVariantData { .. }
    ));
    s.config.max_instructions = s.global_instruction_count + 1 + budget;
    assert!(matches!(step(s), DispatchResult::Continue));
    pc as u32
}

#[test]
fn graph_enters_only_on_a_live_unchanged_observation() {
    let mut vm = machine_with_branch(None);
    let s = &mut vm.state;
    let start = project(s, 0);
    assert_eq!(s.pc(), start);
    assert_eq!(s.transient.watched_result(), Some(OWNER));
    s.config.max_instructions = 0;
    assert!(checked_slot(s).is_some());
    s.set_pc(start + 1);
    assert!(checked_slot(s).is_none());
    s.set_pc(start);
    s.config.count_instructions = true;
    assert!(checked_slot(s).is_none());
    s.config.count_instructions = false;
    let owner = s.get_reg(OWNER);
    s.set_reg(OWNER, Value::unit());
    assert!(checked_slot(s).is_none());
    s.set_reg(OWNER, owner);
    assert!(checked_slot(s).is_some());
    let count = s.global_instruction_count;
    s.registers
        .bump_generation(s.reg_base() + u32::from(OWNER.0));
    assert!(checked_slot(s).is_none());
    resume(s);
    assert_eq!((s.pc(), s.global_instruction_count), (start, count));
    assert!(s.heap.contains(owner.as_ptr()));
}

#[test]
fn every_prefix_leaves_the_real_ticket_until_both_observers_select() {
    for budget in 0..=11 {
        let mut vm = machine_with_branch(None);
        let s = &mut vm.state;
        let start = s.global_instruction_count;
        let frees = s.heap.stats().total_frees;
        let after = project(s, budget);
        let used = s.global_instruction_count - start - 12;
        assert!(used <= budget);
        if budget == 11 {
            assert!(s.pc() > after, "no graph execution");
        }
        if used < 11 {
            assert_eq!(s.transient.watched_result(), Some(OWNER));
            assert!(s.heap.contains(s.get_reg(OWNER).as_ptr()));
            assert_eq!(s.heap.stats().total_frees, frees);
        }
        s.config.max_instructions = 0;
        let mut result = None;
        for _ in 0..12 {
            if let DispatchResult::FinalReturn(value) = step(s) {
                result = value.try_as_f64();
                break;
            }
        }
        assert_eq!(result, Some(20.0));
        assert_eq!(s.global_instruction_count - start, 24);
        assert_eq!(s.heap.stats().total_frees, frees + 1);
        assert_eq!(s.transient.watched_result(), None);
    }
}

#[test]
fn early_return_retains_the_watch_and_the_taken_arm_discharges_it() {
    for (op, early) in [(CompareOp::Lt, false), (CompareOp::Gt, true)] {
        let mut vm = machine_with_branch(Some(op));
        let s = &mut vm.state;
        let start = s.global_instruction_count;
        let frees = s.heap.stats().total_frees;
        project(s, 13);
        assert_eq!(
            s.global_instruction_count - start,
            if early { 20 } else { 25 }
        );
        if early {
            assert_eq!(s.transient.watched_result(), Some(OWNER));
            assert!(s.heap.contains(s.get_reg(OWNER).as_ptr()));
            assert_eq!(s.heap.stats().total_frees, frees);
        } else {
            assert_eq!(s.transient.watched_result(), None);
            assert_eq!(s.heap.stats().total_frees, frees + 1);
        }
        s.config.max_instructions = 0;
        let DispatchResult::FinalReturn(result) = step(s) else {
            panic!("expected terminal return")
        };
        assert_eq!(result.try_as_f64(), Some(if early { 8.0 } else { 20.0 }));
    }
}

fn enter_inner_projection(s: &mut InterpreterState) {
    let start = s.global_instruction_count;
    // 4 setup, 8 outer producer and projection, 4 unary observation,
    // 7 inner producer and tag guard. A warmed method may run atomically.
    while s.global_instruction_count - start < 23 {
        assert!(matches!(step(s), DispatchResult::Continue));
    }
    assert_eq!(s.global_instruction_count - start, 23);
    let mut pc = s.pc() as usize;
    assert!(matches!(
        decode_instruction(&s.module.bytecode, &mut pc).unwrap(),
        I::GetVariantData { variant: OWNER, .. }
    ));
}

#[test]
fn live_outer_projection_survives_inner_graph_until_actual_frame_exit() {
    let mut vm = fixture(None, true);
    let s = &mut vm.state;
    assert!(!s.transient.enter(0, &s.module));
    s.call_stack.push_frame(MAIN, WIDTH, 0, Reg(0)).unwrap();
    s.registers.push_frame(WIDTH);
    let frees = s.heap.stats().total_frees;
    enter_inner_projection(s);
    assert_eq!(s.transient.local_lists.deferred.depth, 1);
    let outer = s.get_reg(OUTER);
    let start = s.global_instruction_count;
    assert!(matches!(step(s), DispatchResult::Continue));
    assert_eq!(s.global_instruction_count - start, 12);
    assert_eq!(s.heap.stats().total_frees, frees + 1);
    assert!(s.heap.contains(outer.as_ptr()));
    assert_eq!(s.transient.watched_result(), None);
    assert_eq!(s.transient.local_lists.deferred.depth, 1);
    assert!(matches!(step(s), DispatchResult::Continue));
    let DispatchResult::FinalReturn(result) = step(s) else {
        panic!("expected return")
    };
    assert_eq!(result.try_as_f64(), Some(20.0));
    assert_eq!(s.heap.stats().total_frees, frees + 2);
    assert!(!s.heap.contains(outer.as_ptr()));
}

#[test]
fn outer_generation_or_destination_conflict_denies_graph_execution() {
    let mut vm = fixture(None, true);
    let s = &mut vm.state;
    assert!(!s.transient.enter(0, &s.module));
    s.call_stack.push_frame(MAIN, WIDTH, 0, Reg(0)).unwrap();
    s.registers.push_frame(WIDTH);
    enter_inner_projection(s);
    s.config.max_instructions = s.global_instruction_count + 1;
    assert!(matches!(step(s), DispatchResult::Continue));
    s.config.max_instructions = 0;
    assert_eq!(s.transient.local_lists.deferred.depth, 1);
    assert_eq!(s.transient.watched_result(), Some(OWNER));
    assert!(
        s.transient
            .local_lists
            .permits_numeric_graph(s, Some(Reg(8)))
    );
    assert!(
        !s.transient
            .local_lists
            .permits_numeric_graph(s, Some(OUTER))
    );
    s.registers.bump_generation(u32::from(OUTER.0));
    let before = (
        s.pc(),
        s.global_instruction_count,
        s.heap.stats().total_frees,
    );
    resume(s);
    assert_eq!(
        (
            s.pc(),
            s.global_instruction_count,
            s.heap.stats().total_frees
        ),
        before
    );
    assert_eq!(s.transient.watched_result(), Some(OWNER));
}
