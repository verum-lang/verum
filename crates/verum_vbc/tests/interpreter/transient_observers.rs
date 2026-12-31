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
    observer_program(branch, nested, false)
}

fn observer_program(branch: Maybe<CompareOp>, nested: bool, retire: bool) -> Interpreter {
    producer_with_guard(branch, nested, retire, None)
}

fn producer_with_guard(
    branch: Maybe<CompareOp>,
    nested: bool,
    retire: bool,
    jump_on: Maybe<bool>,
) -> Interpreter {
    observer_with_moves(branch, nested, retire, jump_on, false)
}

fn observer_with_moves(
    branch: Maybe<CompareOp>,
    nested: bool,
    retire: bool,
    jump_on: Maybe<bool>,
    reuse: bool,
) -> Interpreter {
    observer_program_with_return(branch, nested, retire, jump_on, reuse, false)
}

fn observer_program_with_return(
    branch: Maybe<CompareOp>,
    nested: bool,
    retire: bool,
    jump_on: Maybe<bool>,
    reuse: bool,
    repeat: bool,
) -> Interpreter {
    assert!(!reuse || jump_on == Some(true));
    assert!(jump_on.is_none() || !retire);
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
    if let Some(on_true) = jump_on {
        assert!(branch.is_none() && !nested);
        // R1 or R8 is an input from before the producer, while R5 is
        // a move of the incoming projection. Neither can be cached.
        let read = ops[9].clone();
        let add = ops[10].clone();
        ops[6] = I::JmpIf {
            cond: Reg(3),
            offset: 9,
        };
        let _ = ops.splice(
            9..15,
            [
                I::CmpI {
                    op: CompareOp::Ne,
                    dst: Reg(3),
                    a: if on_true { Reg(1) } else { Reg(8) },
                    b: Reg(5),
                },
                if on_true {
                    I::JmpIf {
                        cond: Reg(3),
                        offset: 5,
                    }
                } else {
                    I::JmpNot {
                        cond: Reg(3),
                        offset: 5,
                    }
                },
                read,
                add,
                call(Reg(9)),
            ],
        );
        if reuse {
            // Keep the original five-instruction prelude. R1 is zero during
            // warmup. The test changes only the caller after argument copy.
            ops[6] = I::JmpIf {
                cond: Reg(3),
                offset: 13,
            };
            ops[9] = I::CmpI {
                op: CompareOp::Lt,
                dst: Reg(3),
                a: Reg(8),
                b: Reg(5),
            };
            // Only the outer target crosses the inserted moves. The inner
            // jump still skips GetE, BinaryF, CallM and the successful Ret.
            let _ = ops.splice(
                9..9,
                [
                    I::Mov {
                        dst: Reg(10),
                        src: Reg(1),
                    },
                    I::Mov {
                        dst: Reg(1),
                        src: Reg(5),
                    },
                    I::Mov {
                        dst: Reg(8),
                        src: Reg(10),
                    },
                    I::Mov {
                        dst: Reg(10),
                        src: Reg(5),
                    },
                ],
            );
        }
        if !on_true {
            // This time Ne succeeds. Keep the projected List index at zero.
            ops.insert(
                4,
                I::LoadI {
                    dst: Reg(8),
                    value: 1,
                },
            );
        }
    }
    if retire {
        assert!(branch.is_none() && !nested);
        // This slot is overwritten before the next use. The retirement
        // still owes one generation to any reference into the parent.
        ops.insert(
            12,
            I::DropTyped {
                src: Reg(7),
                type_ref: FLOAT,
            },
        );
        ops[6] = I::JmpIf {
            cond: Reg(3),
            offset: 11,
        };
    }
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
    if repeat {
        // Keep the old threshold in R6. The first turn returns to the
        // producer and the next one must leave through the early Ret.
        assert!(!reuse && !retire && !nested && branch.is_none());
        for op in ops.iter_mut().skip(9) {
            match op {
                I::GetE { dst, .. } => *dst = Reg(10),
                I::BinaryF { a, b, .. } => {
                    *a = Reg(10);
                    if *b == Reg(6) {
                        *b = Reg(10);
                    }
                }
                _ => {}
            }
        }
        let last = ops.len() - 2;
        let _ = ops.splice(
            last..last + 1,
            [
                I::CmpF {
                    op: CompareOp::Gt,
                    dst: Reg(3),
                    a: Reg(9),
                    b: Reg(6),
                },
                I::DropTyped {
                    src: Reg(7),
                    type_ref: FLOAT,
                },
                I::JmpIf {
                    cond: Reg(3),
                    offset: 2,
                },
                I::Ret { value: Reg(9) },
                I::Mov {
                    dst: Reg(6),
                    src: Reg(9),
                },
                I::LoadUnit { dst: Reg(8) },
                I::Jmp { offset: 2 },
                I::LoadUnit { dst: Reg(8) },
                I::Mov {
                    dst: Reg(7),
                    src: Reg(8),
                },
                I::Jmp {
                    offset: 4 - (last as i32 + 9),
                },
            ],
        );
        let end = ops.len() as i32 - 1;
        ops[6] = I::JmpIf {
            cond: Reg(3),
            offset: end - 6,
        };
        if jump_on == Some(true) {
            ops[10] = I::JmpIf {
                cond: Reg(3),
                offset: end - 10,
            };
        }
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
        let expected = if jump_on.is_some() || matches!(branch, Some(CompareOp::Gt)) {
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
    // Stop before the projection so this test exercises the materialized
    // owner independently of the private constructor route.
    s.config.max_instructions = s.global_instruction_count + 11;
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
    s.config.max_instructions = start + 23;
    while s.global_instruction_count - start < 23 {
        assert!(matches!(step(s), DispatchResult::Continue));
    }
    s.config.max_instructions = 0;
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
fn constructor(s: &mut InterpreterState, nested: bool) -> super::super::Candidate {
    assert!(!s.transient.enter(0, &s.module));
    s.call_stack.push_frame(MAIN, WIDTH, 0, Reg(0)).unwrap();
    s.registers.push_frame(WIDTH);
    let before = s.global_instruction_count;
    let steps = if nested { 17 } else { 5 };
    while s.global_instruction_count - before < steps {
        assert!(matches!(step(s), DispatchResult::Continue));
    }
    let f = s.module.get_function(FunctionId(1)).unwrap();
    let mut pc = f.bytecode_offset as usize;
    let I::MakeVariantTyped {
        dst,
        type_id,
        tag,
        field_count,
    } = decode_instruction(&s.module.bytecode, &mut pc).unwrap()
    else {
        panic!("constructor")
    };
    let pos = pc as u32 - f.bytecode_offset;
    let current = s.call_stack.current_mut().unwrap();
    assert_eq!(current.function, FunctionId(1));
    assert_eq!(current.pc, 0);
    current.parameter_convention_checked = true;
    s.global_instruction_count += 1;
    s.set_pc(pos);
    super::super::prepare(
        s,
        dst,
        TypeId(type_id),
        tag,
        field_count,
        InterpreterState::get_reg,
    )
    .unwrap()
}

#[test]
fn preflight_only_accepts_both_confirmed_calls_and_matches_the_live_return() {
    for (branch, nested, early) in [
        (Some(CompareOp::Gt), false, true),
        (Some(CompareOp::Lt), false, false),
        (None, true, false),
    ] {
        let mut vm = fixture(branch, nested);
        let s = &mut vm.state;
        let start = s.global_instruction_count;
        let pending = constructor(s, nested);
        let parent = s.call_stack.parent().unwrap().reg_base;
        let pc = s.pc();
        let count = s.global_instruction_count;
        let allocated = s.heap.stats().total_allocs;
        let outer = s.registers.get(parent, OUTER);
        let projected = preview(s, &pending);
        assert_eq!(projected.is_none(), early);
        assert_eq!(s.pc(), pc);
        assert_eq!(s.global_instruction_count, count);
        assert_eq!(s.heap.stats().total_allocs, allocated);
        assert_eq!(s.registers.get(parent, OUTER).bits(), outer.bits());
        if nested {
            assert!(s.heap.contains(outer.as_ptr()));
        }
        // Execute the original constructor and the actual dispatcher.
        s.set_pc(0);
        s.global_instruction_count -= 1;
        let expected = start + if nested { 24 } else { 12 };
        s.config.max_instructions = expected;
        while s.global_instruction_count < expected {
            if s.global_instruction_count + 1 == expected {
                s.config.max_instructions = 0;
            }
            assert!(matches!(step(s), DispatchResult::Continue));
        }
        if let Some(image) = projected {
            assert_eq!(s.pc(), image.resume);
            assert_eq!(s.global_instruction_count, image.due);
            assert_eq!(s.transient.watched_result(), None);
            for i in 0..WIDTH {
                if image.written & (1 << i) != 0 {
                    assert_eq!(image.slots[usize::from(i)].bits(), s.get_reg(Reg(i)).bits());
                }
            }
        } else {
            assert_eq!(s.transient.watched_result(), Some(OWNER));
            assert!(s.heap.contains(s.get_reg(OWNER).as_ptr()));
        }
        if nested {
            assert!(s.heap.contains(outer.as_ptr()));
        }
    }
}

#[test]
fn preview_miss_at_second_call_or_late_read_and_every_partial_budget_is_reversible() {
    let mut vm = machine_with_branch(Some(CompareOp::Lt));
    let s = &mut vm.state;
    let mut pending = constructor(s, false);
    let count = s.global_instruction_count;
    let end = preview(s, &pending).unwrap().due;
    for budget in count..end {
        s.config.max_instructions = budget;
        assert!(preview(s, &pending).is_none());
    }
    s.config.max_instructions = end;
    assert_eq!(preview(s, &pending).unwrap().due, end);
    pending.payload = Some(Value::from_i64(1));
    assert!(preview(s, &pending).is_none());
    pending.payload = Some(Value::from_i64(0));
    s.hessian_input = Some(crate::interpreter::autodiff_record::HessianInput {
        owner: 0,
        generation: 1,
        epoch: 0,
        data: 0,
        len: 0,
    });
    assert!(preview(s, &pending).is_none());
    s.hessian_input = None;
    // Invalidate only the second selection. The first remains valid.
    let plan = s.transient.selected(pending.slot).unwrap().1;
    let second = usize::from(plan.methods.resumes[1]);
    let f = s.module.get_function(MAIN).unwrap();
    let body = &s.module.bytecode[f.bytecode_offset as usize..];
    let mut pc = plan.after_use as usize;
    let origin = loop {
        let origin = pc;
        let op = decode_instruction(body, &mut pc).unwrap();
        assert!(pc <= second);
        if pc == second {
            assert!(matches!(op, I::CallM { .. }));
            break origin;
        }
    };
    let key =
        crate::interpreter::bound_cache::prefix::Site::parent_numeric(s, origin as u32).unwrap();
    let mut selected = s.bound_cache.prefix(&s.module, key).unwrap();
    selected.target = MAIN;
    s.bound_cache.record_prefix(&s.module, key, selected);
    assert!(preview(s, &pending).is_none());
    assert_eq!(s.global_instruction_count, count);
    assert!(s.transient.watched_result().is_none());
}

fn before_make(s: &mut InterpreterState, nested: bool) {
    let _ = constructor(s, nested);
    s.set_pc(0);
    s.global_instruction_count -= 1;
}

#[test]
fn unpublished_pair_matches_physical_projection_and_slot_epochs() {
    for (nested, branch) in [(false, Some(CompareOp::Lt)), (true, None)] {
        let mut fast = fixture(branch, nested);
        let mut slow = fixture(branch, nested);
        let a = &mut fast.state;
        let b = &mut slow.state;
        before_make(a, nested);
        before_make(b, nested);
        let af = a.heap.stats().elided_allocs;
        let bf = b.heap.stats().elided_allocs;
        let outer = a.registers.get(0, OUTER);
        let initial = a.global_instruction_count;
        let projection = b.global_instruction_count + 7;
        // Force only the physically materialized producer. Resume the
        // ordinary graph after the last charged projection instruction.
        b.config.max_instructions = projection;
        assert!(matches!(step(a), DispatchResult::Continue));
        assert_eq!(a.heap.stats().elided_allocs, af + 1);
        assert_eq!(
            a.global_instruction_count - initial,
            if nested { 18 } else { 20 }
        );
        while b.global_instruction_count + 1 < projection {
            assert!(matches!(step(b), DispatchResult::Continue));
        }
        b.config.max_instructions = 0;
        assert!(matches!(step(b), DispatchResult::Continue));
        assert_eq!(b.heap.stats().elided_allocs, bf);
        assert_eq!(a.global_instruction_count, b.global_instruction_count);
        assert_eq!(a.pc(), b.pc());
        assert_eq!(a.transient.watched_result(), None);
        assert_eq!(b.transient.watched_result(), None);
        assert!(a.get_reg(OWNER).is_unit());
        if nested {
            assert!(a.heap.contains(outer.as_ptr()));
            assert_eq!(a.get_reg(OUTER).bits(), outer.bits());
            assert_eq!(a.transient.local_lists.deferred.depth, 1);
        }
        for i in 1..OUTER.0 {
            assert_eq!(a.get_reg(Reg(i)).bits(), b.get_reg(Reg(i)).bits());
        }
        for state in [&mut *a, &mut *b] {
            assert_eq!(state.registers.top(), usize::from(WIDTH));
            state.registers.push_frame(3);
        }
        for i in 0..u32::from(WIDTH + 3) {
            assert_eq!(
                a.registers.get_generation_epoch(i),
                b.registers.get_generation_epoch(i)
            );
        }
    }
}

#[test]
fn early_arm_poll_and_late_read_miss_keep_the_physical_producer() {
    for case in 0..3 {
        let early = case == 0;
        let mut vm = machine_with_branch(Some(if early { CompareOp::Gt } else { CompareOp::Lt }));
        let s = &mut vm.state;
        before_make(s, false);
        if case == 1 {
            s.set_reg(Reg(0), Value::from_i64(1));
        }
        if case == 2 {
            s.global_instruction_count = 255 - 6;
            s.config.cancel_flag = Some(std::sync::Arc::new(std::sync::atomic::AtomicBool::new(
                true,
            )));
        }
        let count = s.global_instruction_count;
        let elided = s.heap.stats().elided_allocs;
        assert!(matches!(step(s), DispatchResult::Continue));
        assert_eq!(s.global_instruction_count, count + 1);
        assert_eq!(s.call_stack.depth(), 2);
        assert_eq!(s.heap.stats().elided_allocs, elided);
        let owner = s.get_reg(Reg(1));
        assert!(s.heap.contains(owner.as_ptr()));
        if early {
            for _ in 0..6 {
                assert!(matches!(step(s), DispatchResult::Continue));
            }
            assert_eq!(s.transient.watched_result(), Some(OWNER));
            assert_eq!(s.get_reg(OWNER).bits(), owner.bits());
            assert!(s.heap.contains(owner.as_ptr()));
        }
    }
}

#[test]
fn stale_enclosing_projection_never_authorizes_a_private_inner_pair() {
    for fault in [0, 1, 2] {
        let mut vm = fixture(None, true);
        let s = &mut vm.state;
        let pending = constructor(s, true);
        let base = s.call_stack.parent().unwrap().reg_base;
        let outer = s.registers.get(base, OUTER);
        assert_eq!(s.transient.local_lists.deferred.depth, 1);
        assert!(s.heap.contains(outer.as_ptr()));
        assert!(preview(s, &pending).is_some());
        if fault == 2 {
            let data = outer
                .as_ptr::<u8>()
                .wrapping_add(super::super::OBJECT_HEADER_SIZE);
            let object = s.heap.get_object(data).unwrap();
            // SAFETY: this is the test's own live, uniquely held scalar
            // variant. End its heap lifetime only; the retained bits are
            // never dereferenced after retirement.
            unsafe { s.heap.free(object) };
            assert!(!s.heap.contains(outer.as_ptr()));
        } else if fault == 1 {
            s.registers.bump_generation(base + u32::from(OUTER.0));
            assert_eq!(s.registers.get(base, OUTER).bits(), outer.bits());
        } else {
            s.registers.set(base, OUTER, Value::unit());
        }
        let elided = s.heap.stats().elided_allocs;
        let frees = s.heap.stats().total_frees;
        assert!(preview(s, &pending).is_none());
        s.global_instruction_count -= 1;
        s.set_pc(0);
        assert!(matches!(step(s), DispatchResult::Continue));
        assert_eq!(s.heap.stats().elided_allocs, elided);
        assert_eq!(s.heap.stats().total_frees, frees);
        assert_eq!(s.transient.local_lists.deferred.depth, 1);
        if fault != 2 {
            assert!(s.heap.contains(outer.as_ptr()));
        }
        assert!(s.heap.contains(s.get_reg(Reg(1)).as_ptr()));
    }
}

// The graph tests mutate an authenticated plan without exposing mutable
// graph internals to the VM or introducing a second fixture.
pub(in crate::interpreter) fn with_observer(
    check: impl FnOnce(&mut InterpreterState, u8, &dyn Fn(&InterpreterState) -> bool),
) {
    let mut vm = fixture(None, false);
    let s = &mut vm.state;
    let candidate = constructor(s, false);
    let slot = admit(s, &candidate).unwrap().slot;
    assert!(preview(s, &candidate).is_some());
    let pc = s.pc();
    let charged = s.global_instruction_count;
    let allocs = s.heap.stats().total_allocs;
    check(s, slot, &|state| preview(state, &candidate).is_some());
    assert_eq!(
        (
            s.pc(),
            s.global_instruction_count,
            s.heap.stats().total_allocs
        ),
        (pc, charged, allocs)
    );
}

#[test]
fn observer_route_must_replay_the_entire_ordered_certificate() {
    let mut vm = fixture(None, false);
    let s = &mut vm.state;
    let candidate = constructor(s, false);
    let expected = preview(s, &candidate).unwrap();
    let [first, second] = s
        .transient
        .selected(candidate.slot)
        .unwrap()
        .1
        .methods
        .resumes;
    for wrong in [
        &[][..],
        &[first],
        &[first, first],
        &[second, first],
        &[first, second - 1],
        &[first, second, second + 1],
    ] {
        let mut admission = admit(s, &candidate).unwrap();
        admission.resumes = wrong;
        assert!(
            s.transient
                .indexed_reads
                .preview_observers(s, admission)
                .is_none()
        );
    }
    let mut stale = admit(s, &candidate).unwrap();
    stale.start += 1;
    assert!(
        s.transient
            .indexed_reads
            .preview_observers(s, stale)
            .is_none()
    );
    let mut stale = admit(s, &candidate).unwrap();
    stale.operands[2] = Reg(WIDTH);
    assert!(
        s.transient
            .indexed_reads
            .preview_observers(s, stale)
            .is_none()
    );
    let retry = preview(s, &candidate).unwrap();
    assert_eq!(
        (retry.resume, retry.due, retry.written),
        (expected.resume, expected.due, expected.written)
    );
}

// Enter the public dispatcher on every repetition. The real first call
// can reuse the producer's retired frame, whereas a speculative caller
// must reserve an additional frame before it pops the producer.
#[test]
fn observer_entry_keeps_actual_depth_and_both_profile_sites() {
    use crate::interpreter::CallStack;
    for (depth, profile) in [(2, false), (3, false), (3, true)] {
        let mut vm = fixture(None, false);
        let before = vm.state.heap.stats().elided_allocs;
        vm.state.call_stack = CallStack::with_max_depth(depth);
        if profile {
            vm.state.enable_method_dispatch_profile(2).unwrap();
        }
        vm.state.global_instruction_count = 0;
        let value = vm.execute_function(MAIN).unwrap();
        assert_eq!(value.try_as_f64(), Some(20.0));
        assert_eq!(vm.state.global_instruction_count, 24);
        assert_eq!(vm.state.call_stack.depth(), 0);
        assert_eq!(vm.state.registers.top(), 0);
        assert_eq!(
            vm.state.heap.stats().elided_allocs - before,
            u64::from(depth == 3 && !profile)
        );
        if profile {
            let report = vm.state.method_dispatch_report().unwrap();
            assert_eq!(report.dropped_calls, 0);
            assert_eq!(report.rows.len(), 2);
            assert_ne!(report.rows[0].pc, report.rows[1].pc);
            assert!(
                report
                    .rows
                    .iter()
                    .all(|r| r.count == 1 && r.function_id == MAIN.0)
            );
        }
    }
}

// With 20 paid instructions both reads and the first CallM completed.
// A budget of 23 additionally covers the whole second method, but not
// the final Ret. No manual PC, stack or synthetic ticket is needed.
#[test]
fn observer_entry_fuel_before_second_call_and_before_return() {
    use crate::interpreter::InterpreterError;
    for limit in [20u64, 23] {
        let mut vm = fixture(None, false);
        let before = vm.state.heap.stats().elided_allocs;
        vm.state.global_instruction_count = 0;
        vm.state.config.max_instructions = limit;
        assert!(matches!(
            vm.execute_function(MAIN),
            Err(InterpreterError::InstructionLimitExceeded {count, limit: ceiling})
                if count == limit + 1 && ceiling == limit
        ));
        let state = &vm.state;
        assert_eq!(state.call_stack.depth(), 1);
        assert_eq!(state.call_stack.current().unwrap().function, MAIN);
        let f = state.module.get_function(MAIN).unwrap();
        let mut pc = f.bytecode_offset as usize + state.pc() as usize;
        let next = decode_instruction(&state.module.bytecode, &mut pc).unwrap();
        assert_eq!(state.get_reg(Reg(8)).try_as_f64(), Some(8.0));
        assert_eq!(
            state.heap.stats().elided_allocs - before,
            u64::from(limit == 23)
        );
        if limit == 20 {
            assert!(matches!(next, I::CallM { dst: Reg(9), .. }));
            assert_eq!(state.get_reg(Reg(7)).try_as_f64(), Some(10.0));
            assert!(state.get_reg(Reg(9)).is_unit());
            let owner = state.get_reg(OWNER);
            assert!(owner.is_regular_ptr() && state.heap.contains(owner.as_ptr()));
        } else {
            assert!(matches!(next, I::Ret { value: Reg(9) }));
            assert_eq!(state.get_reg(Reg(9)).try_as_f64(), Some(20.0));
            assert!(state.get_reg(OWNER).is_unit());
        }
    }
}

// Each method would fit in isolation. Only the cumulative debit of the
// overlapping windows rejects the second seed. Also check a separate live
// parent retirement whose overflow must take the real epoch path.
#[test]
fn observer_entry_accounts_for_shared_hidden_slots_and_live_parent_drop() {
    use crate::interpreter::registers::GEN_MAX;
    for (slot, reserve, retire) in [(WIDTH, 7, false), (7, 2, true)] {
        for miss in [false, true] {
            let mut vm = observer_program(None, false, retire);
            let state = &mut vm.state;
            let epoch = state.registers.global_epoch();
            let before = state.heap.stats().elided_allocs;
            // Producer: one push, two conservative reservations, two
            // virtual push/pop pairs. Caller: entry push and one DropTyped.
            state
                .registers
                .seed_observer_generation(slot, GEN_MAX - reserve + u32::from(miss));
            state.global_instruction_count = 0;
            assert_eq!(vm.execute_function(MAIN).unwrap().try_as_f64(), Some(20.0));
            let state = &vm.state;
            assert_eq!(state.global_instruction_count, 24 + u64::from(retire));
            assert_eq!(state.heap.stats().elided_allocs - before, u64::from(!miss));
            // The caller slot advances on push, DropTyped and pop. With
            // two generations left it rolls on pop, with one on DropTyped.
            // The producer slot is reused by both calls (three push/pop pairs).
            let expected = if retire {
                (crate::interpreter::registers::GEN_INITIAL + u32::from(miss), 1)
            } else {
                (GEN_MAX - 1 + u32::from(miss), 0)
            };
            assert_eq!(
                state.registers.inactive_generation_epochs::<1>(usize::from(slot)),
                [expected],
                "slot={slot}, miss={miss}"
            );
            assert_eq!(state.registers.global_epoch(), epoch + u64::from(retire));
        }
    }
}

// Start before the poll so the same observer pair would cross 256 at
// the copy in the producer, the first indexed read, the second CallM,
// or only after all obligations have been discharged (caller Ret).
#[test]
fn observer_entry_dispatches_exactly_at_cancellation_and_deadline_boundaries() {
    use crate::interpreter::InterpreterError;
    use std::{
        sync::{Arc, atomic::AtomicBool},
        time::{Duration, Instant},
    };
    for before in [248, 242, 235, 232] {
        for (cancel, expired, fuel) in [
            (Some(true), None, 0),
            (Some(true), None, 255),
            (Some(false), None, 0),
            (None, Some(true), 0),
            (None, Some(true), 255),
            (None, Some(false), 0),
        ] {
            let mut vm = fixture(None, false);
            let state = &mut vm.state;
            let allocations = state.heap.stats().elided_allocs;
            state.global_instruction_count = before;
            state.config.cancel_flag = cancel.map(|v| Arc::new(AtomicBool::new(v)));
            state.dispatch_deadline = expired.map(|past| {
                if past {
                    Instant::now()
                } else {
                    Instant::now() + Duration::from_secs(90)
                }
            });
            let stop = cancel == Some(true) || expired == Some(true);
            // A cancellation or timeout at the poll precedes a fuel stop.
            state.config.max_instructions = fuel;
            let result = vm.execute_function(MAIN);
            let state = &vm.state;
            let expect_private = before == 232 || expired == Some(false);
            assert_eq!(
                state.heap.stats().elided_allocs - allocations,
                u64::from(expect_private),
                "before={before} flag={cancel:?} expired={expired:?}"
            );
            if !stop {
                assert_eq!(result.unwrap().try_as_f64(), Some(20.0));
                assert_eq!(state.global_instruction_count, before + 24);
                continue;
            }
            assert!(matches!(
                result,
                Err(InterpreterError::InstructionLimitExceeded {
                    count: 256,
                    limit: 0
                })
            ));
            assert_eq!(state.global_instruction_count, 256);
            let frame = state.call_stack.current().unwrap();
            let f = state.module.get_function(frame.function).unwrap();
            let mut pc = f.bytecode_offset as usize + state.pc() as usize;
            let op = decode_instruction(&state.module.bytecode, &mut pc).unwrap();
            match before {
                248 => {
                    assert_eq!(frame.function, FunctionId(1));
                    assert!(matches!(
                        op,
                        I::Mov {
                            dst: Reg(2),
                            src: Reg(1)
                        }
                    ));
                }
                242 => {
                    assert_eq!(frame.function, MAIN);
                    assert!(matches!(op, I::GetE { dst: Reg(6), .. }));
                }
                235 => {
                    assert_eq!(frame.function, MAIN);
                    assert!(matches!(op, I::CallM { dst: Reg(9), .. }));
                    assert_eq!(state.get_reg(Reg(8)).try_as_f64(), Some(8.0));
                }
                _ => {
                    assert_eq!(frame.function, MAIN);
                    assert!(matches!(op, I::Ret { value: Reg(9) }));
                    assert_eq!(state.get_reg(Reg(9)).try_as_f64(), Some(20.0));
                }
            }
            if before != 232 {
                let owner = state.get_reg(if before == 248 { Reg(1) } else { OWNER });
                assert!(owner.is_regular_ptr() && state.heap.contains(owner.as_ptr()));
            } else {
                assert!(state.get_reg(OWNER).is_unit());
            }
        }
    }
}

// A threshold too high to collect still makes the dispatch poll mandatory.
// Put it between the projection and the first observer on the same entry.
#[test]
fn observer_entry_respects_cancellable_polls_only_on_crossing() {
    for (before, enabled) in [(242u64, false), (242, true), (0, true)] {
        let mut vm = fixture(None, false);
        vm.state.global_instruction_count = before;
        vm.state.config.cancel_flag = enabled.then(Default::default);
        let elided = vm.state.heap.stats().elided_allocs;
        assert_eq!(vm.execute_function(MAIN).unwrap().try_as_f64(), Some(20.0));
        assert_eq!(vm.state.global_instruction_count, before + 24);
        assert_eq!(
            vm.state.heap.stats().elided_allocs - elided,
            u64::from(!enabled || before == 0)
        );
    }
}

#[test]
fn guarded_observer_publishes_the_same_registers_as_the_real_branch() {
    let mut fast = producer_with_guard(None, false, false, Some(true));
    let mut physical = producer_with_guard(None, false, false, Some(true));
    let a = &mut fast.state;
    let b = &mut physical.state;
    before_make(a, false);
    before_make(b, false);
    let charged = a.global_instruction_count;
    let physical_charged = b.global_instruction_count;
    let af = a.heap.stats().elided_allocs;
    let bf = b.heap.stats().elided_allocs;
    b.config.max_instructions = physical_charged + 7;
    assert!(matches!(step(a), DispatchResult::Continue));
    assert_eq!(a.global_instruction_count, charged + 15);
    assert_eq!(a.heap.stats().elided_allocs, af + 1);
    assert_eq!(a.get_reg(Reg(9)).try_as_f64(), Some(8.0));
    assert!(matches!(step(b), DispatchResult::Continue));
    assert_eq!(b.global_instruction_count, physical_charged + 1);
    b.config.max_instructions = 0;
    while b.global_instruction_count < physical_charged + 15 {
        assert!(matches!(step(b), DispatchResult::Continue));
    }
    assert_eq!(b.global_instruction_count, physical_charged + 15);
    assert_eq!(b.heap.stats().elided_allocs, bf);
    assert_eq!(a.pc(), b.pc());
    assert_eq!(a.call_stack.depth(), b.call_stack.depth());
    for i in 1..WIDTH {
        let r = Reg(i);
        assert_eq!(a.get_reg(r).bits(), b.get_reg(r).bits(), "{r:?}");
        assert_eq!(
            a.registers.get_generation_epoch(u32::from(i)),
            b.registers.get_generation_epoch(u32::from(i))
        );
    }
}

#[test]
fn guarded_observer_rereads_sources_and_declines_on_poll_or_limit() {
    let mut vm = producer_with_guard(None, false, false, Some(true));
    let s = &mut vm.state;
    s.global_instruction_count = 0;
    let ticket = constructor(s, false);
    let before = s.global_instruction_count;
    let expected = preview(s, &ticket).unwrap();
    let base = s.call_stack.parent().unwrap().reg_base;
    let saved = s.registers.get(base, Reg(1));
    for v in [Value::from_i64(1), Value::unit()] {
        s.registers.set(base, Reg(1), v);
        assert!(preview(s, &ticket).is_none());
    }
    s.registers.set(base, Reg(1), saved);
    for end in ticket.due..expected.due {
        s.config.max_instructions = end;
        assert!(preview(s, &ticket).is_none());
    }
    s.config.max_instructions = expected.due;
    assert_eq!(preview(s, &ticket).unwrap().due, expected.due);
    s.config.max_instructions = 0;
    let mut moved = ticket;
    let delta = 255 - moved.due;
    s.global_instruction_count += delta;
    moved.due += delta;
    // The manually stepped fixture has no armed dispatcher deadline.
    s.config.timeout_ms = 30_000;
    s.dispatch_deadline = None;
    assert!(preview(s, &moved).is_none());
    moved.due -= delta;
    s.global_instruction_count = before;
    assert_eq!(preview(s, &moved).unwrap().due, expected.due);
}

#[test]
fn guarded_observer_rejects_bad_index_and_stale_actual_method_without_writes() {
    let mut vm = producer_with_guard(None, false, false, Some(true));
    let s = &mut vm.state;
    let mut pending = constructor(s, false);
    assert!(preview(s, &pending).is_some());
    let base = s.call_stack.parent().unwrap().reg_base;
    let snapshot = |s: &InterpreterState| {
        (
            s.pc(),
            s.global_instruction_count,
            s.heap.stats().total_allocs,
            s.heap.stats().elided_allocs,
            std::array::from_fn::<_, { WIDTH as usize }, _>(|i| {
                (
                    s.registers.get(base, Reg(i as u16)).bits(),
                    s.registers.get_generation_epoch(base + i as u32),
                )
            }),
        )
    };
    let saved = snapshot(s);
    // The comparison still selects the method, but List[1] is out of bounds.
    s.registers.set(base, Reg(1), Value::from_i64(1));
    pending.payload = Some(Value::from_i64(1));
    assert!(preview(s, &pending).is_none());
    s.registers.set(base, Reg(1), Value::from_i64(0));
    pending.payload = Some(Value::from_i64(0));
    assert_eq!(snapshot(s), saved);
    assert!(preview(s, &pending).is_some());

    let plan = s.transient.selected(pending.slot).unwrap().1;
    let last = usize::from(plan.methods.resumes[0]);
    let f = s.module.get_function(MAIN).unwrap();
    let body = &s.module.bytecode[f.bytecode_offset as usize..];
    let mut pc = plan.after_use as usize;
    let origin = loop {
        let origin = pc;
        let op = decode_instruction(body, &mut pc).unwrap();
        assert!(pc <= last);
        if pc == last {
            assert!(matches!(op, I::CallM { .. }));
            break origin;
        }
    };
    let key =
        crate::interpreter::bound_cache::prefix::Site::parent_numeric(s, origin as u32).unwrap();
    let mut selected = s.bound_cache.prefix(&s.module, key).unwrap();
    selected.target = MAIN;
    s.bound_cache.record_prefix(&s.module, key, selected);
    assert!(preview(s, &pending).is_none());
    assert_eq!(snapshot(s), saved);
    assert!(s.transient.watched_result().is_none());
}

#[test]
fn guarded_observer_preserves_the_physical_owner_until_the_method_is_paid() {
    use crate::interpreter::InterpreterError;
    use std::sync::{Arc, atomic::AtomicBool};

    // Poll exactly before JmpIf, GetE, CallM or the final Ret.
    for before in [241, 240, 238, 235] {
        let mut vm = producer_with_guard(None, false, false, Some(true));
        vm.state.global_instruction_count = before;
        vm.state.config.cancel_flag = Some(Arc::new(AtomicBool::new(true)));
        let old = vm.state.heap.stats().elided_allocs;
        let result = vm.execute_function(MAIN);
        assert!(matches!(
            result,
            Err(InterpreterError::InstructionLimitExceeded {
                count: 256,
                limit: 0
            })
        ));
        let s = &vm.state;
        assert_eq!(s.global_instruction_count, 256);
        assert_eq!(s.call_stack.current().unwrap().function, MAIN);
        let mut pc = s.pc() as usize;
        let op = decode_instruction(&s.module.bytecode, &mut pc).unwrap();
        match before {
            241 => assert!(matches!(op, I::JmpIf { cond: Reg(3), .. })),
            240 => assert!(matches!(op, I::GetE { dst: Reg(6), .. })),
            238 => assert!(matches!(op, I::CallM { dst: Reg(9), .. })),
            _ => assert!(matches!(op, I::Ret { value: Reg(9) })),
        }
        assert_eq!(s.heap.stats().elided_allocs - old, u64::from(before == 235));
        let owner = s.get_reg(OWNER);
        if before == 235 {
            assert!(owner.is_unit());
            assert_eq!(s.get_reg(Reg(9)).try_as_f64(), Some(8.0));
        } else {
            assert!(owner.is_regular_ptr() && s.heap.contains(owner.as_ptr()));
        }
    }
}

#[test]
fn guarded_observer_fallthrough_on_ne_checks_generation_headroom() {
    use crate::interpreter::registers::GEN_MAX;

    for spare in [4, 5] {
        let mut vm = producer_with_guard(None, false, false, Some(false));
        let s = &mut vm.state;
        // One producer push, two conservative reservations and one
        // virtual method push/pop pair on the same physical window.
        s.registers.seed_observer_generation(WIDTH, GEN_MAX - spare);
        s.global_instruction_count = 0;
        let allocations = s.heap.stats().elided_allocs;
        assert_eq!(vm.execute_function(MAIN).unwrap().try_as_f64(), Some(8.0));
        let s = &vm.state;
        assert_eq!(s.global_instruction_count, 22);
        assert_eq!(
            s.heap.stats().elided_allocs - allocations,
            u64::from(spare == 5)
        );
    }
}

#[test]
fn guarded_observer_mov_retains_the_old_input_after_both_sources_are_overwritten() {
    for (old, bypass) in [(17, false), (-17, true)] {
        let mut fast = observer_with_moves(None, false, false, Some(true), true);
        let mut physical = observer_with_moves(None, false, false, Some(true), true);
        let a = &mut fast.state;
        let b = &mut physical.state;
        for s in [&mut *a, &mut *b] {
            s.global_instruction_count = 0;
            before_make(s, false);
            assert_eq!(s.global_instruction_count, 5);
            let base = s.call_stack.parent().unwrap().reg_base;
            s.registers.set(base, Reg(1), Value::from_i64(old));
            assert_eq!(s.get_reg(Reg(0)).as_i64(), 0);
        }
        let start = a.global_instruction_count;
        let af = a.heap.stats().elided_allocs;
        let bf = b.heap.stats().elided_allocs;
        // Seven steps through the projection, five moves, CmpI and JmpIf.
        // Fallthrough pays GetE, BinaryF, CallM and the two-step method.
        let end = start + if bypass { 14 } else { 19 };
        b.config.max_instructions = start + 7;
        assert!(matches!(step(b), DispatchResult::Continue));
        assert_eq!(b.global_instruction_count, start + 1);
        b.config.max_instructions = 0;
        assert!(matches!(step(a), DispatchResult::Continue));
        // A negative old input must decline the private method even though
        // the physical R1 and R10 will both contain zero after the moves.
        assert_eq!(
            a.global_instruction_count,
            if bypass { start + 8 } else { end }
        );
        if bypass {
            // The ordinary projection edge also consumes the first Mov.
            // It must stop before copying the input that will be replaced.
            let mut pc = a.pc() as usize;
            assert!(matches!(
                decode_instruction(&a.module.bytecode, &mut pc).unwrap(),
                I::Mov {
                    dst: Reg(10),
                    src: Reg(1)
                }
            ));
            assert_eq!(a.get_reg(Reg(1)).as_i64(), old);
            assert_eq!(a.get_reg(Reg(5)).as_i64(), 0);
        }
        assert_eq!(a.heap.stats().elided_allocs, af + 1);
        assert_eq!(b.heap.stats().elided_allocs, bf);
        let expected = if bypass { Reg(6) } else { Reg(9) };
        for s in [&mut *a, &mut *b] {
            while s.global_instruction_count < end {
                assert!(matches!(step(s), DispatchResult::Continue));
            }
            assert_eq!(s.global_instruction_count, end);
            assert_eq!(s.call_stack.current().unwrap().function, MAIN);
            let mut pc = s.pc() as usize;
            assert!(matches!(
                decode_instruction(&s.module.bytecode, &mut pc).unwrap(),
                I::Ret { value } if value == expected
            ));
            assert_eq!(
                s.get_reg(expected).try_as_f64(),
                Some(if bypass { 2.0 } else { 8.0 })
            );
            assert!(s.get_reg(OWNER).is_unit());
            assert_eq!(s.get_reg(Reg(3)).as_bool(), bypass);
            assert_eq!(s.get_reg(Reg(8)).bits(), Value::from_i64(old).bits());
            for r in [1, 4, 5, 10] {
                assert_eq!(s.get_reg(Reg(r)).bits(), Value::from_i64(0).bits());
            }
            assert_eq!(s.transient.watched_result(), None);
        }
        assert_eq!(a.pc(), b.pc());
        assert_eq!(a.call_stack.depth(), b.call_stack.depth());
        for r in 1..WIDTH {
            assert_eq!(a.get_reg(Reg(r)).bits(), b.get_reg(Reg(r)).bits());
            assert_eq!(
                a.registers.get_generation_epoch(u32::from(r)),
                b.registers.get_generation_epoch(u32::from(r))
            );
        }
    }
}

fn returning_observer(single: bool) -> Interpreter {
    observer_program_with_return(None, false, false, single.then_some(true), false, true)
}

#[test]
fn observer_backedge_matches_dispatch_including_retired_slot_and_next_exit() {
    for single in [false, true] {
        let mut direct = returning_observer(single);
        let mut physical = returning_observer(single);
        let a = &mut direct.state;
        let b = &mut physical.state;
        for state in [&mut *a, &mut *b] {
            state.global_instruction_count = 0;
            before_make(state, false);
        }
        let initial = a.global_instruction_count;
        let mut pc = 0;
        for _ in 0..4 {
            decode_instruction(&a.module.bytecode, &mut pc).unwrap();
        }
        let before = a.heap.stats().elided_allocs;
        let original_epoch = a.registers.get_generation(7);
        assert!(matches!(step(a), DispatchResult::Continue));
        assert_eq!(a.pc() as usize, pc);
        assert_eq!(a.heap.stats().elided_allocs, before + 1);
        assert_eq!(a.registers.get_generation(7), original_epoch + 1);
        assert!(a.get_reg(Reg(7)).is_unit());
        assert_eq!(
            a.global_instruction_count - initial,
            if single { 23 } else { 26 }
        );
        // Force the real producer. The ordinary watched method path
        // finishes at its CallM and dispatches the suffix separately.
        b.config.max_instructions = initial + 7;
        assert!(matches!(step(b), DispatchResult::Continue));
        assert_eq!(b.global_instruction_count, initial + 1);
        b.config.max_instructions = 0;
        while b.global_instruction_count < a.global_instruction_count {
            assert!(matches!(step(b), DispatchResult::Continue));
        }
        assert_eq!(a.pc(), b.pc());
        assert_eq!(a.global_instruction_count, b.global_instruction_count);
        for slot in 1..WIDTH {
            assert_eq!(a.get_reg(Reg(slot)).bits(), b.get_reg(Reg(slot)).bits());
            assert_eq!(
                a.registers.get_generation_epoch(slot.into()),
                b.registers.get_generation_epoch(slot.into())
            );
        }
        // The next comparison exits. Do not reuse the first turn's arm.
        assert!(matches!(step(a), DispatchResult::Continue));
        let before = a.global_instruction_count;
        assert_eq!(a.call_stack.current().unwrap().function, FunctionId(1));
        assert!(matches!(step(a), DispatchResult::Continue));
        assert_eq!(a.global_instruction_count, before + 1);
    }
}

#[test]
fn observer_backedge_requires_budget_for_the_last_jump_before_publication() {
    let mut vm = returning_observer(false);
    let s = &mut vm.state;
    s.global_instruction_count = 0;
    let candidate = constructor(s, false);
    let after = preview(s, &candidate).unwrap().due;
    let before = (
        s.pc(),
        s.global_instruction_count,
        s.registers.get_generation_epoch(7),
    );
    let allocations = s.heap.stats().total_allocs;
    for limit in candidate.due..after {
        s.config.max_instructions = limit;
        assert!(preview(s, &candidate).is_none());
        assert_eq!(
            before,
            (
                s.pc(),
                s.global_instruction_count,
                s.registers.get_generation_epoch(7)
            )
        );
        assert_eq!(allocations, s.heap.stats().total_allocs);
    }
    s.config.max_instructions = after;
    assert_eq!(preview(s, &candidate).unwrap().due, after);
}

#[test]
fn observer_backedge_polls_before_the_final_jump() {
    use std::sync::{Arc, atomic::AtomicBool};

    for single in [false, true] {
        let mut vm = returning_observer(single);
        let s = &mut vm.state;
        s.global_instruction_count = 0;
        let mut ticket = constructor(s, false);
        let delta = 256 - preview(s, &ticket).unwrap().due;
        s.global_instruction_count += delta;
        ticket.due += delta;
        // This manual step has no dispatch loop to arm the default
        // timeout. An unarmed deadline must reject the crossing too.
        s.config.timeout_ms = 30_000;
        s.dispatch_deadline = None;
        assert!(preview(s, &ticket).is_none());
        s.config.timeout_ms = 0;
        let before = (
            s.pc(),
            s.global_instruction_count,
            s.registers.get_generation_epoch(7),
        );
        assert_eq!(preview(s, &ticket).unwrap().due, 256);
        s.config.cancel_flag = Some(Arc::new(AtomicBool::new(false)));
        assert!(preview(s, &ticket).is_none());
        s.config.cancel_flag = None;
        s.dispatch_deadline = Some(std::time::Instant::now());
        assert!(preview(s, &ticket).is_none());
        s.dispatch_deadline = None;
        assert_eq!(preview(s, &ticket).unwrap().due, 256);
        assert_eq!(
            before,
            (
                s.pc(),
                s.global_instruction_count,
                s.registers.get_generation_epoch(7)
            )
        );
    }
}

#[test]
fn observer_backedge_requires_headroom_before_overwriting_a_retired_slot() {
    use crate::interpreter::registers::GEN_MAX;

    for spare in [1, 2] {
        let mut vm = returning_observer(false);
        let s = &mut vm.state;
        s.registers.seed_observer_generation(7, GEN_MAX - spare);
        s.global_instruction_count = 0;
        let ticket = constructor(s, false);
        let before = s.registers.get_generation_epoch(7);
        assert_eq!(before.0, GEN_MAX - spare + 1);
        assert_eq!(preview(s, &ticket).is_some(), spare == 2);
        assert_eq!(s.registers.get_generation_epoch(7), before);
    }
}

#[test]
fn guarded_observer_polls_over_the_whole_staged_condition_only() {
    use std::sync::{Arc, atomic::AtomicBool};
    let mut vm = returning_observer(true);
    let s = &mut vm.state;
    s.global_instruction_count = 0;
    let mut ticket = constructor(s, false);
    let initial = preview(s, &ticket).unwrap();
    let delta = 255 - ticket.due;
    ticket.due += delta;
    s.global_instruction_count += delta;
    let end = initial.due + delta;
    let original = (
        s.pc(),
        s.global_instruction_count,
        s.heap.stats().total_allocs,
    );
    s.config.timeout_ms = 0;
    assert_eq!(preview(s, &ticket).unwrap().due, end);
    s.config.max_instructions = end - 1;
    assert!(preview(s, &ticket).is_none());
    s.config.max_instructions = end;
    s.config.cancel_flag = Some(Arc::new(AtomicBool::new(false)));
    assert!(preview(s, &ticket).is_none());
    s.config.cancel_flag = None;
    s.dispatch_deadline = Some(std::time::Instant::now());
    assert!(preview(s, &ticket).is_none());
    s.dispatch_deadline = None;

    // The bypass branch still executes the selection in the dispatcher.
    // The ordinary projection cannot release the owner across this poll.
    let parent = s.call_stack.parent().unwrap().reg_base;
    s.registers.set(parent, Reg(1), Value::from_i64(1));
    assert!(preview(s, &ticket).is_none());
    assert!(ticket.commit(s, 255).is_none());
    s.registers.set(parent, Reg(1), Value::from_i64(0));
    assert_eq!(
        original,
        (
            s.pc(),
            s.global_instruction_count,
            s.heap.stats().total_allocs
        )
    );
    assert_eq!(preview(s, &ticket).unwrap().due, end);
    s.set_pc(0);
    s.global_instruction_count -= 1; // constructor dispatch charges the first step
    let elided = s.heap.stats().elided_allocs;
    assert!(matches!(step(s), DispatchResult::Continue));
    assert_eq!(s.call_stack.depth(), 1);
    assert_eq!(s.heap.stats().elided_allocs, elided + 1);
    assert_eq!(s.global_instruction_count, end);
}

#[test]
fn closed_owner_rechecks_the_enclosing_receipt_without_consuming_it() {
    let mut vm = fixture(None, true);
    let s = &mut vm.state;
    assert!(!s.transient.enter(0, &s.module));
    s.call_stack.push_frame(MAIN, WIDTH, 0, Reg(0)).unwrap();
    s.registers.push_frame(WIDTH);
    enter_inner_projection(s);
    assert!(matches!(step(s), DispatchResult::Continue));
    assert_eq!(s.transient.watched_result(), None);
    assert_eq!(s.transient.local_lists.deferred.depth, 1);
    let outer = s.get_reg(OUTER);
    let bits = outer.to_bits();
    let version = s.registers.get_generation_epoch(u32::from(OUTER.0));
    let valid = |s: &InterpreterState, uses| {
        s.transient
            .local_lists
            .deferred
            .permits_closed_owner(s, uses)
    };
    let lane = Reg(8);
    let free = 1u64 << lane.0;
    let saved = s.get_reg(lane);
    assert!(valid(s, free));
    assert!(!valid(s, free | (1 << OUTER.0)));
    assert!(!s.transient.local_lists.permits_numeric_graph(s, Some(lane)));

    for alias in [
        outer,
        Value::cbgr_regref(u32::from(OUTER.0), version.0, false),
    ] {
        s.set_reg(lane, alias);
        assert!(!valid(s, free));
        s.set_reg(lane, saved);
    }
    s.set_reg(OUTER, Value::unit());
    assert!(!valid(s, free));
    s.set_reg(OUTER, outer);
    assert!(valid(s, free));
    s.registers.bump_generation(u32::from(OUTER.0));
    assert!(!valid(s, free));
    assert_eq!(s.get_reg(OUTER).to_bits(), bits);
    assert!(s.heap.contains(outer.as_ptr()));
    assert_eq!(s.transient.local_lists.deferred.depth, 1);
}

#[test]
fn closed_owner_method_is_private_and_rejects_either_overlapping_operand() {
    let mut vm = fixture(None, true);
    let s = &mut vm.state;
    assert!(!s.transient.enter(0, &s.module));
    for _ in 0..2 {
        s.call_stack.push_frame(MAIN, WIDTH, 0, Reg(0)).unwrap();
        s.registers.push_frame(WIDTH);
    }
    enter_inner_projection(s);
    assert!(matches!(step(s), DispatchResult::Continue));
    assert_eq!(s.transient.watched_result(), None);
    assert_eq!(s.transient.local_lists.deferred.depth, 2);
    let valid = |s: &InterpreterState, receiver, dst| {
        s.transient
            .local_lists
            .permits_owner_method_preview(s, receiver, dst)
    };
    assert!(valid(s, Reg(6), Reg(8)));
    assert!(!valid(s, OUTER, Reg(8)));
    assert!(!valid(s, Reg(6), OUTER));
    assert!(
        !s.transient
            .local_lists
            .permits_numeric_graph(s, Some(Reg(8)))
    );
    let slot = s.reg_base() + u32::from(OUTER.0);
    s.registers.bump_generation(slot);
    assert!(!valid(s, Reg(6), Reg(8)));
    assert_eq!(s.transient.local_lists.deferred.depth, 2);
}
