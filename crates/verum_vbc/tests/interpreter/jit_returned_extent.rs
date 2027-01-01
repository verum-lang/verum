//! Exercise the handoff proof and real view admission independently.
use crate::{
    Value,
    bytecode::encode_instructions_with_fixup,
    instruction::{BinaryFloatOp, CompareOp, Instruction as I, Reg, RegRange, UnaryIntOp},
    interpreter::{Interpreter, dispatch_table::handlers::jit_views},
    jit::{
        JitArrayView,
        verify::{
            ArrayElemKind, CalleeResolution, LoopCandidate, ViewKind, verify_osr_loop_regions,
        },
    },
    module::{FunctionDescriptor, FunctionId, VbcModule},
    typed_facts::TypedExecutionFacts,
    types::{TypeId, TypeRef},
};
use verum_common::{Heap, List};

const CALLER: FunctionId = FunctionId(0);
const MAKE: FunctionId = FunctionId(1);
const BINDING: Reg = Reg(1);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Case {
    Valid,
    Guarded,
    GuardedShort,
    ProducerAlias,
    ProducerBypass,
    CallerAlias,
    Bypass,
    HandlerRead,
    AfterDrop,
    PriorLoan,
}

fn image(case: Case) -> VbcModule {
    let mut m = VbcModule::new("returned_view".into());
    let float = TypeRef::Concrete(TypeId::FLOAT);
    let array = TypeRef::Array {
        element: Heap::new(float.clone()),
        length: 2,
    };
    let read = || I::GetE {
        dst: Reg(6),
        arr: BINDING,
        idx: Reg(2),
    };
    let drop_binding = || I::DropTyped {
        src: BINDING,
        type_ref: array.clone(),
    };
    let mut code = List::from_iter([
        I::LoadUnit { dst: BINDING },
        I::LoadFalse { dst: Reg(7) },
        I::TryBegin { handler_offset: 0 },
        match case {
            Case::PriorLoan => I::Ref {
                dst: Reg(8),
                src: BINDING,
            },
            Case::Bypass => I::JmpIf {
                cond: Reg(7),
                offset: 3,
            },
            _ => I::Nop,
        },
        I::Call {
            dst: Reg(0),
            func_id: MAKE.0,
            args: RegRange::default(),
        },
        I::Mov {
            dst: BINDING,
            src: Reg(0),
        },
        if case == Case::CallerAlias {
            I::Mov {
                dst: Reg(8),
                src: BINDING,
            }
        } else {
            I::Nop
        },
        I::LoadF {
            dst: Reg(4),
            value: 0.0,
        },
        I::LoadI {
            dst: Reg(3),
            value: 2,
        },
    ]);
    for pass in 0..2 {
        if pass == 1 && matches!(case, Case::Guarded | Case::GuardedShort) {
            code.extend([
                I::LoadI {
                    dst: Reg(8),
                    value: 1,
                },
                I::CmpI {
                    op: CompareOp::Lt,
                    dst: Reg(5),
                    a: Reg(3),
                    b: Reg(8),
                },
                I::DropTyped {
                    src: Reg(8),
                    type_ref: TypeRef::Concrete(TypeId::INT),
                },
                I::JmpNot {
                    cond: Reg(5),
                    offset: 2,
                },
                I::UnaryF {
                    op: crate::instruction::UnaryFloatOp::Neg,
                    dst: Reg(4),
                    src: Reg(4),
                },
            ]);
        }
        code.extend([
            I::LoadI {
                dst: Reg(2),
                value: 0,
            },
            I::CmpI {
                op: CompareOp::Lt,
                dst: Reg(5),
                a: Reg(2),
                b: Reg(3),
            },
            I::JmpNot {
                cond: Reg(5),
                offset: 5,
            },
            read(),
            I::BinaryF {
                op: BinaryFloatOp::Add,
                dst: Reg(4),
                a: Reg(4),
                b: Reg(6),
            },
            I::UnaryI {
                op: UnaryIntOp::Inc,
                dst: Reg(2),
                src: Reg(2),
            },
            I::Jmp { offset: -5 },
        ]);
    }
    code.extend([
        drop_binding(),
        if case == Case::AfterDrop {
            read()
        } else {
            I::Nop
        },
        I::TryEnd,
        I::Ret { value: Reg(4) },
    ]);
    let handler_offset = code.len() as i32 - 2;
    code[2] = I::TryBegin { handler_offset };
    if case == Case::HandlerRead {
        code.push(read());
    }
    code.extend([drop_binding(), I::RethrowException]);
    let mut caller = FunctionDescriptor::new(m.intern_string("read"));
    caller.id = CALLER;
    caller.register_count = 9;
    caller.return_type = float;
    caller.bytecode_length = encode_instructions_with_fixup(&code, &mut m.bytecode) as u32;
    assert_eq!(m.add_function(caller), CALLER);

    let mut make = FunctionDescriptor::new(m.intern_string("make"));
    make.id = MAKE;
    make.register_count = 5;
    make.return_type = array;
    make.bytecode_offset = m.bytecode.len() as u32;
    make.bytecode_length = encode_instructions_with_fixup(
        &[
            I::LoadFalse { dst: Reg(4) },
            if case == Case::ProducerBypass {
                I::JmpIf {
                    cond: Reg(4),
                    offset: 8,
                }
            } else {
                I::Nop
            },
            I::NewList {
                dst: Reg(0),
                capacity_hint: 2,
            },
            I::LoadF {
                dst: Reg(1),
                value: 3.5,
            },
            I::ListPush {
                list: Reg(0),
                val: Reg(1),
            },
            if case == Case::GuardedShort {
                I::Nop
            } else {
                I::ListPush {
                    list: Reg(0),
                    val: Reg(1),
                }
            },
            I::Mov {
                dst: Reg(2),
                src: Reg(0),
            },
            if case == Case::ProducerAlias {
                I::Mov {
                    dst: Reg(4),
                    src: Reg(2),
                }
            } else {
                I::Nop
            },
            I::Mov {
                dst: Reg(3),
                src: Reg(2),
            },
            I::Ret { value: Reg(3) },
        ],
        &mut m.bytecode,
    ) as u32;
    assert_eq!(m.add_function(make), MAKE);
    m.finalize_header();
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    m
}

#[test]
fn only_the_confined_binding_specializes_both_loops_and_their_join() {
    let elem = ArrayElemKind::Float;
    for case in [
        Case::Valid,
        Case::ProducerAlias,
        Case::ProducerBypass,
        Case::CallerAlias,
        Case::Bypass,
        Case::HandlerRead,
        Case::AfterDrop,
        Case::PriorLoan,
    ] {
        let m = image(case);
        let mut joins = List::new();
        let loops =
            LoopCandidate(CALLER).verify(&m, &mut joins, &mut |_| CalleeResolution::Unavailable);
        assert_eq!(loops.len(), 2, "{case:?}");
        if case == Case::Valid {
            assert!(!joins.is_empty());
        }
        let expected = if case == Case::Valid {
            ViewKind::FixedArray { elem, length: 2 }
        } else {
            ViewKind::DynamicArray { elem }
        };
        for osr in loops.iter().chain(joins.iter()) {
            let [view] = osr.region.view_params.as_slice() else {
                panic!("{case:?}")
            };
            assert_eq!(
                (view.param_idx, view.kind, view.writable),
                (BINDING.0, expected, false),
                "{case:?}"
            );
        }
        let external = verify_osr_loop_regions(&m, CALLER, &m.typed_facts);
        assert_eq!(external.len(), 2);
        assert!(
            external
                .iter()
                .all(|osr| osr.region.view_params[0].kind == (ViewKind::DynamicArray { elem }))
        );
    }
}

#[test]
fn a_fixed_return_hint_never_replaces_live_length_validation() {
    let m = image(Case::Valid);
    let loops =
        LoopCandidate(CALLER).verify(&m, &mut List::new(), &mut |_| CalleeResolution::Unavailable);
    let params = &loops[0].region.view_params;
    let mut vm = Interpreter::new(m.into());
    vm.state
        .call_stack
        .push_frame(CALLER, 9, 0, Reg(0))
        .unwrap();
    vm.state.registers.push_frame(9);
    for n in [2, 1, 3, 2] {
        let owner = vm.alloc_list(&[Value::from_f64(1.0); 3][..n]).unwrap();
        vm.state.set_reg(BINDING, owner);
        let mut views = [JitArrayView::default()];
        assert_eq!(
            jit_views::resolve_live_view_table(&vm.state, 0, params, &mut views),
            n == 2
        );
        assert_eq!(vm.state.get_reg(BINDING).bits(), owner.bits());
    }
}

#[test]
fn guarded_pair_checks_the_same_returned_extent_on_every_entry() {
    check_guarded_pair(Case::Guarded);
}

#[test]
fn one_push_with_capacity_two_rejects_both_entries_and_allows_reentry() {
    check_guarded_pair(Case::GuardedShort);
}

fn check_guarded_pair(case: Case) {
    use crate::interpreter::dispatch_table::handlers::jit_views::{
        GuardedViews::{HeadOnly, Joined, Rejected},
        resolve_guarded_views, resolve_live_view_table,
    };
    use crate::jit::verify::guarded_join::Contract;
    let m = image(case);
    let mut joins = List::new();
    let loops =
        LoopCandidate(CALLER).verify(&m, &mut joins, &mut |_| CalleeResolution::Unavailable);
    let [head, tail] = loops.as_slice() else {
        panic!("expected two loops")
    };
    let [long] = joins.as_slice() else {
        panic!("expected one guarded alternative")
    };
    let contract = Contract::link(long, head.exit_pcs[0], tail.entry_pc).unwrap();
    assert_eq!(contract.retired, Some(Reg(8)));
    assert_eq!(contract.normal, tail.exit_pcs[0]);
    let params = head.region.view_params.as_slice();
    assert_eq!(params, long.region.view_params.as_slice());
    assert_eq!(params, tail.region.view_params.as_slice());
    assert_eq!(params.len(), 1);
    assert_eq!(
        params[0].kind,
        ViewKind::FixedArray {
            elem: ArrayElemKind::Float,
            length: 2
        }
    );

    let mut vm = Interpreter::new(m.into());
    vm.state.config.cbgr_enabled = true;
    let produced = vm.execute_function(MAKE).unwrap();
    let elements = vm.state.list_elements(produced).unwrap();
    let short = case == Case::GuardedShort;
    assert_eq!(elements.len(), if short { 1 } else { 2 });
    assert!(elements.iter().all(|v| v.try_as_f64() == Some(3.5)));
    let pair = vm.alloc_list(&[Value::from_f64(2.0); 2]).unwrap();
    let other = vm.alloc_list(&[Value::from_f64(1.0); 3]).unwrap();
    let s = &mut vm.state;
    let base = s.call_stack.push_frame(CALLER, 9, 0, Reg(0)).unwrap();
    assert_eq!(s.registers.push_frame(9), base);
    let mut table = [JitArrayView::default()];
    let mut check = |s: &mut crate::interpreter::InterpreterState, owner, expected| {
        s.set_reg(BINDING, owner);
        let mut ordinary = [JitArrayView::default()];
        let valid = resolve_live_view_table(s, base, params, &mut ordinary);
        assert_eq!(resolve_guarded_views(s, base, params, &mut table), expected);
        assert_eq!(valid, expected != Rejected);
        if valid {
            assert_eq!((table[0].data, table[0].len), (ordinary[0].data, 2));
        }
    };
    check(s, pair, Joined);
    check(s, produced, if short { Rejected } else { Joined });
    assert_eq!(s.get_reg(BINDING).bits(), produced.bits());
    assert_eq!(s.list_elements(produced).unwrap(), elements);
    check(s, pair, Joined);
    check(s, other, Rejected);
    s.set_reg(Reg(0), pair);
    let loan = Value::cbgr_regref(base, s.registers.get_generation(base), false);
    check(s, loan, HeadOnly);
    s.set_reg(Reg(0), other);
    let wrong = Value::cbgr_regref(base, s.registers.get_generation(base), false);
    check(s, wrong, Rejected);
    s.set_reg(Reg(0), pair);
    s.registers.bump_generation(base);
    check(s, wrong, Rejected);
    check(s, pair, Joined);

    let frame = s.call_stack.pop_frame().unwrap();
    s.registers.pop_frame(frame.reg_base);
    // With the same image, ordinary dispatch must retain the precise
    // fault at the second element, despite the reserved capacity.
    let result = vm.execute_function(CALLER);
    if short {
        assert!(matches!(
            result,
            Err(crate::interpreter::InterpreterError::IndexOutOfBounds {
                index: 1,
                length: 1
            })
        ));
    } else {
        assert_eq!(result.unwrap().try_as_f64(), Some(14.0));
    }
}

#[test]
fn repeated_views_share_one_attempt_per_binding_and_preserve_the_site_budget() {
    use super::MAX_JIT_VIEWS;

    // Exercise selection independently of the wire handoff proof above.
    // The same producer supplies many distinct register lifetimes.
    let m = image(Case::Valid);
    let loops = verify_osr_loop_regions(&m, CALLER, &m.typed_facts);
    let mut singles = List::new();
    let mut chains = List::new();
    let mut decoded = List::new();
    let float = ArrayElemKind::Float;
    let int = ArrayElemKind::Int;
    let last = MAX_JIT_VIEWS as u16 + 1; // one register is globally blocked
    for r in 1..=last + 1 {
        let mut head = loops[0].clone();
        let view = &mut head.region.view_params[0];
        view.param_idx = r;
        if r == 2 {
            view.kind = ViewKind::DynamicArray { elem: int };
        }
        let mut other = head.clone();
        if r == 4 {
            other.region.view_params[0].writable = true;
        }
        if r == 5 {
            other.region.view_params[0].kind = ViewKind::DynamicArray { elem: int };
        }
        singles.push(head);
        chains.push(other);
        for _ in 0..2 {
            let pc = decoded.len() as u32;
            decoded.extend([
                (
                    pc,
                    pc + 1,
                    I::Call {
                        dst: Reg(0),
                        func_id: MAKE.0,
                        args: RegRange::default(),
                    },
                ),
                (
                    pc + 1,
                    pc + 2,
                    I::Mov {
                        dst: Reg(r),
                        src: Reg(0),
                    },
                ),
            ]);
        }
    }
    let mut attempts = List::new();
    super::specialize_with(
        &m,
        CALLER,
        &decoded,
        &mut singles,
        &mut chains,
        |producer, resume, output| {
            assert_eq!((producer, output, resume % 4), (MAKE, Reg(0), 1));
            let r = (resume / 4 + 1) as u16;
            attempts.push(r);
            (r != 3).then_some(Reg(r))
        },
    );
    // A mismatch costs a slot but never visits either body. A rejected
    // proof is final. A writable alias disqualifies the entire binding.
    let expected = List::from_iter((1..=last).filter(|r| !matches!(*r, 2 | 4)));
    assert_eq!(attempts, expected);
    for (is_chain, regions) in [(false, singles), (true, chains)] {
        for osr in &regions {
            let view = osr.region.view_params[0];
            let r = view.param_idx;
            let wrong_type = r == 2 || (r == 5 && is_chain);
            let expected = if wrong_type {
                ViewKind::DynamicArray { elem: int }
            } else if r == 3 || r == 4 || r > last {
                ViewKind::DynamicArray { elem: float }
            } else {
                ViewKind::FixedArray {
                    elem: float,
                    length: 2,
                }
            };
            assert_eq!(view.kind, expected, "register {r}");
        }
    }
}

#[test]
fn one_caller_body_keeps_the_handoff_proof_local_to_each_resume() {
    use crate::interpreter::returned_array_bindings;
    for alias in [false, true] {
        let mut m = image(Case::Valid);
        let array = m.get_function(MAKE).unwrap().return_type.clone();
        let mut f = FunctionDescriptor::new(m.intern_string("pair"));
        f.id = FunctionId(2);
        f.register_count = 4;
        f.bytecode_offset = m.bytecode.len() as u32;
        let mut resumes = [0; 2];
        for (i, dst) in [Reg(1), Reg(2)].into_iter().enumerate() {
            encode_instructions_with_fixup(
                &[I::Call {
                    dst: Reg(0),
                    func_id: MAKE.0,
                    args: RegRange::default(),
                }],
                &mut m.bytecode,
            );
            resumes[i] = m.bytecode.len() as u32 - f.bytecode_offset;
            encode_instructions_with_fixup(
                &[
                    I::Mov { dst, src: Reg(0) },
                    if i == 1 && alias {
                        I::Mov {
                            dst: Reg(3),
                            src: dst,
                        }
                    } else {
                        I::Nop
                    },
                    I::DropTyped {
                        src: dst,
                        type_ref: array.clone(),
                    },
                ],
                &mut m.bytecode,
            );
        }
        encode_instructions_with_fixup(&[I::RetV], &mut m.bytecode);
        f.bytecode_length = m.bytecode.len() as u32 - f.bytecode_offset;
        let caller = m.add_function(f);
        m.finalize_header();
        let prove = returned_array_bindings(&m, caller);
        assert_eq!(prove(MAKE, resumes[0], Reg(0)), Some(Reg(1)));
        assert_eq!(prove(MAKE, resumes[1], Reg(0)), (!alias).then_some(Reg(2)));
        assert_eq!(prove(MAKE, resumes[0], Reg(3)), None);
        assert_eq!(prove(MAKE, resumes[0], Reg(0)), Some(Reg(1)));
    }
}

fn make_resume(m: &VbcModule, caller: FunctionId) -> u32 {
    let f = m.get_function(caller).unwrap();
    let start = f.bytecode_offset as usize;
    let wire = &m.bytecode[start..start + f.bytecode_length as usize];
    let mut pc = 0;
    while pc < wire.len() {
        if let I::Call { func_id, .. } = crate::bytecode::decode_instruction(wire, &mut pc).unwrap()
        {
            assert_eq!(func_id, MAKE.0);
            return pc as u32;
        }
    }
    panic!("missing producer call")
}

#[test]
fn a_second_ret_of_the_same_register_disqualifies_the_producer() {
    use crate::interpreter::returned_array_bindings;
    let mut m = image(Case::Valid);
    let resume = make_resume(&m, CALLER);
    assert_eq!(
        returned_array_bindings(&m, CALLER)(MAKE, resume, Reg(0)),
        Some(BINDING)
    );

    // Even a dead second Ret breaks uniqueness on the wire. The constructor,
    // terminal move and reachable return stay exactly the same.
    let extra = encode_instructions_with_fixup(&[I::Ret { value: Reg(3) }], &mut m.bytecode);
    m.get_function_mut(MAKE).unwrap().bytecode_length += extra as u32;
    m.finalize_header();
    assert_eq!(
        returned_array_bindings(&m, CALLER)(MAKE, resume, Reg(0)),
        None
    );
}

#[test]
fn equal_resume_offsets_keep_distinct_caller_bodies() {
    use crate::interpreter::returned_array_bindings;
    let mut m = image(Case::Valid);
    let other = image(Case::CallerAlias);
    let mut f = other.get_function(CALLER).unwrap().clone();
    f.id = FunctionId(2);
    f.name = m.intern_string("aliased");
    let start = f.bytecode_offset as usize;
    f.bytecode_offset =
        m.append_bytecode(&other.bytecode[start..start + f.bytecode_length as usize]);
    let alias = m.add_function(f);
    m.finalize_header();

    let resume = make_resume(&m, CALLER);
    assert_eq!(make_resume(&m, alias), resume);
    let confined = returned_array_bindings(&m, CALLER);
    let escaped = returned_array_bindings(&m, alias);
    for _ in 0..2 {
        assert_eq!(confined(MAKE, resume, Reg(0)), Some(BINDING));
        assert_eq!(escaped(MAKE, resume, Reg(0)), None);
    }
}
