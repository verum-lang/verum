//! Different registers, selectors and tags from any application site.
use super::*;
use crate::{
    TypeRef,
    bytecode::{decode_instruction, encode_instructions_with_fixup},
    instruction::Instruction as I,
    interpreter::{
        Interpreter, InterpreterConfig, InterpreterImage,
        dispatch_table::{
            do_return,
            handlers::{cbgr::handle_drop_typed, method_dispatch::enter_resolved_method},
            validate_frame_parameter_convention,
        },
    },
    module::{FunctionDescriptor, FunctionId, ParamDescriptor, VbcModule},
    serialize::serialize_module,
    types::{TypeDescriptor, TypeKind, VariantDescriptor},
};

const SUM: TypeId = TypeId(TypeId::FIRST_USER);
const TEMP: Reg = Reg(4);
const OUT: Reg = Reg(1);

fn edge() -> ([I; 9], [I; 3]) {
    (
        [
            I::Nop,
            I::TryBegin { handler_offset: 7 },
            I::Call {
                dst: TEMP,
                func_id: 2,
                args: RegRange::default(),
            },
            I::Nop,
            I::CallM {
                dst: OUT,
                receiver: TEMP,
                method_id: 0,
                args: RegRange::default(),
            },
            I::DebugPrint { value: OUT },
            I::TryEnd,
            I::RetV,
            I::RethrowException,
        ],
        [
            I::Nop,
            I::DropTyped {
                src: Reg(0),
                type_ref: TypeRef::Concrete(SUM),
            },
            I::RetV,
        ],
    )
}

fn fixture(caller: &[I], callee: &[I]) -> (VbcModule, ValueSite) {
    let mut m = VbcModule::new("handoff".into());
    let name = m.intern_string("Shell.finish");
    let mut caller = verum_common::List::from_iter(caller.iter().cloned());
    for op in &mut caller {
        if let I::CallM { method_id, .. } = op {
            *method_id = name.0;
        }
    }
    let mut sum = TypeDescriptor {
        id: SUM,
        kind: TypeKind::Sum,
        name: m.intern_string("Shell"),
        ..Default::default()
    };
    sum.variants.push(VariantDescriptor {
        tag: 3,
        name: m.intern_string("Vacant"),
        ..Default::default()
    });
    m.types.push(sum);
    let make = [
        I::MakeVariantTyped {
            dst: Reg(0),
            type_id: SUM.0,
            tag: 3,
            field_count: 0,
        },
        I::Ret { value: Reg(0) },
    ];
    for (index, code) in [caller.as_slice(), callee, &make[..]]
        .into_iter()
        .enumerate()
    {
        let mut f = FunctionDescriptor::new(match index {
            0 => m.intern_string("caller"),
            1 => name,
            _ => m.intern_string("make"),
        });
        f.id = FunctionId(index as u32);
        f.register_count = 6;
        f.has_source_body = true;
        f.owned_value_parameters = true;
        f.return_type = TypeRef::Concrete(if index == 2 { SUM } else { TypeId::UNIT });
        if index == 1 {
            f.parent_type = Some(SUM);
            f.params.push(ParamDescriptor {
                name: m.intern_string("self"),
                type_ref: TypeRef::Concrete(SUM),
                ..Default::default()
            });
        }
        f.bytecode_offset = m.bytecode.len() as u32;
        f.bytecode_length = encode_instructions_with_fixup(code, &mut m.bytecode) as u32;
        m.add_function(f);
    }
    m.header.function_table_count = 3;
    m.header.type_table_count = 1;
    let mut pc = 0;
    for _ in 0..5 {
        decode_instruction(&m.bytecode, &mut pc).unwrap();
    }
    let resume = pc as u32;
    // The handler starts at RethrowException, after normal TryEnd + RetV.
    for _ in 5..8 {
        decode_instruction(&m.bytecode, &mut pc).unwrap();
    }
    let site = ValueSite {
        caller: FunctionId(0),
        resume,
        receiver: TEMP,
        args: RegRange::default(),
        dst: OUT,
        target: FunctionId(1),
        handler: Some(pc),
    };
    (m, site)
}

#[test]
fn value_handoff_checks_predecessors_handlers_and_overlaps() {
    let (mut caller, callee) = edge();
    let (m, site) = fixture(&caller, &callee);
    assert_eq!(site.prove(&m), Some(SUM));
    assert!(
        ValueSite {
            resume: site.resume + 1,
            ..site
        }
        .prove(&m)
        .is_none()
    );
    assert!(
        ValueSite {
            handler: Some(0),
            ..site
        }
        .prove(&m)
        .is_none()
    );
    for (at, op) in [
        (
            0,
            I::RefLocal {
                dst: Reg(2),
                src: TEMP,
            },
        ),
        (0, I::Jmp { offset: 4 }),
        (
            3,
            I::Mov {
                dst: Reg(2),
                src: TEMP,
            },
        ),
        (5, I::DebugPrint { value: TEMP }),
        (5, I::Jmp { offset: -1 }),
        (5, I::LoadUnit { dst: TEMP }),
        (
            8,
            I::DropTyped {
                src: TEMP,
                type_ref: TypeRef::Concrete(SUM),
            },
        ),
        (8, I::Ret { value: TEMP }),
    ] {
        let old = std::mem::replace(&mut caller[at], op);
        let (m, s) = fixture(&caller, &callee);
        assert!(s.prove(&m).is_none(), "{:?}", caller[at]);
        caller[at] = old;
    }
    for (dst, args) in [
        (TEMP, RegRange::default()),
        (OUT, RegRange::new(TEMP, 1)),
        (OUT, RegRange::new(OUT, 1)),
    ] {
        caller[4] = I::CallM {
            dst,
            receiver: TEMP,
            method_id: 0,
            args,
        };
        let (mut m, s) = fixture(&caller, &callee);
        m.functions[1]
            .params
            .resize_with(1 + usize::from(args.count), Default::default);
        assert!(ValueSite { dst, args, ..s }.prove(&m).is_none());
    }
}

#[test]
fn value_handoff_requires_a_nonpublishing_owned_body() {
    let (caller, mut callee) = edge();
    let (mut m, s) = fixture(&caller, &callee);
    m.functions[1].owned_value_parameters = false;
    assert!(s.prove(&m).is_none());
    for op in [
        I::Mov {
            dst: Reg(2),
            src: Reg(0),
        },
        I::LoadUnit { dst: Reg(0) },
        I::Ref {
            dst: Reg(3),
            src: Reg(0),
        },
        I::Ret { value: Reg(0) },
        I::SetVariantData {
            variant: Reg(0),
            field: 0,
            value: Reg(0),
        },
        I::Call {
            func_id: 2,
            args: RegRange::default(),
            dst: Reg(3),
        },
        I::TailCall {
            func_id: 2,
            args: RegRange::default(),
        },
    ] {
        callee[0] = op;
        let (m, s) = fixture(&caller, &callee);
        assert!(s.prove(&m).is_none(), "{:?}", callee[0]);
    }
}

fn machine() -> (Interpreter, ValueSite, Value) {
    let (caller, callee) = edge();
    let (m, site) = fixture(&caller, &callee);
    let mut vm = InterpreterImage::decode(&serialize_module(&m).unwrap())
        .unwrap()
        .instantiate(InterpreterConfig::default())
        .unwrap();
    let s = &mut vm.state;
    assert!(!s.transient.enter(0, &s.module));
    s.call_stack.push_frame(site.caller, 6, 0, Reg(0)).unwrap();
    s.registers.push_frame(6);
    Locals::begin_dispatch(s);
    validate_frame_parameter_convention(s).unwrap();
    // Install the actual handler from the wire before entering the method.
    s.set_pc(2); // Nop, TryBegin, then the handler displacement
    crate::interpreter::dispatch_table::handlers::exceptions::handle_try_begin(s).unwrap();
    assert_eq!(
        s.exception_handlers.peek().map(|h| h.handler_pc),
        site.handler
    );
    let owner = Value::from_ptr(s.heap.alloc_variant(SUM, 3, 0).unwrap().as_ptr());
    s.set_reg(TEMP, owner);
    s.set_pc(site.resume);
    (vm, site, owner)
}

#[test]
fn value_handoff_needs_an_actual_drop_and_normal_return() {
    for mode in 0..13 {
        let (mut vm, site, owner) = machine();
        let s = &mut vm.state;
        match mode {
            1 => s.set_reg(Reg(5), owner),
            2 => s.set_reg(Reg(5), Value::cbgr_regref(u32::from(TEMP.0), 1, false)),
            3 => s.call_stack.borrow_receiver(TEMP).unwrap(),
            4 => s.config.trace_enabled = true,
            9 => s.task_may_suspend = true,
            10 => s.config.cbgr_enabled = false,
            _ => {}
        }
        let before = s.global_instruction_count;
        enter_resolved_method(s, site.target, owner, TEMP, site.args, OUT, None).unwrap();
        assert_eq!(
            s.transient.local_lists.has_value_handoff(),
            !matches!(mode, 3..=4 | 9..=10)
        );
        validate_frame_parameter_convention(s).unwrap();
        if mode != 5 {
            s.set_pc(3); // Nop, then the two-byte DropTyped opcode
            handle_drop_typed(s).unwrap();
            assert!(!s.heap.contains(owner.as_ptr()));
        }
        assert_eq!(s.registers.get(0, TEMP).to_bits(), owner.to_bits());
        match mode {
            6 => s.transient.local_lists.interrupt(),
            7 => s.transient.leave(false),
            8 => s.registers.set(0, TEMP, Value::from_i64(7)),
            11 => s.registers.bump_generation(u32::from(TEMP.0)),
            12 => s.registers.bump_generation(s.reg_base()),
            _ => {}
        }
        do_return(s, Value::unit()).unwrap();
        let expected = match mode {
            0 => Value::unit(),
            8 => Value::from_i64(7),
            _ => owner,
        };
        assert_eq!(s.get_reg(TEMP).to_bits(), expected.to_bits());
        assert_eq!(s.global_instruction_count, before);
        assert!(!s.transient.local_lists.has_value_handoff());
    }
}

#[test]
fn value_handoff_is_revoked_on_unwind_even_after_drop() {
    use crate::interpreter::dispatch_table::handlers::exceptions::unwind_to_handler;
    let (mut vm, site, owner) = machine();
    let state = &mut vm.state;
    enter_resolved_method(state, site.target, owner, TEMP, site.args, OUT, None).unwrap();
    validate_frame_parameter_convention(state).unwrap();
    state.set_pc(3);
    handle_drop_typed(state).unwrap();
    assert!(!state.heap.contains(owner.as_ptr()));
    assert!(state.transient.local_lists.has_value_handoff());
    let handler = state.exception_handlers.pop().unwrap();
    unwind_to_handler(state, handler).unwrap();
    assert_eq!(Some(state.pc() as usize), site.handler);
    assert_eq!(state.call_stack.depth(), 1);
    assert!(!state.transient.local_lists.has_value_handoff());
    assert_eq!(state.get_reg(TEMP).to_bits(), owner.to_bits());
}

#[test]
fn value_handoff_preserves_wire_stops_and_debug_state() {
    use crate::interpreter::{
        InterpreterError,
        dispatch_table::{
            DebugControl, DebugRunOutcome, POLL_MASK, dispatch_loop_debug, dispatch_loop_table,
        },
    };
    let (mut caller, callee) = edge();
    caller[5] = I::Nop;
    let (module, site) = fixture(&caller, &callee);
    let bytes = serialize_module(&module).unwrap();
    let fresh = || {
        let mut vm = InterpreterImage::decode(&bytes)
            .unwrap()
            .instantiate(InterpreterConfig::default())
            .unwrap();
        let s = &mut vm.state;
        s.call_stack.push_frame(site.caller, 6, 0, Reg(0)).unwrap();
        s.registers.push_frame(6);
        s.config.count_instructions = true;
        vm
    };
    // 5 caller opcodes through CallM and 2 in the producer. Then the
    // method executes Nop, DropTyped and RetV. Stops precede dispatch.
    for stop in [7, 9, 10] {
        for (deadline, cancel) in [(false, false), (true, false), (false, true)] {
            let mut vm = fresh();
            let s = &mut vm.state;
            if deadline || cancel {
                s.dispatch_deadline = deadline.then(std::time::Instant::now);
                s.config.cancel_flag =
                    cancel.then(|| std::sync::Arc::new(std::sync::atomic::AtomicBool::new(true)));
                s.global_instruction_count = POLL_MASK - stop;
                s.config.max_instructions = 0;
            } else {
                s.config.max_instructions = stop;
            }
            let expected = s.global_instruction_count + stop + 1;
            let outcome = dispatch_loop_table(s);
            assert!(
                matches!(
                    outcome,
                    Err(InterpreterError::InstructionLimitExceeded { count, limit })
                        if count == expected && limit == s.config.max_instructions
                ),
                "{outcome:?}"
            );
            assert_eq!(s.call_stack.depth(), if stop == 10 { 1 } else { 2 });
            assert_eq!(s.registers.get(0, TEMP).is_unit(), stop == 10);
            assert!(!s.transient.local_lists.has_value_handoff());
        }
    }
    let mut vm = fresh();
    let s = &mut vm.state;
    let end = dispatch_loop_debug(s, |_, id, pc| {
        if id == site.caller && pc == site.resume {
            DebugControl::Stop
        } else {
            DebugControl::Continue
        }
    })
    .unwrap();
    assert!(matches!(end, DebugRunOutcome::Stopped { .. }));
    assert!(s.get_reg(TEMP).is_regular_ptr());
    assert!(!s.transient.local_lists.has_value_handoff());
}
