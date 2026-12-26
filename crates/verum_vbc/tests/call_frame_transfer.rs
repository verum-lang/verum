//! Frame entry and exit through actual bytecode, including the debug dispatcher.
//! Tight capacity forces the growing, per-slot path on the identical image.
use std::sync::Arc;
use verum_common::List;
use verum_vbc::{
    FunctionDescriptor, FunctionId, Instruction, Reg, RegRange, TypeId, TypeRef, Value, VbcModule,
    bytecode::{encode_instruction, encode_instructions_with_fixup, instruction_size},
    interpreter::{
        CallStack, DebugControl, DebugRunOutcome, Interpreter, InterpreterError, RegisterFile,
        autodiff::TensorId, dispatch_loop_debug, dispatch_loop_table,
    },
    module::ParamDescriptor,
    types::{CbgrTier, Mutability, TypeParamDescriptor},
};

const CALLER: FunctionId = FunctionId(1);
const BODY: FunctionId = FunctionId(0);
const WIDTH: u16 = 130;
const SLOTS: u16 = 5;
const BASE: u32 = WIDTH as u32;
const DEST: Reg = Reg(128);
const RECEIVER: Reg = Reg(127);
const INT: TypeRef = TypeRef::Concrete(TypeId::INT);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Form {
    Direct,
    Generic,
    Method,
    Bound,
    Borrowed,
}
use Form::*;

impl Form {
    fn method(self) -> bool {
        matches!(self, Method | Bound | Borrowed)
    }
}

// The return destination also supplies the first argument. The caller must
// observe the original arguments until Ret, even with a borrowed receiver.
fn image(form: Form, start: Reg, throws: bool) -> (VbcModule, u32) {
    use Instruction::*;
    let mut module = VbcModule::new("transfer".into());
    let name = module.intern_string(if form.method() {
        "Int.frame_probe"
    } else {
        "probe"
    });
    let mut body = FunctionDescriptor::new(name);
    body.id = BODY;
    body.register_count = SLOTS;
    body.return_type = INT;
    if form.method() {
        body.parent_type = Some(TypeId::INT);
        body.params.push(ParamDescriptor {
            name: module.intern_string("self"),
            type_ref: if form == Borrowed {
                TypeRef::reference(INT, Mutability::Immutable, CbgrTier::Tier0)
            } else {
                INT
            },
            ..Default::default()
        });
    }
    if form == Generic {
        body.type_params.push(TypeParamDescriptor {
            name: module.intern_string("T"),
            ..Default::default()
        });
    }
    for arg in ["left", "right"] {
        body.params.push(ParamDescriptor {
            name: module.intern_string(arg),
            type_ref: INT,
            ..Default::default()
        });
    }
    let result = Reg(1 + u16::from(form.method()));
    let exit = if throws {
        Throw { error: result }
    } else {
        Ret { value: result }
    };
    encode_instruction(&exit, &mut module.bytecode);
    body.bytecode_length = module.bytecode.len() as u32;
    module.add_function(body);

    let mut caller = FunctionDescriptor::new(module.intern_string("caller"));
    caller.id = CALLER;
    caller.register_count = WIDTH;
    caller.return_type = INT;
    caller.bytecode_offset = module.bytecode.len() as u32;
    let mut code = List::new();
    if matches!(form, Bound | Borrowed) {
        code.push(BindMethodReceiver { type_ref: INT });
    }
    let args = RegRange::new(start, 2);
    code.push(match form {
        Direct => Call {
            dst: DEST,
            func_id: BODY.0,
            args,
        },
        Generic => CallG {
            dst: DEST,
            func_id: BODY.0,
            type_args: vec![INT],
            args,
        },
        _ => CallM {
            dst: DEST,
            method_id: name.0,
            receiver: RECEIVER,
            args,
        },
    });
    let resume = code.iter().map(instruction_size).sum::<usize>() as u32;
    if throws {
        code.insert(
            0,
            TryBegin {
                handler_offset: code.len() as i32 + 3,
            },
        );
        code.extend([TryEnd, RetV, GetException { dst: DEST }]);
    }
    code.push(Ret { value: DEST });
    caller.bytecode_length = encode_instructions_with_fixup(&code, &mut module.bytecode) as u32;
    module.add_function(caller);
    module.header.function_table_count = 2;
    (module, resume)
}

fn prepare(vm: &mut Interpreter, capacity: u16, max_depth: usize) {
    let state = &mut vm.state;
    state.call_stack = CallStack::with_max_depth(max_depth);
    state.registers = RegisterFile::with_capacity(capacity.into());
    state
        .call_stack
        .push_frame(CALLER, WIDTH, 0, Reg(0))
        .unwrap();
    assert_eq!(state.registers.try_push_frame(WIDTH), Ok(0));
    for (slot, value) in [(RECEIVER, 11), (DEST, 23), (Reg(129), 37)] {
        state.set_reg(slot, Value::from_i64(value));
    }
}

fn enter(vm: &mut Interpreter) {
    let stop = dispatch_loop_debug(&mut vm.state, |_, id, _| {
        if id == BODY {
            DebugControl::Stop
        } else {
            DebugControl::Continue
        }
    })
    .unwrap();
    assert!(matches!(
        stop,
        DebugRunOutcome::Stopped {
            function: BODY,
            pc: 0
        }
    ));
}

#[test]
fn argument_order_witnesses_and_return_pc_survive_wide_calls_and_reuse() {
    for form in [Direct, Generic, Method, Bound, Borrowed] {
        let (module, resume) = image(form, DEST, false);
        let module = Arc::new(module);
        for capacity in [WIDTH, WIDTH + SLOTS] {
            let mut vm = Interpreter::try_new_validated(module.clone()).unwrap();
            prepare(&mut vm, capacity, 8);
            let mut stale = List::new();
            if capacity > WIDTH {
                let regs = &mut vm.state.registers;
                assert_eq!(regs.try_push_frame(SLOTS), Ok(BASE));
                for slot in 0..SLOTS {
                    regs.set(BASE, Reg(slot), Value::from_i64(-99));
                    stale.push(regs.get_generation_epoch(BASE + u32::from(slot)));
                }
                regs.pop_frame(BASE);
            }
            let receiver_generation = vm.state.registers.get_generation(127);
            enter(&mut vm);
            let s = &mut vm.state;
            let frame = s.call_stack.current().unwrap();
            assert_eq!(
                (frame.reg_base, frame.return_pc, frame.return_reg),
                (BASE, resume, DEST)
            );
            assert_eq!(s.registers.get(0, DEST).as_i64(), 23);
            assert_eq!(s.registers.get_generation(127), receiver_generation);
            let witnesses = s.call_stack.current_generic_witnesses();
            if form == Generic {
                assert_eq!(witnesses.unwrap(), &[INT]);
            }
            let prefix = u16::from(form.method());
            if form == Borrowed {
                assert_eq!(
                    s.get_reg(Reg(0)).to_bits(),
                    Value::cbgr_regref(127, receiver_generation, false).to_bits()
                );
            } else if form.method() {
                assert_eq!(s.get_reg(Reg(0)).as_i64(), 11);
            }
            assert_eq!(s.get_reg(Reg(prefix)).as_i64(), 23);
            assert_eq!(s.get_reg(Reg(prefix + 1)).as_i64(), 37);
            for slot in prefix + 2..SLOTS {
                assert!(s.get_reg(Reg(slot)).is_unit());
            }
            for (slot, (generation, epoch)) in stale.into_iter().enumerate() {
                let abs = BASE + slot as u32;
                assert!(!s.registers.validate_ref(abs, generation, epoch));
                assert_eq!(
                    s.registers.get_generation_epoch(abs),
                    (generation + 2, epoch)
                );
            }
            let stop = dispatch_loop_debug(s, |_, id, _| {
                if id == CALLER {
                    DebugControl::Stop
                } else {
                    DebugControl::Continue
                }
            })
            .unwrap();
            assert!(
                matches!(stop, DebugRunOutcome::Stopped { function: CALLER, pc } if pc == resume)
            );
            assert_eq!(s.registers.top(), WIDTH as usize);
            assert!(s.call_stack.current_generic_witnesses().is_none());
            assert_eq!(s.get_reg(DEST).as_i64(), 37);
            assert_eq!(s.get_reg(RECEIVER).as_i64(), 11);
            assert_eq!(dispatch_loop_table(s).unwrap().as_i64(), 37);
            assert_eq!(s.call_stack.depth(), 0);
            assert_eq!(s.registers.top(), 0);
        }
    }
}

#[test]
fn receiver_can_also_be_an_explicit_argument() {
    for form in [Method, Bound] {
        let mut vm =
            Interpreter::try_new_validated(Arc::new(image(form, RECEIVER, false).0)).unwrap();
        prepare(&mut vm, WIDTH + SLOTS, 8);
        enter(&mut vm);
        for (slot, expected) in [(0, 11), (1, 11), (2, 23)] {
            assert_eq!(vm.state.get_reg(Reg(slot)).as_i64(), expected);
        }
    }
}

#[test]
fn identical_values_keep_distinct_tape_origins() {
    for form in [Direct, Generic] {
        let mut vm = Interpreter::try_new_validated(Arc::new(image(form, DEST, false).0)).unwrap();
        prepare(&mut vm, WIDTH + SLOTS, 8);
        let v = Value::from_i64(23);
        vm.state.set_reg(Reg(129), v);
        vm.state.grad_recording = true;
        let source = (TensorId(17), v.to_bits());
        vm.state.grad_reg_nodes.insert(128, source);
        vm.state
            .grad_reg_nodes
            .insert(BASE + 1, (TensorId(19), v.to_bits()));
        enter(&mut vm);
        assert_eq!(vm.state.grad_reg_nodes.get(&BASE), Some(&source));
        assert!(!vm.state.grad_reg_nodes.contains_key(&(BASE + 1)));
    }
}

#[test]
fn thrown_arguments_unwind_into_caller_on_both_paths() {
    for form in [Generic, Method, Bound] {
        let module = Arc::new(image(form, DEST, true).0);
        for capacity in [WIDTH, WIDTH + SLOTS] {
            let mut vm = Interpreter::try_new_validated(module.clone()).unwrap();
            prepare(&mut vm, capacity, 8);
            assert_eq!(dispatch_loop_table(&mut vm.state).unwrap().as_i64(), 37);
            assert!(vm.state.exception_handlers.is_empty());
            assert_eq!(vm.state.registers.top(), 0);
            assert_eq!(vm.state.call_stack.depth(), 0);
        }
    }
}

#[test]
fn fuel_stops_before_return_and_stack_overflow_preserves_caller_slots() {
    for form in [Direct, Generic, Method, Bound] {
        let (module, resume) = image(form, DEST, false);
        let module = Arc::new(module);
        for capacity in [WIDTH, WIDTH + SLOTS] {
            let mut vm = Interpreter::try_new_validated(module.clone()).unwrap();
            prepare(&mut vm, capacity, 1);
            let state = &mut vm.state;
            assert!(matches!(
                dispatch_loop_table(state),
                Err(InterpreterError::StackOverflow {
                    depth: 1,
                    max_depth: 1
                })
            ));
            assert_eq!(state.pc(), resume);
            assert_eq!(state.call_stack.depth(), 1);
            assert_eq!(state.registers.top(), WIDTH as usize);
            assert_eq!(state.get_reg(DEST).as_i64(), 23);
            assert!(state.call_stack.current_generic_witnesses().is_none());

            let mut vm = Interpreter::try_new_validated(module.clone()).unwrap();
            prepare(&mut vm, capacity, 8);
            vm.state.config.max_instructions = 1;
            assert!(matches!(
                dispatch_loop_table(&mut vm.state),
                Err(InterpreterError::InstructionLimitExceeded { count: 2, limit: 1 })
            ));
            assert_eq!(vm.state.call_stack.current().unwrap().function, BODY);
            assert_eq!(vm.state.pc(), 0);
            assert_eq!(vm.state.registers.get(0, DEST).as_i64(), 23);

            let mut vm = Interpreter::try_new_validated(module.clone()).unwrap();
            prepare(&mut vm, capacity, 8);
            vm.state.config.max_instructions = 3;
            assert_eq!(dispatch_loop_table(&mut vm.state).unwrap().as_i64(), 37);
            assert_eq!(vm.state.global_instruction_count, 3);
        }
    }
}

#[test]
fn overlapping_source_is_rejected_and_truncated_range_reports_its_start() {
    for form in [Direct, Generic, Method, Bound] {
        assert!(matches!(
            Interpreter::try_new_validated(Arc::new(image(form, Reg(129), false).0)),
            Err(InterpreterError::ValidationFailed { .. })
        ));
        let (mut module, resume) = image(form, DEST, false);
        // The last operand is the two-byte r128 and a one-byte count.
        let entry = &mut module.functions[CALLER.0 as usize];
        entry.bytecode_length = resume - 1;
        module
            .bytecode
            .truncate((entry.bytecode_offset + entry.bytecode_length) as usize);
        let module = Arc::new(module);
        assert!(Interpreter::try_new_validated(module.clone()).is_err());
        // Exercise the runtime guard independently of the admission check.
        let mut vm = Interpreter::new(module);
        prepare(&mut vm, WIDTH + SLOTS, 8);
        let state = &mut vm.state;
        let error = dispatch_loop_table(state).unwrap_err();
        assert!(
            matches!(error, InterpreterError::InvalidBytecode { pc, .. } if pc == (resume - 3) as usize),
            "{error:?}"
        );
        assert_eq!(state.pc(), resume - 3);
        assert_eq!(state.call_stack.depth(), 1);
        assert_eq!(state.registers.top(), WIDTH as usize);
        assert_eq!(state.get_reg(DEST).as_i64(), 23);
    }
}
