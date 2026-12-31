//! Compare a graph-selected method to a counted, physical by-value call.
use super::*;
use crate::{
    Value,
    bytecode::{decode_instruction, encode_instructions_with_fixup},
    instruction::{BinaryFloatOp, Opcode},
    interpreter::{
        Interpreter, InterpreterConfig, InterpreterImage,
        dispatch_table::{DISPATCH_TABLE, DispatchResult, validate_frame_parameter_convention},
    },
    module::{FunctionDescriptor, FunctionId, ParamDescriptor, VbcModule},
    serialize::serialize_module,
    types::{TypeId, TypeRef},
};

const CALLER: FunctionId = FunctionId(0);
const OWNER: Reg = Reg(1);
const FLOAT: TypeRef = TypeRef::Concrete(TypeId::FLOAT);

fn machine(warm: bool) -> Interpreter {
    let mut m = VbcModule::new("edge".into());
    let selector = m.intern_string("Float.shift");
    let f = m.intern_string("entry");
    let call = I::CallM {
        dst: Reg(0),
        receiver: Reg(0),
        method_id: selector.0,
        args: RegRange::default(),
    };
    let step = I::BinaryF {
        op: BinaryFloatOp::Add,
        dst: Reg(0),
        a: Reg(0),
        b: Reg(0),
    };
    for (name, param, operation) in [(f, "input", call), (selector, "self", step)] {
        let mut body = FunctionDescriptor::new(name);
        body.id = FunctionId(m.functions.len() as u32);
        body.register_count = 2;
        body.has_source_body = true;
        body.return_type = FLOAT;
        body.params.push(ParamDescriptor {
            name: m.intern_string(param),
            type_ref: FLOAT,
            ..Default::default()
        });
        body.bytecode_offset = m.bytecode.len() as u32;
        body.bytecode_length =
            encode_instructions_with_fixup(&[operation, I::Ret { value: Reg(0) }], &mut m.bytecode)
                as u32;
        m.add_function(body);
    }
    m.header.function_table_count = 2;
    let mut vm = InterpreterImage::decode(&serialize_module(&m).unwrap())
        .unwrap()
        .instantiate(InterpreterConfig::default())
        .unwrap();
    vm.state.config.count_instructions = false;
    if warm {
        for _ in 0..4 {
            let answer = vm
                .execute_function_with_args(CALLER, &[Value::from_f64(2.0)])
                .unwrap();
            assert_eq!(answer.try_as_f64(), Some(4.0));
        }
    }
    vm
}

fn enter(vm: &mut Interpreter, input: Value) -> (&mut InterpreterState, Site) {
    let s = &mut vm.state;
    assert!(!s.transient.enter(0, &s.module));
    s.call_stack.push_frame(CALLER, 2, 0, Reg(0)).unwrap();
    s.registers.push_frame(2);
    s.set_reg(Reg(0), input);
    s.set_reg(OWNER, Value::from_i64(71));
    s.global_instruction_count = 17;
    validate_frame_parameter_convention(s).unwrap();
    let mut pc = 0;
    let op = decode_instruction(&s.module.bytecode, &mut pc).unwrap();
    let site = Site::link(0, pc, op, 2, OWNER).unwrap();
    (s, site)
}

fn execute_wire(s: &mut InterpreterState) {
    s.config.count_instructions = true;
    for _ in 0..3 {
        validate_frame_parameter_convention(s).unwrap();
        let f = s
            .module
            .get_function(s.call_stack.current().unwrap().function)
            .unwrap();
        let op = s.module.bytecode[(f.bytecode_offset + s.pc()) as usize];
        s.global_instruction_count += 1;
        s.set_pc(s.pc() + 1);
        assert!(matches!(
            DISPATCH_TABLE[op as usize](s).unwrap(),
            DispatchResult::Continue
        ));
    }
}

fn snapshot(s: &InterpreterState) -> (u64, u64, u32, u64, usize, [(u32, u16); 2]) {
    (
        s.get_reg(Reg(0)).bits(),
        s.get_reg(OWNER).bits(),
        s.pc(),
        s.global_instruction_count,
        s.call_stack.depth(),
        std::array::from_fn(|i| s.registers.get_generation_epoch(i as u32)),
    )
}

#[test]
fn method_charges_one_opcode_and_the_selected_body_even_on_receiver_alias() {
    for value in [0.0, -0.0, -2.125, f64::INFINITY] {
        let mut fast = machine(true);
        let mut slow = machine(true);
        let (a, site) = enter(&mut fast, Value::from_f64(value));
        let (b, _) = enter(&mut slow, Value::from_f64(value));
        a.config.max_instructions = 20;
        site.run(a).expect("warm graph edge");
        execute_wire(b);
        assert_eq!(snapshot(a), snapshot(b));
        assert_eq!(a.global_instruction_count, 20);
        // Reopen retired slots before observing their next live generation.
        a.registers.push_frame(2);
        b.registers.push_frame(2);
        for slot in 2..4 {
            assert_eq!(
                a.registers.get_generation_epoch(slot),
                b.registers.get_generation_epoch(slot)
            );
        }
    }
}

#[test]
fn refusal_preserves_opcode_frame_and_receiver_for_replay() {
    let mut vm = machine(true);
    let (s, site) = enter(&mut vm, Value::from_f64(-5.0));
    let miss = |state: &mut InterpreterState, candidate: Site| {
        let before = snapshot(state);
        assert!(candidate.run(state).is_none());
        assert_eq!(before, snapshot(state));
    };
    for budget in 17..20 {
        s.config.max_instructions = budget;
        miss(s, site);
    }
    s.config.max_instructions = 0;
    miss(
        s,
        Site {
            resume: site.resume + 1,
            ..site
        },
    );
    let other = s.module.functions[0].name;
    miss(
        s,
        Site {
            selector: other,
            ..site
        },
    );
    s.config.trace_enabled = true;
    miss(s, site);
    s.config.trace_enabled = false;
    s.set_reg(Reg(0), Value::from_i64(5));
    miss(s, site);
    s.set_reg(Reg(0), Value::from_f64(-5.0));
    s.grad_recording = true;
    miss(s, site);
    s.grad_recording = false;
    execute_wire(s);
    assert_eq!(s.get_reg(Reg(0)).try_as_f64(), Some(-10.0));
    let mut cold = machine(false);
    let (s, site) = enter(&mut cold, Value::from_f64(5.0));
    miss(s, site);
    let mut pc = 0;
    let op = decode_instruction(&s.module.bytecode, &mut pc).unwrap();
    assert!(Site::link(0, pc, op, 2, Reg(0)).is_none());
    assert_eq!(s.module.bytecode[0], Opcode::CallM as u8);
}

#[test]
fn private_method_binds_the_current_caller_and_rechecks_each_shadow_value() {
    let mut vm = machine(true);
    let (s, site) = enter(&mut vm, Value::from_f64(77.0));
    // The preflight PC differs from the projected opcode. Neither the live
    // register nor a value from an earlier turn may be used as the receiver.
    s.set_pc(site.resume);
    s.config.max_instructions = 20;
    let before = snapshot(s);
    assert!(s.call_stack.parent().is_none());
    let call = site.bind(s, CALLER, site.resume).expect("virtual producer");
    let mut retirement = Default::default();
    for value in [-2.125, 0.0, -0.0, f64::INFINITY] {
        let mut wire = machine(true);
        let (other, _) = enter(&mut wire, Value::from_f64(value));
        execute_wire(other);
        let (dst, answer, extra, delta) = call
            .evaluate(&mut retirement, |id, reg| {
                assert_eq!(id, 0);
                assert_eq!(reg, site.receiver);
                Value::from_f64(value)
            })
            .unwrap();
        assert_eq!(dst, site.receiver);
        assert_eq!(answer.bits(), other.get_reg(dst).bits());
        assert_eq!(site.resume, other.pc());
        assert_eq!(
            s.global_instruction_count + 1 + extra,
            other.global_instruction_count
        );
        assert_eq!(delta, &[2, 2]);
    }
    let nan = Value::from_f64(f64::from_bits(0x7ff8_0000_0000_002a));
    assert!(nan.is_nan_float());
    for value in [nan, Value::from_i64(3), Value::unit()] {
        assert!(call.evaluate(&mut retirement, |_, _| value).is_none());
    }
    s.config.max_instructions = 19;
    assert!(
        site.bind(s, CALLER, site.resume)
            .unwrap()
            .evaluate(&mut retirement, |_, _| Value::from_f64(3.0))
            .is_none()
    );
    assert_eq!(before, snapshot(s));
}

#[test]
fn private_method_rejects_mismatched_selection_return_and_frame() {
    let mut cold = machine(false);
    let (s, site) = enter(&mut cold, Value::from_f64(1.0));
    assert!(site.bind(s, CALLER, site.resume).is_none());
    let mut warm = machine(true);
    let (s, site) = enter(&mut warm, Value::from_f64(1.0));
    let before = snapshot(s);
    let valid = |s: &InterpreterState| site.bind(s, CALLER, site.resume).is_some();
    assert!(valid(s));
    assert!(site.bind(s, FunctionId(1), site.resume).is_none());
    assert!(site.bind(s, CALLER, site.resume + 1).is_none());
    // Even when the receiver aliases the destination both positions are
    // required, and an incomplete suffix must never be admitted.
    let mut count = 0;
    let dst = site.bind_operands(|r| {
        count += 1;
        (r != OWNER).then_some(r)
    });
    assert_eq!((dst, count), (Some(site.dst), 2));
    let mut one = Some(site.dst);
    assert!(site.bind_operands(|_| one.take()).is_none());
    let other = s.module.functions[0].name;
    for candidate in [
        Site {
            receiver: OWNER,
            ..site
        },
        Site { dst: OWNER, ..site },
        Site {
            receiver: Reg(2),
            ..site
        },
        Site {
            dst: Reg(2),
            ..site
        },
    ] {
        assert!(
            candidate
                .bind_operands(|r| (r.0 < 2 && r != OWNER).then_some(r))
                .is_none()
        );
        assert!(candidate.bind(s, CALLER, site.resume).is_none());
    }
    for candidate in [
        Site {
            pc: u32::MAX,
            ..site
        },
        Site {
            resume: site.resume - 1,
            ..site
        },
        Site {
            args: RegRange::new(Reg(0), 1),
            ..site
        },
        Site {
            selector: other,
            ..site
        },
    ] {
        assert!(candidate.bind(s, CALLER, candidate.resume).is_none());
    }
    let key = Key::numeric_opcode(s, site.pc).unwrap();
    let plan = s.bound_cache.prefix(&s.module, key).unwrap();
    for changed in [
        Plan {
            target: CALLER,
            ..plan.clone()
        },
        Plan {
            registers: 1,
            ..plan.clone()
        },
        Plan {
            entry: Entry::Float(other),
            ..plan.clone()
        },
        Plan {
            resume: site.resume - 1,
            ..plan.clone()
        },
    ] {
        s.bound_cache.record_prefix(&s.module, key, changed);
        assert!(!valid(s));
    }
    s.bound_cache.record_prefix(&s.module, key, plan);
    s.call_stack.current_mut().unwrap().operand_end = site.resume;
    assert!(!valid(s));
    s.call_stack.current_mut().unwrap().operand_end = u32::MAX;
    s.call_stack
        .current_mut()
        .unwrap()
        .parameter_convention_checked = false;
    assert!(!valid(s));
    validate_frame_parameter_convention(s).unwrap();
    s.registers.push_frame(2);
    assert!(!valid(s));
    s.registers.pop_frame(2);
    assert!(valid(s));
    assert_eq!(before, snapshot(s));
}
