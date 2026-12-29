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
