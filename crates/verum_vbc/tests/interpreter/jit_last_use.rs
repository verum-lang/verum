//! A compiled native edge supplies no evidence of Tier-0 Call selection.
use super::Sites;
use crate::bytecode::encode_instructions_with_fixup;
use crate::instruction::{Instruction as I, Reg, RegRange};
use crate::interpreter::{Interpreter, InterpreterConfig, InterpreterImage};
use crate::jit::JitPolicy;
use crate::module::{FunctionDescriptor, FunctionId, VbcModule};
use crate::typed_facts::TypedExecutionFacts;
use crate::types::{TypeId, TypeRef};

const CALLER: FunctionId = FunctionId(0);
const OPERAND_PC: u16 = 1;

fn machine(jit_policy: JitPolicy) -> Interpreter {
    let mut module = VbcModule::new("jit_last_use".into());
    let call = I::Call {
        dst: Reg(0),
        func_id: 1,
        args: RegRange::new(Reg(0), 0),
    };
    let load = I::LoadI {
        dst: Reg(0),
        value: 42,
    };
    for (name, first) in [("caller", call), ("leaf", load)] {
        let mut f = FunctionDescriptor::new(module.intern_string(name));
        f.id = FunctionId(module.functions.len() as u32);
        f.register_count = 1;
        f.return_type = TypeRef::Concrete(TypeId::INT);
        f.bytecode_offset = module.bytecode.len() as u32;
        let body = [first, I::Ret { value: Reg(0) }];
        f.bytecode_length = encode_instructions_with_fixup(&body, &mut module.bytecode) as u32;
        module.add_function(f);
    }
    module.header.function_table_count = module.functions.len() as u32;
    module.typed_facts = TypedExecutionFacts::derive_for_module(&module);
    InterpreterImage::from_linked(module.into())
        .unwrap()
        .instantiate(InterpreterConfig {
            jit_policy,
            // Metering forces each child through a separate VM frame.
            max_instructions: 0,
            timeout_ms: 0,
            ..InterpreterConfig::default()
        })
        .unwrap()
}

#[cfg(all(
    any(target_arch = "aarch64", target_arch = "x86_64"),
    any(target_os = "macos", target_os = "linux", target_os = "freebsd", target_os = "windows")
))]
#[test]
fn compiled_call_cannot_authorize_last_use_before_ordinary_entry_or_after_reset() {
    use crate::jit::LiveFrameExits;

    let mut vm = machine(JitPolicy::AllowNative);
    let permitted = |vm: &Interpreter| Sites::reads_only_arguments(&vm.state, CALLER, OPERAND_PC);
    assert!(!permitted(&vm));

    // Compile the exact caller, without entering either function.
    let state = &mut vm.state;
    let cache = state.baseline_jit.as_mut().unwrap();
    let entry = cache.get_or_compile(&state.module, CALLER).unwrap();
    assert!(!entry.has_deopt_ops());
    let bytes = cache.arena_code_bytes();
    assert!(bytes > 0);
    assert_eq!(cache.live_frame_exits(), LiveFrameExits::default());
    assert!(!permitted(&vm));

    // A native-to-native call also leaves the ordinary site unresolved.
    assert_eq!(vm.execute_function(CALLER).unwrap().try_as_i64(), Some(42));
    let exits = vm.state.baseline_jit().unwrap().live_frame_exits();
    assert_eq!((exits.returned, exits.deoptimized), (1, 0));
    assert!(!permitted(&vm));

    // Keep the same image and compiled slot but force actual Tier-0 entry.
    vm.state.config.count_instructions = true;
    assert_eq!(vm.execute_function(CALLER).unwrap().try_as_i64(), Some(42));
    assert_eq!(vm.state.stats.calls, 1);
    assert_eq!(vm.state.stats.max_stack_depth, 2);
    assert_eq!(vm.state.baseline_jit().unwrap().live_frame_exits(), exits);
    vm.state.config.count_instructions = false;
    assert!(permitted(&vm));
    assert!(!Sites::reads_only_arguments(
        &vm.state,
        CALLER,
        OPERAND_PC + 1
    ));

    vm.reset();
    assert_eq!(vm.state.baseline_jit().unwrap().arena_code_bytes(), bytes);
    assert!(!permitted(&vm));
}

#[test]
fn plain_call_discards_the_method_witness_on_miss_hit_and_truncated_operands() {
    use super::super::calls::handle_call;

    let mut vm = machine(JitPolicy::Disabled);
    let state = &mut vm.state;
    state.config.count_instructions = true;
    state.call_stack.push_frame(CALLER, 1, 0, Reg(0)).unwrap();
    state.registers.push_frame(1);
    for warm in [false, true] {
        state.set_pc(u32::from(OPERAND_PC));
        assert_eq!(Sites::plain_body(state, CALLER, OPERAND_PC).is_some(), warm);
        let witness = TypeRef::Concrete(TypeId::BOOL);
        state.pending_call_witness = Some([witness.clone()].into());
        // Proof queries must leave the pending prefix for the actual handler.
        assert!(!Sites::reads_only_arguments(state, CALLER, OPERAND_PC));
        assert_eq!(state.pending_call_witness.as_deref().unwrap(), [witness]);
        handle_call(state).unwrap();
        assert!(state.pending_call_witness.is_none());
        assert!(state.call_stack.current_generic_witnesses().is_none());
        let frame = state.call_stack.pop_frame().unwrap();
        assert_eq!(frame.function, FunctionId(1));
        state.registers.pop_frame(frame.reg_base);
    }

    state.set_pc(u32::from(OPERAND_PC));
    state.call_stack.current_mut().unwrap().operand_end = u32::from(OPERAND_PC);
    state.pending_call_witness = Some([TypeRef::Concrete(TypeId::BOOL)].into());
    assert!(handle_call(state).is_err());
    assert!(state.pending_call_witness.is_none());
    assert_eq!(state.call_stack.depth(), 1);
}

#[test]
fn mismatched_arity_cannot_cache_a_decline_for_the_next_call() {
    use super::super::calls::handle_call;
    use crate::Value;

    let mut vm = machine(JitPolicy::Disabled);
    let s = &mut vm.state;
    s.config.count_instructions = true;
    let module = std::sync::Arc::make_mut(&mut s.module);
    let name = module.intern_string("foreign.Char.make_ascii_uppercase");
    module.functions[1].name = name;
    module.functions[1]
        .params
        .push(crate::module::ParamDescriptor {
            type_ref: TypeRef::Concrete(TypeId::INT),
            ..Default::default()
        });
    // The first site has zero actual arguments. Append a second Call to
    // the same descriptor with one argument at a different operand PC.
    let start = module.bytecode.len() as u32;
    let calls = [0, 1].map(|count| I::Call {
        dst: Reg(1),
        func_id: 1,
        args: RegRange::new(Reg(0), count),
    });
    let first = encode_instructions_with_fixup(&calls[..1], &mut module.bytecode) as u32;
    let second = encode_instructions_with_fixup(&calls[1..], &mut module.bytecode) as u32;
    let caller = &mut module.functions[0];
    caller.register_count = 2;
    caller.bytecode_offset = start;
    caller.bytecode_length = first + second;
    s.bind_image();
    s.call_stack.push_frame(CALLER, 2, 0, Reg(0)).unwrap();
    s.registers.push_frame(2);
    for _ in 0..2 {
        s.set_reg(Reg(0), Value::from_i64(97));
        s.set_pc(1);
        handle_call(s).unwrap();
        let frame = s.call_stack.pop_frame().unwrap();
        assert_eq!(frame.function, FunctionId(1));
        s.registers.pop_frame(frame.reg_base);
        s.set_pc(first + 1);
        handle_call(s).unwrap();
        assert_eq!(s.call_stack.depth(), 1);
        assert_eq!(s.get_reg(Reg(0)).try_as_i64(), Some(65));
        assert_eq!(s.get_reg(Reg(1)).to_bits(), Value::unit().to_bits());
        assert!(!Sites::reads_only_arguments(s, CALLER, (first + 1) as u16));
    }
}
