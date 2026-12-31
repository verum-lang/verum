//! T6929/T6534. Keep a writable receiver alive across policy and budget changes.
#![cfg(feature = "codegen")]

use verum_fast_parser::Parser;
use verum_vbc::{
    Instruction, Value,
    bytecode::decode_instructions,
    codegen::VbcCodegen,
    interpreter::{
        Interpreter, InterpreterConfig, InterpreterError, InterpreterImage, dispatch_loop_table,
    },
    jit::{
        CompiledScalarRegion, JitCompileError, JitPolicy, LiveFrameExits, exec_mem::ExecMemError,
    },
    module::FunctionId,
    serialize::serialize_interpreter_cache,
    typed_facts::TypedExecutionFacts,
    types::StringId,
};

const SOURCE: &str = r#"
type Accumulate is protocol { fn advance_by(&mut self, delta: Int) -> Int; };
type Tally is { total: Int, writes: Int };
implement Accumulate for Tally {
    fn advance_by(&mut self, delta: Int) -> Int {
        self.total = self.total + delta;
        self.writes = self.writes + 1;
        self.total
    }
}
fn make_tally() -> Tally { Tally { total: 5, writes: 0 } }
fn drive(t: &mut dyn Accumulate, delta: Int) -> Int { t.advance_by(delta) }
"#;

fn instantiate(bytes: &[u8], jit_policy: JitPolicy) -> Interpreter {
    let mut image = InterpreterImage::decode_cache(bytes).unwrap();
    image.prepare_dispatch();
    image
        .instantiate(InterpreterConfig {
            jit_policy,
            timeout_ms: 0,
            count_instructions: false,
            max_instructions: 0,
            ..InterpreterConfig::default()
        })
        .unwrap()
}

fn fields(vm: &Interpreter, owner: Value) -> [i64; 2] {
    assert!(vm.state.heap.contains(owner.as_ptr()));
    let fields = vm.state.record_named_fields(owner).unwrap();
    let read = |name: &str| {
        fields
            .iter()
            .find(|(key, _)| key == name)
            .unwrap()
            .1
            .try_as_i64()
            .unwrap()
    };
    [read("total"), read("writes")]
}

fn complete(vm: &Interpreter, owner: Value, expected: [i64; 2], result: Value) {
    assert_eq!(result.try_as_i64(), Some(expected[0]));
    assert_eq!(fields(vm, owner), expected);
    assert_eq!(vm.state.call_stack.depth(), 0);
    assert_eq!(vm.state.registers.top(), 0);
}

fn run(vm: &mut Interpreter, driver: FunctionId, owner: Value, delta: i64, expected: [i64; 2]) {
    let result = vm
        .execute_function_with_args(driver, &[owner, Value::from_i64(delta)])
        .unwrap();
    complete(vm, owner, expected, result);
}

fn exits(vm: &Interpreter) -> LiveFrameExits {
    vm.state.baseline_jit().unwrap().live_frame_exits()
}

#[test]
fn callm_loop_exhaustion_keeps_the_borrow_and_commits_each_store_once() {
    use JitPolicy::{AllowNative, Disabled};
    use verum_vbc::Reg;

    let source = SOURCE.replace(
        "self.total = self.total + delta;\n        self.writes = self.writes + 1;",
        r#"let mut i = 0;
        while i < delta {
            self.total = self.total + 2;
            self.writes = self.writes + 1;
            i = i + 1;
        }"#,
    );
    let ast = Parser::new(&source).parse_module().unwrap();
    let mut module = VbcCodegen::new().compile_module(&ast).unwrap();
    module.typed_facts = TypedExecutionFacts::derive_for_module(&module);
    let bytes = serialize_interpreter_cache(&mut module).unwrap();
    let mut oracle = instantiate(&bytes, Disabled);
    let mut vm = instantiate(&bytes, AllowNative);
    let m = vm.state.module();
    let factory = m.find_function_by_name("make_tally").unwrap();
    let driver = m.find_function_by_name("drive").unwrap();
    let method = m
        .functions
        .iter()
        .find(|f| {
            f.bytecode_length != 0
                && m.get_string(f.name)
                    .is_some_and(|s| s.ends_with(".advance_by"))
        })
        .unwrap()
        .id;
    let f = m.get_function(driver).unwrap();
    let start = f.bytecode_offset as usize;
    let ops = decode_instructions(&m.bytecode[start..start + f.bytecode_length as usize]).unwrap();
    // Bound dispatch retires the receiver binding and its CallM together.
    let prefix = ops
        .iter()
        .position(|op| matches!(op, Instruction::CallM { .. }))
        .unwrap();

    assert!(matches!(ops[prefix - 1], Instruction::BindMethodReceiver { .. }));

    // This driver uses a dynamic call. The budget disables the frameless
    // shortcut. Verify that the callee itself has one writable record view.
    let compiled = match CompiledScalarRegion::compile(AllowNative, m, method, &m.typed_facts) {
        Ok(compiled) => compiled,
        Err(JitCompileError::ExecMem(
            ExecMemError::UnsupportedTarget(_) | ExecMemError::HostPermissionDenied(_),
        )) => return,
        Err(e) => panic!("unexpected loop rejection: {e:?}"),
    };
    let region = compiled.region();
    assert_eq!(region.view_params.len(), 1);
    assert_eq!(region.view_params[0].param_idx, 0);
    assert!(region.view_params[0].writable);
    assert!(!region.has_calls);
    let mut edges = region
        .instructions
        .iter()
        .enumerate()
        .filter_map(|(i, op)| {
            let (header, pc, true) = op.branch_target? else {
                return None;
            };
            Some((header, pc, i, op.pc))
        });
    let (header, target_pc, back, jump_pc) = edges.next().unwrap();
    assert!(edges.next().is_none());

    // One native segment fits. The first paid backedge returns to Tier 0,
    // which can finish two stores on turn two. The cuts differ only by
    // whether its trailing jump was charged.
    let through_two = header + 2 * (back + 1 - header);
    let size = region.instructions.len();
    assert!(size < through_two && through_two < 2 * size);
    let reference = oracle.execute_function(factory).unwrap();
    let owner = vm.execute_function(factory).unwrap();
    let mut expected = [5, 0];
    for (allowance, pc, trips) in [
        (through_two - 1, jump_pc, 2),
        (through_two, target_pc, 2),
        (through_two, target_pc, 3),
    ] {
        let budget = (prefix + allowance) as u64;
        let partial = [expected[0] + 4, expected[1] + 2];
        expected = [expected[0] + trips * 2, expected[1] + trips];
        let before = exits(&vm);
        vm.state.config.jit_policy = AllowNative;
        let stop = |machine: &mut Interpreter, tally: Value| {
            let limit = machine.state.global_instruction_count + budget;
            machine.state.config.max_instructions = limit;
            let err = machine
                .execute_function_with_args(driver, &[tally, Value::from_i64(trips)])
                .unwrap_err();
            assert!(
                matches!(err, InterpreterError::InstructionLimitExceeded { count, limit: cap }
                if cap == limit && count == limit + 1),
                "{err:?}"
            );
            assert_eq!(machine.state.global_instruction_count, limit + 1);
            assert_eq!(machine.state.call_stack.depth(), 2);
            let frame = machine.state.call_stack.current().unwrap();
            assert_eq!((frame.function, frame.pc), (method, pc));
            let registers = &machine.state.registers;
            let receiver = registers.get(frame.reg_base, Reg(0));
            assert!(receiver.is_cbgr_regref() && receiver.cbgr_regref_is_mut());
            let slot = receiver.cbgr_regref_abs();
            assert!(slot < frame.reg_base);
            assert_eq!(registers.get_absolute(slot).to_bits(), tally.to_bits());
            let stamp = registers.get_generation_epoch(slot);
            assert_eq!(
                receiver.to_bits(),
                Value::cbgr_regref(slot, stamp.0, true).to_bits()
            );
            assert_eq!(fields(machine, tally), partial);
            (frame.return_pc, frame.return_reg, slot, stamp)
        };
        assert_eq!(stop(&mut vm, owner), stop(&mut oracle, reference));
        let paused = exits(&vm);
        assert_eq!(paused.deoptimized, before.deoptimized + 1);
        assert_eq!(paused.returned, before.returned);

        vm.state.config.jit_policy = Disabled;
        let finish = |machine: &mut Interpreter, tally: Value| {
            machine.state.config.max_instructions = 0;
            let start = machine.state.global_instruction_count;
            let result = dispatch_loop_table(&mut machine.state).unwrap();
            complete(machine, tally, expected, result);
            machine.state.global_instruction_count - start
        };
        assert_eq!(finish(&mut vm, owner), finish(&mut oracle, reference));
        assert_eq!(exits(&vm), paused);
    }
}

#[test]
fn callm_revocation_and_every_fuel_cut_preserve_receiver_writes() {
    use JitPolicy::{AllowNative, Disabled};

    let ast = Parser::new(SOURCE).parse_module().unwrap();
    let mut module = VbcCodegen::new().compile_module(&ast).unwrap();
    module.typed_facts = TypedExecutionFacts::derive_for_module(&module);
    let bytes = serialize_interpreter_cache(&mut module).unwrap();
    let mut oracle = instantiate(&bytes, Disabled);
    let mut vm = instantiate(&bytes, AllowNative);
    assert!(oracle.state.baseline_jit().is_none());

    // Concrete receivers can be devirtualized. Check the actual dispatch edge
    // and the writable callee admitted from the same interpreter image.
    let m = vm.state.module();
    let factory = m.find_function_by_name("make_tally").unwrap();
    let driver = m.find_function_by_name("drive").unwrap();
    let method = m
        .functions
        .iter()
        .find(|f| {
            f.bytecode_length != 0
                && m.get_string(f.name)
                    .is_some_and(|name| name.ends_with(".advance_by"))
        })
        .expect("implementation of Accumulate for Tally")
        .id;
    let f = m.get_function(driver).unwrap();
    let start = f.bytecode_offset as usize;
    let ops = decode_instructions(&m.bytecode[start..start + f.bytecode_length as usize]).unwrap();
    let mut calls = ops.iter().filter_map(|op| match op {
        Instruction::CallM {
            method_id, args, ..
        } => Some((m.get_string(StringId(*method_id)).unwrap(), args.count)),
        _ => None,
    });
    let (selector, argc) = calls.next().expect("dynamic CallM");
    assert!(
        selector.starts_with("dyn:") && selector.ends_with("Accumulate.advance_by"),
        "{selector}"
    );
    assert_eq!(argc, 1);
    assert!(calls.next().is_none());
    let native = match CompiledScalarRegion::compile(AllowNative, m, method, &m.typed_facts) {
        Ok(compiled) => {
            let views = &compiled.region().view_params;
            assert_eq!(views.len(), 1);
            assert_eq!(views[0].param_idx, 0);
            assert!(views[0].writable);
            true
        }
        Err(JitCompileError::ExecMem(
            ExecMemError::UnsupportedTarget(_) | ExecMemError::HostPermissionDenied(_),
        )) => false,
        Err(e) => panic!("unexpected rejection of mutable method: {e:?}"),
    };

    vm.state.config.jit_policy = Disabled;
    let owner = vm.execute_function(factory).unwrap();
    let reference = oracle.execute_function(factory).unwrap();
    let mut expected = [5, 0];
    assert_eq!(fields(&vm, owner), expected);
    let mut cost = 0;
    for (policy, delta) in [
        (Disabled, 3),
        (AllowNative, -2),
        (Disabled, 7),
        (AllowNative, 4),
    ] {
        expected[0] += delta;
        expected[1] += 1;
        let start = oracle.state.global_instruction_count;
        run(&mut oracle, driver, reference, delta, expected);
        cost = oracle.state.global_instruction_count - start;

        let before = exits(&vm);
        let bytes_before = vm.state.baseline_jit().unwrap().arena_code_bytes();
        vm.state.config.jit_policy = policy;
        run(&mut vm, driver, owner, delta, expected);
        if policy == Disabled {
            assert_eq!(exits(&vm), before);
            assert_eq!(
                vm.state.baseline_jit().unwrap().arena_code_bytes(),
                bytes_before
            );
        } else {
            assert_eq!(exits(&vm).returned, before.returned + u64::from(native));
            assert_eq!(exits(&vm).deoptimized, before.deoptimized);
        }
    }

    // The straight-line method has the same Tier 0 cost for every delta.
    // Sweep each cut, including the interval between the two stores. Compare
    // logical offsets from each VM's own counter after unmetered execution.
    let mut seen = [false; 3];
    for budget in 1..cost {
        let old = expected;
        expected = [old[0] + 2, old[1] + 1];
        vm.state.config.jit_policy = AllowNative;
        let stop = |machine: &mut Interpreter, tally: Value| {
            let limit = machine.state.global_instruction_count + budget;
            machine.state.config.max_instructions = limit;
            let error = machine
                .execute_function_with_args(driver, &[tally, Value::from_i64(2)])
                .unwrap_err();
            assert!(
                matches!(error, InterpreterError::InstructionLimitExceeded { count, limit: cap }
                if cap == limit && count == limit + 1),
                "{error:?}"
            );
            assert_eq!(machine.state.global_instruction_count, limit + 1);
            let frame = machine.state.call_stack.current().unwrap();
            (
                frame.function,
                frame.pc,
                machine.state.call_stack.depth(),
                fields(machine, tally),
            )
        };
        let cursor = stop(&mut oracle, reference);
        assert_eq!(stop(&mut vm, owner), cursor, "budget {budget}");
        if cursor.0 == method {
            let stage = [old, [expected[0], old[1]], expected]
                .iter()
                .position(|&s| s == cursor.3)
                .unwrap();
            seen[stage] = true;
        }

        // Resume the exact suspended frame with permission revoked. One charge
        // above the uninterrupted cost belongs to the failed dispatch attempt.
        let paused = exits(&vm);
        vm.state.config.jit_policy = Disabled;
        for (machine, tally) in [(&mut oracle, reference), (&mut vm, owner)] {
            let end = machine.state.global_instruction_count + cost - budget;
            machine.state.config.max_instructions = end;
            let result = dispatch_loop_table(&mut machine.state).unwrap();
            assert_eq!(machine.state.global_instruction_count, end);
            complete(machine, tally, expected, result);
        }
        assert_eq!(exits(&vm), paused);
    }
    assert_eq!(seen, [true; 3]);

    // The exact allowance succeeds without the failed dispatch charge.
    expected = [expected[0] + 5, expected[1] + 1];
    let end = vm.state.global_instruction_count + cost;
    vm.state.config.jit_policy = AllowNative;
    vm.state.config.max_instructions = end;
    run(&mut vm, driver, owner, 5, expected);
    assert_eq!(vm.state.global_instruction_count, end);

    // Re-enter the unmetered method after the metered cache and revocation.
    let before = exits(&vm);
    vm.state.config.max_instructions = 0;
    vm.state.config.jit_policy = AllowNative;
    run(
        &mut vm,
        driver,
        owner,
        -3,
        [expected[0] - 3, expected[1] + 1],
    );
    assert_eq!(exits(&vm).returned, before.returned + u64::from(native));
}

#[test]
fn callm_return_allocation_failure_does_not_replay_writes() {
    use verum_vbc::value::{BoxedIntegerCapacityGuard, MAX_SMALL_INT};

    // Only the return value needs a wide slot. The receiver fields and both
    // arguments remain representable, so the method runs both stores first.
    let source = SOURCE
        .replace("self.total + delta;", "self.total + 1;")
        .replace("        self.total\n", "        self.total + delta\n");
    let ast = Parser::new(&source).parse_module().unwrap();
    let mut module = VbcCodegen::new().compile_module(&ast).unwrap();
    module.typed_facts = TypedExecutionFacts::derive_for_module(&module);
    let bytes = serialize_interpreter_cache(&mut module).unwrap();
    for policy in [JitPolicy::Disabled, JitPolicy::AllowNative] {
        let mut vm = instantiate(&bytes, policy);
        let factory = vm
            .state
            .module()
            .find_function_by_name("make_tally")
            .unwrap();
        let driver = vm.state.module().find_function_by_name("drive").unwrap();
        let owner = vm.execute_function(factory).unwrap();
        let error = {
            let _cap = BoxedIntegerCapacityGuard::with_max_entries(0, 0);
            vm.execute_function_with_args(driver, &[owner, Value::from_i64(MAX_SMALL_INT)])
                .unwrap_err()
        };
        assert_eq!(fields(&vm, owner), [6, 1], "{policy:?}: {error:?}");
        assert!(
            matches!(error, InterpreterError::OutOfMemory { .. }),
            "{error:?}"
        );
    }
}
