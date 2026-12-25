//! Match the integer recurrence in scripts/ci/measure_script_runtime.py.
//! The VBC is fixed here so changes in source lowering cannot remove a call
//! or a drop. Criterion's time is for STEPS iterations of the VM loop.
//! Divide it by STEPS for ns/step when the input is in ns.

use criterion::{BenchmarkId, Criterion, Throughput};
use std::time::{Duration, Instant};
use verum_common::List;
use verum_vbc::{
    FunctionId, Instruction, VbcModule,
    bytecode::encode_instructions_with_fixup,
    instruction::{BinaryIntOp, CompareOp, Reg, RegRange, UnaryIntOp},
    interpreter::Interpreter,
    module::{FunctionDescriptor, ParamDescriptor},
    types::{StringId, TypeId, TypeRef},
};

const STEPS: u64 = 200_000;
const ENTRY: FunctionId = FunctionId(0);

fn append(module: &mut VbcModule, name: &str, registers: u16, params: u8, code: &[Instruction]) {
    let mut f = FunctionDescriptor::new(module.intern_string(name));
    f.id = FunctionId(module.functions.len() as u32);
    f.register_count = registers;
    f.return_type = TypeRef::Concrete(TypeId::INT);
    for _ in 0..params {
        f.params.push(ParamDescriptor {
            name: StringId::EMPTY,
            type_ref: TypeRef::Concrete(TypeId::INT),
            is_mut: false,
            default: None,
            type_name: StringId::EMPTY,
        });
    }
    f.bytecode_offset = module.bytecode.len() as u32;
    f.bytecode_length = encode_instructions_with_fixup(code, &mut module.bytecode) as u32;
    module.add_function(f);
    module.header.function_table_count = module.functions.len() as u32;
}

fn program(direct: bool, drop_int: bool) -> VbcModule {
    use Instruction::{
        BinaryI, Call, CmpI, DropTyped, Jmp, JmpNot, LoadI, LoadSmallI, Ret, UnaryI,
    };
    // r0 is the accumulator and r1 the counter. Both layouts execute
    // exactly the same arithmetic, including the two literal loads.
    let mut step = List::new();
    step.extend([
        LoadSmallI {
            dst: Reg(4),
            value: 33,
        },
        LoadI {
            dst: Reg(5),
            value: 1_000_003,
        },
        BinaryI {
            op: BinaryIntOp::Mul,
            dst: Reg(2),
            a: Reg(0),
            b: Reg(4),
        },
        BinaryI {
            op: BinaryIntOp::Add,
            dst: Reg(3),
            a: Reg(2),
            b: Reg(1),
        },
        BinaryI {
            op: BinaryIntOp::Mod,
            dst: Reg(0),
            a: Reg(3),
            b: Reg(5),
        },
    ]);
    if drop_int {
        step.push(DropTyped {
            src: Reg(2),
            type_ref: TypeRef::Concrete(TypeId::INT),
        });
    }

    let mut code = List::new();
    // Jump offsets are relative to the instruction itself before fixup.
    let body = if direct { 1 } else { step.len() as i32 };
    code.extend([
        LoadSmallI {
            dst: Reg(0),
            value: 7,
        },
        LoadSmallI {
            dst: Reg(1),
            value: 0,
        },
        LoadI {
            dst: Reg(6),
            value: STEPS as i64,
        },
        CmpI {
            op: CompareOp::Lt,
            dst: Reg(7),
            a: Reg(1),
            b: Reg(6),
        },
        JmpNot {
            cond: Reg(7),
            offset: body + 3,
        },
    ]);
    if direct {
        code.push(Call {
            dst: Reg(0),
            func_id: 1,
            args: RegRange::new(Reg(0), 2),
        });
    } else {
        code.extend(step.iter().cloned());
    }
    code.extend([
        UnaryI {
            op: UnaryIntOp::Inc,
            dst: Reg(1),
            src: Reg(1),
        },
        Jmp {
            offset: -(body + 3),
        },
        Ret { value: Reg(0) },
    ]);

    let mut module = VbcModule::new("script_loop".into());
    append(&mut module, "main", 8, 0, &code);
    if direct {
        step.push(Ret { value: Reg(0) });
        append(&mut module, "script_step", 6, 2, &step);
    }
    module
}

fn checked_vm(direct: bool, drop_int: bool) -> (Interpreter, i64) {
    let expected = (0..STEPS as i64).fold(7, |value, i| (value * 33 + i) % 1_000_003);
    assert_eq!(expected, 534_766);
    let mut vm = Interpreter::try_new_validated(program(direct, drop_int).into()).unwrap();
    vm.state.config.count_instructions = true;
    assert_eq!(
        vm.execute_function(ENTRY).unwrap().try_as_i64(),
        Some(expected)
    );
    let stats = &vm.state.stats;
    let calls = if direct { STEPS } else { 0 };
    // Three initializers, failed comparison + branch, final Ret. Each step
    // has four loop operations, five body operations and optional work.
    let instructions = 6 + STEPS * (9 + u64::from(drop_int)) + 2 * calls;
    assert_eq!(stats.instructions, instructions);
    assert_eq!((stats.calls, stats.returns), (calls, calls + 1));
    assert_eq!(vm.state.registers.top(), 0);
    assert_eq!(vm.state.call_stack.depth(), 0);
    vm.state.config.count_instructions = false;
    (vm, expected)
}

pub(super) fn bench_script_loop(c: &mut Criterion) {
    let mut group = c.benchmark_group("script_loop");
    group.throughput(Throughput::Elements(STEPS));
    group.warm_up_time(Duration::from_secs(1));
    group.measurement_time(Duration::from_secs(4));
    group.sample_size(20);
    for (shape, direct) in [("inline", false), ("direct_call", true)] {
        for (cleanup, drop_int) in [("plain", false), ("drop_int", true)] {
            let mut checked = None;
            group.bench_function(BenchmarkId::new(shape, cleanup), |b| {
                // Delay validation and warm-up until Criterion selects this case.
                let (vm, expected) = checked.get_or_insert_with(|| checked_vm(direct, drop_int));
                b.iter_custom(|iterations| {
                    let mut elapsed = Duration::ZERO;
                    for _ in 0..iterations {
                        // Each invocation gets its own ordinary instruction budget.
                        // Keep the validated module, exclude reset from the loop time.
                        vm.reset();
                        let start = Instant::now();
                        let result = vm.execute_function(ENTRY);
                        elapsed += start.elapsed();
                        assert_eq!(result.unwrap().try_as_i64(), Some(*expected));
                        assert_eq!(vm.state.registers.top(), 0);
                        assert_eq!(vm.state.call_stack.depth(), 0);
                    }
                    elapsed
                });
            });
        }
    }
    group.finish();
}
