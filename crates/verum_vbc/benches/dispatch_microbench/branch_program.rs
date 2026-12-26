//! Isolate register traffic in a short conditional call. Each shape runs
//! on the ordinary validated interpreter. None is a bytecode rewrite.
use verum_common::List;
use verum_vbc::{
    FunctionId, Instruction, VbcModule,
    bytecode::encode_instructions_with_fixup,
    instruction::{BinaryIntOp, CompareOp, Reg, RegRange, UnaryIntOp},
    interpreter::Interpreter,
    module::{FunctionDescriptor, ParamDescriptor},
    types::{StringId, TypeId, TypeRef},
};

pub const STEPS: u64 = 200_000;
pub const ENTRY: FunctionId = FunctionId(0);

pub(crate) fn append(
    module: &mut VbcModule,
    name: &str,
    registers: u16,
    params: u8,
    code: &[Instruction],
) {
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

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Shape {
    Staged,
    DirectArgument,
    DirectResult,
    SmallFrame,
    Inline,
}

pub const SHAPES: [Shape; 5] = [
    Shape::Staged,
    Shape::DirectArgument,
    Shape::DirectResult,
    Shape::SmallFrame,
    Shape::Inline,
];

pub(super) fn vm_for_steps(shape: Shape, steps: u64) -> Interpreter {
    use Instruction::{BinaryI, Call, CmpI, DropTyped, Jmp, JmpNot, LoadI, Mov, Ret, UnaryI};
    let staged = shape == Shape::Staged;
    let moves = matches!(shape, Shape::Staged | Shape::DirectArgument);
    let inline = shape == Shape::Inline;
    let mut step = List::new();
    let (pivot, cond) = if inline {
        (Reg(4), Reg(5))
    } else {
        (Reg(2), Reg(3))
    };
    let result = if inline { Reg(0) } else { Reg(1) };
    let arm = 2 + 2 * i32::from(moves);
    step.extend([
        LoadI {
            dst: pivot,
            value: 511,
        },
        CmpI {
            op: CompareOp::Gt,
            dst: cond,
            a: Reg(0),
            b: pivot,
        },
        // Keep the same typed retirement, even for the scalar pivot.
        DropTyped {
            src: pivot,
            type_ref: TypeRef::Concrete(TypeId::INT),
        },
        JmpNot {
            cond,
            offset: arm + 2,
        },
    ]);
    for (op, value, tmp, intermediate) in [
        (BinaryIntOp::Sub, 7, Reg(2), Reg(3)),
        (BinaryIntOp::Add, 5, Reg(5), Reg(4)),
    ] {
        let literal = if moves { intermediate } else { cond };
        step.push(LoadI {
            dst: literal,
            value,
        });
        step.push(BinaryI {
            op,
            dst: if moves { tmp } else { result },
            a: Reg(0),
            b: literal,
        });
        if moves {
            step.push(Mov {
                dst: intermediate,
                src: tmp,
            });
            step.push(Mov {
                dst: result,
                src: intermediate,
            });
        }
        if op == BinaryIntOp::Sub {
            step.push(Jmp { offset: arm + 1 });
        }
    }

    let mut body = List::new();
    if inline {
        body.extend(step.iter().cloned());
    } else {
        if staged {
            body.push(Mov {
                dst: Reg(4),
                src: Reg(0),
            });
            body.push(Mov {
                dst: Reg(5),
                src: Reg(4),
            });
        }
        body.push(Call {
            dst: Reg(0),
            func_id: 1,
            args: RegRange::new(if staged { Reg(5) } else { Reg(0) }, 1),
        });
        if moves {
            step.push(Mov {
                dst: Reg(6),
                src: result,
            });
        }
        step.push(Ret {
            value: if moves { Reg(6) } else { result },
        });
    }

    let distance = body.len() as i32 + 3;
    let mut code = List::new();
    code.extend([
        LoadI {
            dst: Reg(0),
            value: 123,
        },
        LoadI {
            dst: Reg(1),
            value: 0,
        },
        LoadI {
            dst: Reg(2),
            value: i64::try_from(steps).expect("loop bound fits Int"),
        },
        CmpI {
            op: CompareOp::Lt,
            dst: Reg(3),
            a: Reg(1),
            b: Reg(2),
        },
        JmpNot {
            cond: Reg(3),
            offset: distance,
        },
    ]);
    code.extend(body);
    code.extend([
        UnaryI {
            op: UnaryIntOp::Inc,
            dst: Reg(1),
            src: Reg(1),
        },
        Jmp { offset: -distance },
        Ret { value: Reg(0) },
    ]);
    let mut module = VbcModule::new("branch_calls".into());
    append(&mut module, "main", 6, 0, &code);
    if !inline {
        let registers = if shape == Shape::SmallFrame { 4 } else { 7 };
        append(&mut module, "threshold", registers, 1, &step);
    }
    Interpreter::try_new_validated(module.into()).expect("valid branch program")
}

pub fn checked_vm(shape: Shape) -> Interpreter {
    let mut vm = vm_for_steps(shape, STEPS);
    vm.state.config.count_instructions = true;
    execute_checked(&mut vm);
    let stats = &vm.state.stats;
    let calls = if shape == Shape::Inline { 0 } else { STEPS };
    // Four loop and six conditional instructions per step. Only the
    // subtraction arm jumps over its sibling. Count the arm independently.
    let mut value = 123;
    let mut subtracts = 0;
    for _ in 0..STEPS {
        if value > 511 {
            value -= 7;
            subtracts += 1;
        } else {
            value += 5;
        }
    }
    assert_eq!((value, subtracts), (511, 83_301));
    let per_step = match shape {
        Shape::Staged => 15,
        Shape::DirectArgument => 13,
        Shape::DirectResult | Shape::SmallFrame | Shape::Inline => 10,
    };
    assert_eq!(
        stats.instructions,
        6 + STEPS * per_step + subtracts + 2 * calls
    );
    assert_eq!((stats.calls, stats.returns), (calls, calls + 1));
    vm.state.config.count_instructions = false;
    vm
}

pub fn execute_checked(vm: &mut Interpreter) {
    let value = vm.execute_function(ENTRY).expect("threshold returned");
    assert_eq!(value.try_as_i64(), Some(511));
    assert_eq!(vm.state.registers.top(), 0);
    assert_eq!(vm.state.call_stack.depth(), 0);
}
