use verum_vbc::{
    bytecode::encode_instruction,
    instruction::{ArithSubOpcode, CompareOp, Instruction, Reg},
    module::{Constant, FunctionDescriptor, FunctionId, VbcModule},
    types::{TypeId, TypeRef},
};

fn add_function(module: &mut VbcModule, name: &str, return_type: TypeId, code: &[Instruction]) {
    let mut desc = FunctionDescriptor::new(module.intern_string(name));
    desc.id = FunctionId(module.functions.len() as u32);
    desc.bytecode_offset = module.bytecode.len() as u32;
    desc.register_count = 4;
    desc.return_type = TypeRef::Concrete(return_type);
    for instruction in code {
        encode_instruction(instruction, &mut module.bytecode);
    }
    desc.bytecode_length = module.bytecode.len() as u32 - desc.bytecode_offset;
    module.add_function(desc);
}

pub fn module(patterns: &[u64]) -> VbcModule {
    let mut module = VbcModule::new("nan_transport".into());
    let message = module.intern_string("binary64 bits changed");
    let float_bits = Instruction::ArithExtended {
        sub_op: ArithSubOpcode::F64ToBits as u8,
        operands: vec![1, 0],
    };
    let mut main = verum_common::List::new();
    for &bits in patterns {
        let value = f64::from_bits(bits);
        let index = module.add_constant(Constant::Float(value));
        let checked = [
            float_bits.clone(),
            Instruction::LoadI {
                dst: Reg(2),
                value: bits as i64,
            },
            Instruction::CmpI {
                op: CompareOp::Eq,
                dst: Reg(3),
                a: Reg(1),
                b: Reg(2),
            },
            Instruction::Assert {
                cond: Reg(3),
                message_id: message.0,
            },
        ];
        for (name, load) in [
            (
                "pool",
                vec![Instruction::LoadK {
                    dst: Reg(0),
                    const_id: index.0,
                }],
            ),
            ("immediate", vec![Instruction::LoadF { dst: Reg(0), value }]),
            (
                "bitcast",
                vec![
                    Instruction::LoadI {
                        dst: Reg(1),
                        value: bits as i64,
                    },
                    Instruction::ArithExtended {
                        sub_op: ArithSubOpcode::F64FromBits as u8,
                        operands: vec![0, 1],
                    },
                ],
            ),
        ] {
            main.extend_from_slice(&load);
            main.extend_from_slice(&checked);
            let mut probe = load;
            probe.push(float_bits.clone());
            probe.push(Instruction::Ret { value: Reg(1) });
            add_function(
                &mut module,
                &format!("{name}_{}", index.0),
                TypeId::U64,
                &probe,
            );
        }
    }
    main.push(Instruction::RetV);
    add_function(&mut module, "main", TypeId::UNIT, &main);
    add_function(
        &mut module,
        "without_float",
        TypeId::I64,
        &[
            Instruction::LoadI {
                dst: Reg(0),
                value: 73,
            },
            Instruction::Ret { value: Reg(0) },
        ],
    );
    module.header.function_table_count = module.functions.len() as u32;
    module.header.constant_pool_count = module.constants.len() as u32;
    module
}
