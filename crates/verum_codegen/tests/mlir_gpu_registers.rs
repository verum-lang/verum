//! Check the SSA owner after a register is rebound and the block has moved.
use verum_codegen::mlir::{GpuLoweringConfig, MlirContext, VbcToMlirGpuLowering};
use verum_mlir::ir::{
    BlockLike, Identifier, RegionLike,
    attribute::IntegerAttribute,
    operation::{OperationLike, OperationResult},
};
use verum_vbc::{
    Instruction, VbcModule, bytecode,
    instruction::{BinaryIntOp, Reg},
    module::{FunctionDescriptor, FunctionId},
    types::{TypeId, TypeRef},
};

fn append_add(module: &mut VbcModule, name: &str, offset: i64) {
    let mut function = FunctionDescriptor::new(module.intern_string(name));
    function.id = FunctionId(module.functions.len() as u32);
    function.return_type = TypeRef::Concrete(TypeId::INT);
    function.is_gpu_only = true;
    function.register_count = 2;
    function.bytecode_offset = module.bytecode.len() as u32;
    for op in [
        Instruction::LoadI {
            dst: Reg(0),
            value: offset,
        },
        Instruction::LoadI {
            dst: Reg(1),
            value: 3,
        },
        Instruction::BinaryI {
            op: BinaryIntOp::Add,
            dst: Reg(0),
            a: Reg(0),
            b: Reg(1),
        },
        Instruction::Ret { value: Reg(0) },
    ] {
        bytecode::encode_instruction(&op, &mut module.bytecode);
    }
    function.bytecode_length = module.bytecode.len() as u32 - function.bytecode_offset;
    module.header.function_table_count = function.id.0 + 1;
    module.add_function(function);
}

#[test]
fn register_bindings_follow_their_own_function_after_lowering() {
    let mut input = VbcModule::new("gpu-registers".into());
    append_add(&mut input, "positive", 17);
    append_add(&mut input, "negative", -29);
    let owner = MlirContext::new().unwrap();
    let context = owner.context();
    let module = {
        let mut lowering = VbcToMlirGpuLowering::new(context, GpuLoweringConfig::default());
        lowering.lower_module(&input).unwrap()
    };
    assert!(module.as_operation().verify());
    let mut function = module.body().first_operation();
    for offset in [17, -29] {
        let current = function.unwrap();
        let block = current.region(0).unwrap().first_block().unwrap();
        let returned = block.terminator().unwrap().operand(0).unwrap();
        let sum = OperationResult::try_from(returned).unwrap().owner();
        assert_eq!(sum.name(), Identifier::new(context, "arith.addi"));
        assert_eq!(sum.block(), Some(block));
        for (index, expected) in [offset, 3].into_iter().enumerate() {
            let operand = sum.operand(index).unwrap();
            let constant = OperationResult::try_from(operand).unwrap().owner();
            assert_eq!(constant.block(), Some(block));
            let attr = constant.attribute("value").unwrap();
            assert_eq!(IntegerAttribute::try_from(attr).unwrap().value(), expected);
        }
        function = current.next_in_block();
    }
    assert!(function.is_none());
}
