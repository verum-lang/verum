//! Check the SSA owner after a register is rebound and the block has moved.
use verum_codegen::mlir::{
    GpuLoweringConfig, GpuTarget, MlirCodegen, MlirConfig, MlirContext, VbcToMlirGpuLowering,
    gpu_binary_count,
};
use verum_mlir::ir::{
    BlockLike, Identifier, RegionLike,
    attribute::{IntegerAttribute, StringAttribute},
    operation::{OperationLike, OperationResult},
};
use verum_vbc::{
    Instruction, VbcModule, bytecode,
    instruction::{BinaryIntOp, Reg},
    module::{FunctionDescriptor, FunctionId, ParamDescriptor},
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

fn check_return(module: &verum_mlir::ir::Module<'_>, name: &str, folded: Option<i64>) {
    assert!(module.as_operation().verify());
    let function = module
        .body()
        .first_operation()
        .expect("missing GPU function");
    assert!(
        function.next_in_block().is_none(),
        "unexpected CPU or stale symbol"
    );
    let expected_function = if folded.is_some() {
        "llvm.func"
    } else {
        "func.func"
    };
    assert_eq!(
        function.name().as_string_ref().as_str().unwrap(),
        expected_function
    );
    let symbol = StringAttribute::try_from(function.attribute("sym_name").unwrap()).unwrap();
    assert_eq!(symbol.value(), name);
    let block = function.region(0).unwrap().first_block().unwrap();
    let value = block.terminator().unwrap().operand(0).unwrap();
    let producer = OperationResult::try_from(value).unwrap().owner();
    assert_eq!(producer.block(), Some(block));
    let operation = producer.name();
    let expected = if folded.is_some() {
        "llvm.mlir.constant"
    } else {
        "arith.addi"
    };
    assert_eq!(operation.as_string_ref().as_str().unwrap(), expected);
    if let Some(expected) = folded {
        let value = producer.attribute("value").unwrap();
        assert_eq!(IntegerAttribute::try_from(value).unwrap().value(), expected);
    }
}

#[test]
fn lowering_preserves_the_declared_data_pointer_abi() {
    use verum_codegen::mlir::{PassConfig, PassPipeline};
    use verum_mlir::ir::Module;
    let owner = MlirContext::new().unwrap();
    let context = owner.context();
    let mut module = Module::parse(
        context,
        r#"module attributes {llvm.data_layout = "e-p:16:16"} {
        func.func @keep(%arg: i16) -> i16 { return %arg : i16 }
    }"#,
    )
    .expect("valid 16-bit data layout");
    PassPipeline::new(context, PassConfig::no_opt())
        .run(&mut module)
        .unwrap();
    let attr = module.as_operation().attribute("llvm.data_layout").unwrap();
    assert_eq!(
        StringAttribute::try_from(attr).unwrap().value(),
        "e-p:16:16"
    );
    let function = module.body().first_operation().unwrap();
    assert_eq!(
        function.name().as_string_ref().as_str().unwrap(),
        "llvm.func"
    );
}

#[test]
fn codegen_keeps_the_lowered_module_through_passes_and_transfer() {
    let owner = MlirContext::new().unwrap();
    let config = MlirConfig::new("gpu-registers").with_optimization_level(1);
    let mut codegen = MlirCodegen::new(&owner, config).unwrap();
    assert!(codegen.module().is_err());
    assert!(codegen.verify().is_err());

    // Reusing the same generator must optimize each new input independently.
    for (name, offset) in [("first", 17), ("gpu.binary", -29)] {
        let mut input = VbcModule::new("mixed".into());
        append_add(&mut input, name, offset);
        append_add(&mut input, "host_only", 63);
        input.functions[1].is_gpu_only = false;
        codegen.lower_vbc_module(&input, GpuTarget::Cuda).unwrap();
        assert_eq!(codegen.gpu_stats().unwrap().functions_lowered, 1);
        check_return(codegen.module().unwrap(), name, None);

        let mismatch = codegen.optimize_gpu(GpuTarget::Metal).unwrap_err();
        assert!(
            mismatch
                .to_string()
                .contains("lowered for cuda, requested metal")
        );
        codegen.optimize().unwrap();
        check_return(codegen.module().unwrap(), name, Some(offset + 3));
    }
    let module = codegen.into_module().unwrap();
    check_return(&module, "gpu.binary", Some(-26));
    // Match the operation kind, never the spelling of a function symbol.
    assert!(gpu_binary_count(&module, GpuTarget::Cuda).is_err());
}

#[test]
fn failed_lowering_cannot_reuse_a_previous_artifact() {
    let owner = MlirContext::new().unwrap();
    let mut codegen = MlirCodegen::new(&owner, MlirConfig::default()).unwrap();
    let mut input = VbcModule::new("retry".into());
    append_add(&mut input, "original", 17);
    codegen.lower_vbc_module(&input, GpuTarget::Cuda).unwrap();
    append_add(&mut input, "broken", 42);
    input.functions[1].bytecode_length = u32::MAX;
    let error = codegen
        .lower_vbc_module(&input, GpuTarget::Cuda)
        .unwrap_err();
    let message = error.to_string();
    assert!(
        message.contains("broken") && message.contains("bytecode range"),
        "{message}"
    );
    assert!(codegen.gpu_stats().is_none());
    assert!(codegen.get_mlir_string().is_err());
    assert!(codegen.optimize().is_err());
    assert!(codegen.into_module().is_err());
}

#[test]
fn an_empty_partition_cannot_satisfy_a_gpu_request() {
    let owner = MlirContext::new().unwrap();
    let mut codegen = MlirCodegen::new(&owner, MlirConfig::default()).unwrap();
    let mut input = VbcModule::new("host".into());
    append_add(&mut input, "host_only", 42);
    input.functions[0].is_gpu_only = false;
    for &target in GpuTarget::ALL {
        codegen.lower_vbc_module(&input, target).unwrap();
        assert_eq!(codegen.gpu_stats().unwrap().functions_lowered, 0);
        codegen.verify().unwrap();
        let error = codegen.optimize_gpu(target).unwrap_err().to_string();
        assert!(
            error.contains("No GPU functions") && error.contains(target.as_str()),
            "{error}"
        );
        let error = gpu_binary_count(codegen.module().unwrap(), target)
            .unwrap_err()
            .to_string();
        assert!(
            error.contains("No gpu.binary") && error.contains(target.as_str()),
            "{error}"
        );
    }
}

#[test]
fn gpu_passes_reject_scalar_ir_after_mapping() {
    let owner = MlirContext::new().unwrap();
    let mut input = VbcModule::new("scalar".into());
    append_add(&mut input, "gpu.module", 17);
    let config = MlirConfig::new("scalar").with_optimization_level(1);
    let mut codegen = MlirCodegen::new(&owner, config).unwrap();
    codegen.lower_vbc_module(&input, GpuTarget::Cuda).unwrap();
    check_return(codegen.module().unwrap(), "gpu.module", None);
    let error = codegen
        .optimize_gpu(GpuTarget::Cuda)
        .unwrap_err()
        .to_string();
    assert!(
        error.contains("No gpu.module after kernel outlining for cuda"),
        "{error}"
    );
    assert!(
        codegen.module().is_err(),
        "do not reuse partially transformed IR"
    );
}

#[test]
fn conversion_rejects_a_module_from_a_different_context() {
    use verum_codegen::mlir::{GpuPassConfig, GpuPassPipeline, PassConfig, PassPipeline};

    let owner = MlirContext::new().unwrap();
    let other = MlirContext::new().unwrap();
    let mut input = VbcModule::new("cross-context".into());
    append_add(&mut input, "identity", 17);
    let mut codegen = MlirCodegen::new(&owner, MlirConfig::default()).unwrap();
    codegen.lower_vbc_module(&input, GpuTarget::Cuda).unwrap();
    let mut module = codegen.into_module().unwrap();
    let cpu = PassPipeline::new(other.context(), PassConfig::no_opt());
    let gpu = GpuPassPipeline::new(other.context(), GpuPassConfig::cuda());
    assert!(
        cpu.run(&mut module)
            .unwrap_err()
            .to_string()
            .contains("different contexts")
    );
    assert!(
        gpu.run(&mut module)
            .unwrap_err()
            .to_string()
            .contains("different contexts")
    );
    check_return(&module, "identity", None);
}

fn scalar_module(params: &[TypeId], result: TypeId, body: &[Instruction]) -> VbcModule {
    let mut module = VbcModule::new("registers".into());
    let mut function = FunctionDescriptor::new(module.intern_string("scalar_probe"));
    function.id = FunctionId(0);
    function.return_type = TypeRef::Concrete(result);
    for &ty in params {
        function.params.push(ParamDescriptor {
            type_ref: TypeRef::Concrete(ty),
            ..Default::default()
        });
    }
    function.is_gpu_only = true;
    function.register_count = 2;
    for instruction in body {
        bytecode::encode_instruction(instruction, &mut module.bytecode);
    }
    function.bytecode_length = module.bytecode.len() as u32;
    module.header.function_table_count = 1;
    module.add_function(function);
    module
}

#[test]
fn declared_arguments_are_values_and_unit_returns_have_no_operands() {
    let owner = MlirContext::new().unwrap();
    let mut lowering = VbcToMlirGpuLowering::new(owner.context(), GpuLoweringConfig::default());
    for (slot, ty) in [(0, TypeId::INT), (1, TypeId::FLOAT)] {
        let input = scalar_module(
            &[TypeId::INT, TypeId::FLOAT],
            ty,
            &[Instruction::Ret { value: Reg(slot) }],
        );
        let module = lowering.lower_module(&input).unwrap();
        assert!(module.as_operation().verify());
        let function = module.body().first_operation().unwrap();
        let block = function.region(0).unwrap().first_block().unwrap();
        assert_eq!(block.argument_count(), 2);
        let ret = block.terminator().unwrap();
        assert_eq!(ret.operand_count(), 1);
        let argument: verum_mlir::ir::Value<'_, '_> =
            block.argument(usize::from(slot)).unwrap().into();
        assert_eq!(ret.operand(0).unwrap(), argument);
        assert_eq!(lowering.stats().functions_lowered, 1);
    }
    let input = scalar_module(&[], TypeId::UNIT, &[Instruction::RetV]);
    let module = lowering.lower_module(&input).unwrap();
    assert!(module.as_operation().verify());
    let function = module.body().first_operation().unwrap();
    let block = function.region(0).unwrap().first_block().unwrap();
    assert_eq!(block.terminator().unwrap().operand_count(), 0);
}

#[test]
fn invalid_frames_and_returns_cannot_become_zero_constants() {
    let owner = MlirContext::new().unwrap();
    let mut codegen = MlirCodegen::new(&owner, MlirConfig::default()).unwrap();
    let load = || Instruction::LoadI {
        dst: Reg(0),
        value: 0,
    };
    let ret = || Instruction::Ret { value: Reg(0) };
    let valid = scalar_module(&[], TypeId::INT, &[load(), ret()]);
    codegen.lower_vbc_module(&valid, GpuTarget::Cuda).unwrap();
    codegen.verify().unwrap();
    for (input, reason) in [
        (
            scalar_module(&[], TypeId::INT, &[ret()]),
            "undefined register r0",
        ),
        (
            scalar_module(
                &[],
                TypeId::INT,
                &[
                    Instruction::Mov {
                        dst: Reg(0),
                        src: Reg(1),
                    },
                    ret(),
                ],
            ),
            "undefined register r1",
        ),
        (
            scalar_module(
                &[],
                TypeId::INT,
                &[
                    Instruction::LoadI {
                        dst: Reg(2),
                        value: 0,
                    },
                    ret(),
                ],
            ),
            "outside register frame",
        ),
        (scalar_module(&[], TypeId::INT, &[load()]), "missing return"),
        (
            scalar_module(&[], TypeId::INT, &[load(), ret(), ret()]),
            "after return",
        ),
        (
            scalar_module(&[], TypeId::INT, &[Instruction::RetV]),
            "missing return value",
        ),
        (
            scalar_module(&[], TypeId::UNIT, &[load(), ret()]),
            "expected Unit",
        ),
        (
            scalar_module(&[], TypeId::FLOAT, &[load(), ret()]),
            "expected f64",
        ),
        (
            scalar_module(&[TypeId::BOOL], TypeId::INT, &[ret()]),
            "unsupported parameter type",
        ),
        (
            scalar_module(&[], TypeId::BOOL, &[load(), ret()]),
            "unsupported return type",
        ),
        (
            scalar_module(&[TypeId::INT; 3], TypeId::INT, &[ret()]),
            "parameters exceed register frame",
        ),
    ] {
        let message = codegen
            .lower_vbc_module(&input, GpuTarget::Cuda)
            .unwrap_err()
            .to_string();
        assert!(
            message.contains("scalar_probe") && message.contains(reason),
            "{message}"
        );
        if reason.contains("undefined register") {
            assert!(message.contains("pc 0"), "{message}");
        }
        assert!(codegen.module().is_err());
        assert!(codegen.gpu_stats().is_none());
    }
}
