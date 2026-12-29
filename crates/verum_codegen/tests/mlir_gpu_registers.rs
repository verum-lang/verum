//! Check the SSA owner after a register is rebound and the block has moved.
use verum_codegen::mlir::{
    GpuLoweringConfig, GpuTarget, MlirCodegen, MlirConfig, MlirContext, VbcToMlirGpuLowering,
    gpu_binaries,
};
use verum_mlir::ir::{
    BlockLike, Identifier, RegionLike,
    attribute::{IntegerAttribute, StringAttribute},
    operation::{OperationLike, OperationResult},
};
use verum_vbc::{
    Instruction, VbcModule, bytecode,
    instruction::{
        ArithSubOpcode, BinaryFloatOp, BinaryIntOp, BitwiseOp, GpuSubOpcode, Reg, UnaryFloatOp,
        UnaryIntOp,
    },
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
    assert!(gpu_binaries(&module, GpuTarget::Cuda).is_err());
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
        let error = gpu_binaries(codegen.module().unwrap(), target)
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
fn scalar_division_preserves_faults_before_a_device_export() {
    use Instruction as I;
    let owner = MlirContext::new().unwrap();
    let mut cg = MlirCodegen::new(&owner, MlirConfig::default()).unwrap();
    let mut reserved = VbcModule::new("reserved".into());
    append_add(&mut reserved, "llvm.trap", 0);
    let error = cg.lower_vbc_module(&reserved, GpuTarget::Cuda).unwrap_err();
    assert!(error.to_string().contains("reserved LLVM intrinsic name"));
    for op in [
        BinaryIntOp::Div,
        BinaryIntOp::Mod,
        BinaryIntOp::UDiv,
        BinaryIntOp::UMod,
    ] {
        let b = Reg(1);
        let binary = I::BinaryI {
            op,
            dst: b,
            a: Reg(0),
            b,
        };
        let known = |value| {
            scalar_module(
                &[TypeId::INT],
                TypeId::UNIT,
                &[I::LoadI { dst: b, value }, binary.clone(), I::RetV],
            )
        };
        let dead = scalar_module(&[TypeId::INT; 2], TypeId::UNIT, &[binary.clone(), I::RetV]);
        let folded = scalar_module(
            &[TypeId::INT],
            TypeId::INT,
            &[
                I::LoadI { dst: b, value: 7 },
                I::BinaryI {
                    op: BinaryIntOp::Sub,
                    dst: b,
                    a: b,
                    b,
                },
                binary.clone(),
                I::Ret { value: b },
            ],
        );
        cg.lower_vbc_module(&folded, GpuTarget::Cuda).unwrap();
        cg.optimize().unwrap();
        let ir = cg.get_mlir_string().unwrap();
        assert!(ir.contains("llvm.intr.trap"), "{ir}");
        for forbidden in ["arith.divsi", "arith.remsi", "arith.divui", "arith.remui"] {
            assert!(!ir.contains(forbidden), "{ir}");
        }
        for target in [
            GpuTarget::Cuda,
            GpuTarget::Rocm,
            GpuTarget::Vulkan,
            GpuTarget::Metal,
        ] {
            let err = cg
                .lower_vbc_module(&known(0), target)
                .unwrap_err()
                .to_string();
            for needle in [
                "scalar_probe",
                "at pc",
                "divisor r1",
                "zero integer divisor",
            ] {
                assert!(err.contains(needle), "{err}");
            }
            assert!(cg.module().is_err());
            cg.lower_vbc_module(&dead, target).unwrap();
            cg.optimize().unwrap();
            // RetV discards the result. The failure must still be observable.
            assert!(cg.get_mlir_string().unwrap().contains("llvm.intr.trap"));
            let err = cg
                .optimize_gpu(target)
                .err()
                .expect("unguarded device export")
                .to_string();
            for needle in [
                "scalar_probe",
                "at pc 0",
                target.as_str(),
                "device fault channel",
                "divisor r1",
            ] {
                assert!(err.contains(needle), "{err}");
            }
            assert!(cg.module().is_err());
            cg.lower_vbc_module(&known(-1), target).unwrap();
            cg.optimize().unwrap();
            assert!(!cg.get_mlir_string().unwrap().contains("llvm.intr.trap"));
        }
    }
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
fn unary_writes_read_the_old_ssa_value_and_rebind_only_the_destination() {
    let owner = MlirContext::new().unwrap();
    for (dst, src) in [(Reg(0), Reg(0)), (Reg(1), Reg(0))] {
        let input = scalar_module(
            &[TypeId::INT, TypeId::INT],
            TypeId::INT,
            &[
                Instruction::Nop,
                Instruction::UnaryI {
                    op: UnaryIntOp::Neg,
                    dst,
                    src,
                },
                Instruction::Ret { value: dst },
            ],
        );
        let mut codegen = MlirCodegen::new(&owner, MlirConfig::default()).unwrap();
        codegen.lower_vbc_module(&input, GpuTarget::Cuda).unwrap();
        codegen.validate_gpu_partition(GpuTarget::Cuda).unwrap();
        let stats = codegen.gpu_stats().unwrap();
        assert_eq!(stats.instructions_processed, 3);
        assert_eq!(stats.mlir_ops_generated, 3); // constant, subtraction, return
        assert_eq!(stats.skipped_cpu_ops, 0);
        let function = codegen.module().unwrap().body().first_operation().unwrap();
        let block = function.region(0).unwrap().first_block().unwrap();
        let returned = block.terminator().unwrap().operand(0).unwrap();
        let sub = OperationResult::try_from(returned).unwrap().owner();
        assert_eq!(sub.name(), Identifier::new(owner.context(), "arith.subi"));
        let zero = OperationResult::try_from(sub.operand(0).unwrap())
            .unwrap()
            .owner();
        assert_eq!(
            IntegerAttribute::try_from(zero.attribute("value").unwrap())
                .unwrap()
                .value(),
            0
        );
        let arg: verum_mlir::ir::Value<'_, '_> = block.argument(0).unwrap().into();
        assert_eq!(sub.operand(1).unwrap(), arg);
    }
}

#[test]
fn binary_scalar_kind_follows_the_operands_across_slot_reuse() {
    let owner = MlirContext::new().unwrap();
    let (a, b) = (Reg(0), Reg(1));
    let sub = || Instruction::BinaryI {
        op: BinaryIntOp::Sub,
        dst: b,
        a,
        b,
    };
    let input = scalar_module(
        &[TypeId::INT, TypeId::FLOAT],
        TypeId::INT,
        &[
            Instruction::Mov { dst: a, src: b },
            sub(),
            Instruction::LoadI { dst: a, value: 7 },
            Instruction::LoadI { dst: b, value: 3 },
            sub(),
            Instruction::Ret { value: b },
        ],
    );
    let mut lower = VbcToMlirGpuLowering::new(owner.context(), GpuLoweringConfig::default());
    let module = lower.lower_module(&input).unwrap();
    assert!(module.as_operation().verify());
    let function = module.body().first_operation().unwrap();
    let block = function.region(0).unwrap().first_block().unwrap();
    let first = block.first_operation().unwrap();
    assert_eq!(first.name(), Identifier::new(owner.context(), "arith.subf"));
    let arg: verum_mlir::ir::Value<'_, '_> = block.argument(1).unwrap().into();
    assert_eq!(first.operand(0).unwrap(), arg);
    assert_eq!(first.operand(1).unwrap(), arg);
    let returned = block.terminator().unwrap().operand(0).unwrap();
    let last = OperationResult::try_from(returned).unwrap().owner();
    assert_eq!(last.name(), Identifier::new(owner.context(), "arith.subi"));
    assert_eq!(lower.stats().instructions_processed, 6);
    assert_eq!(lower.stats().mlir_ops_generated, 5);
    assert_eq!(lower.stats().skipped_cpu_ops, 0);
}

#[cfg(feature = "aot")]
#[test]
fn erased_and_explicit_float_arithmetic_execute_with_the_same_llvm_abi() {
    use verum_codegen::mlir::aot::{AotCompiler, AotConfig};
    use verum_llvm::{
        OptimizationLevel, context::Context, memory_buffer::MemoryBuffer, module::Module,
    };

    let owner = MlirContext::new().unwrap();
    let dir = tempfile::tempdir().unwrap();
    let compiler = AotCompiler::new(&owner, AotConfig::new().with_optimization_level(3));
    let (a, b) = (Reg(0), Reg(1));
    let cases: [(BinaryIntOp, BinaryFloatOp, fn(f64, f64) -> f64); 3] = [
        (BinaryIntOp::Add, BinaryFloatOp::Add, |x, y| x + y),
        (BinaryIntOp::Sub, BinaryFloatOp::Sub, |x, y| x - y),
        (BinaryIntOp::Mul, BinaryFloatOp::Mul, |x, y| x * y),
    ];
    for (integer, float, reference) in cases {
        for (op, dst) in [
            (
                Instruction::BinaryI {
                    op: integer,
                    dst: b,
                    a,
                    b,
                },
                b,
            ),
            (
                Instruction::BinaryF {
                    op: float,
                    dst: a,
                    a,
                    b,
                },
                a,
            ),
        ] {
            let image = scalar_module(
                &[TypeId::FLOAT, TypeId::FLOAT],
                TypeId::FLOAT,
                &[op.clone(), Instruction::Ret { value: dst }],
            );
            assert_eq!(
                bytecode::decode_instruction(&image.bytecode, &mut 0).unwrap(),
                op
            );
            let mut cg = MlirCodegen::new(&owner, MlirConfig::default()).unwrap();
            cg.lower_vbc_module(&image, GpuTarget::Cuda).unwrap();
            cg.validate_gpu_partition(GpuTarget::Cuda).unwrap();
            cg.optimize().unwrap();
            let path = dir.path().join("binary.bc");
            compiler
                .compile_to_bitcode(cg.module().unwrap(), &path)
                .unwrap();
            let buffer = MemoryBuffer::create_from_file(&path).unwrap();
            let llvm = Context::create();
            let ir = Module::parse_bitcode_from_buffer(&buffer, &llvm).unwrap();
            ir.verify().unwrap();
            let probe = ir.get_function("scalar_probe").unwrap();
            let double = llvm.f64_type();
            assert_eq!(
                probe.get_type(),
                double.fn_type(&[double.into(), double.into()], false)
            );
            assert_eq!(probe.get_call_conventions(), 0);
            let engine = ir
                .create_jit_execution_engine(OptimizationLevel::None)
                .unwrap();
            // SAFETY: The translated, verified function has the exact host ABI checked above.
            let function = unsafe {
                engine.get_function::<unsafe extern "C" fn(f64, f64) -> f64>("scalar_probe")
            }
            .unwrap();
            for (x, y) in [
                (1.25, -3.75),
                (-0.0, 0.0),
                (-0.0, -0.0),
                (f64::MAX, 2.0),
                (f64::INFINITY, f64::NEG_INFINITY),
                (f64::INFINITY, 0.0),
                (f64::NAN, 1.0),
            ] {
                // SAFETY: The JIT and its context remain alive for this call.
                let actual = unsafe { function.call(x, y) };
                let expected = reference(x, y);
                if expected.is_nan() {
                    assert!(actual.is_nan(), "{op:?} {x:?} {y:?}");
                } else {
                    assert_eq!(actual.to_bits(), expected.to_bits(), "{op:?} {x:?} {y:?}");
                }
            }
        }
    }
}

#[cfg(feature = "aot")]
#[test]
fn unary_edges_survive_vbc_to_optimized_llvm_bitcode() {
    use verum_codegen::mlir::aot::{AotCompiler, AotConfig};
    use verum_llvm::{context::Context, memory_buffer::MemoryBuffer, module::Module};
    let owner = MlirContext::new().unwrap();
    let temp = tempfile::tempdir().unwrap();
    let path = temp.path().join("unary.bc");
    let compiler = AotCompiler::new(&owner, AotConfig::new().with_optimization_level(2));
    let r = Reg(0);
    let check = |ty, load, op, expected: u64| {
        let input = scalar_module(&[], ty, &[load, op, Instruction::Ret { value: r }]);
        let mut cg =
            MlirCodegen::new(&owner, MlirConfig::new("unary").with_optimization_level(1)).unwrap();
        cg.lower_vbc_module(&input, GpuTarget::Cuda).unwrap();
        cg.validate_gpu_partition(GpuTarget::Cuda).unwrap();
        cg.optimize().unwrap();
        compiler
            .compile_to_bitcode(cg.module().unwrap(), &path)
            .unwrap();
        let bytes = std::fs::read(&path).unwrap();
        let buffer = MemoryBuffer::create_from_memory_range_copy(&bytes, "unary");
        let llvm = Context::create();
        let module = Module::parse_bitcode_from_buffer(&buffer, &llvm).unwrap();
        module.verify().unwrap();
        let ret = module
            .get_function("scalar_probe")
            .unwrap()
            .get_first_basic_block()
            .unwrap()
            .get_terminator()
            .unwrap();
        let value = ret.get_operand(0).unwrap().value().unwrap();
        let actual = if ty == TypeId::INT {
            value.into_int_value().get_sign_extended_constant().unwrap() as u64
        } else {
            let (float, lossy) = value.into_float_value().get_constant().unwrap();
            assert!(!lossy);
            float.to_bits()
        };
        assert_eq!(actual, expected);
    };
    for (op, value, expected) in [
        (UnaryIntOp::Neg, 17, -17),
        (UnaryIntOp::Neg, i64::MIN, i64::MIN),
        (UnaryIntOp::Abs, -17, 17),
        (UnaryIntOp::Abs, i64::MIN, i64::MIN),
        (UnaryIntOp::Inc, i64::MAX, i64::MIN),
        (UnaryIntOp::Dec, i64::MIN, i64::MAX),
    ] {
        check(
            TypeId::INT,
            Instruction::LoadI { dst: r, value },
            Instruction::UnaryI { op, dst: r, src: r },
            expected as u64,
        );
    }
    for (integer_opcode, value, expected) in [
        (UnaryIntOp::Neg, 0.0, -0.0_f64),
        (UnaryIntOp::Abs, -0.0, 0.0),
        (UnaryIntOp::Abs, -f64::NAN, f64::NAN),
    ] {
        // Generic operators can carry a specialized Float under an integer opcode.
        let op = if integer_opcode == UnaryIntOp::Neg {
            UnaryFloatOp::Neg
        } else {
            UnaryFloatOp::Abs
        };
        for instruction in [
            Instruction::UnaryI {
                op: integer_opcode,
                dst: r,
                src: r,
            },
            Instruction::UnaryF { op, dst: r, src: r },
        ] {
            check(
                TypeId::FLOAT,
                Instruction::LoadF { dst: r, value },
                instruction,
                expected.to_bits(),
            );
        }
    }
}

#[cfg(feature = "aot")]
#[path = "support/native_symbols.rs"]
mod native_symbols;

#[cfg(feature = "aot")]
#[test]
fn scalar_rounding_executes_translated_ssa_without_math_imports() {
    use verum_codegen::mlir::aot::{AotCompiler, AotConfig};
    use verum_llvm::{
        OptimizationLevel, context::Context, memory_buffer::MemoryBuffer, module::Module,
        values::CallSiteValue,
    };

    let owner = MlirContext::new().unwrap();
    let dir = tempfile::tempdir().unwrap();
    let cases: [(UnaryFloatOp, fn(f64) -> f64); 4] = [
        (UnaryFloatOp::Trunc, f64::trunc),
        (UnaryFloatOp::Floor, f64::floor),
        (UnaryFloatOp::Ceil, f64::ceil),
        (UnaryFloatOp::Round, f64::round),
    ];
    for (op, reference) in cases {
        // Use a dynamic parameter. A folded constant would not exercise the
        // target's instruction selection or expose an import on baseline x86.
        let image = scalar_module(
            &[TypeId::FLOAT],
            TypeId::FLOAT,
            &[
                Instruction::UnaryF {
                    op,
                    src: Reg(0),
                    dst: Reg(0),
                },
                Instruction::Ret { value: Reg(0) },
            ],
        );
        let mut cg = MlirCodegen::new(&owner, MlirConfig::default()).unwrap();
        cg.lower_vbc_module(&image, GpuTarget::Cuda).unwrap();
        cg.validate_gpu_partition(GpuTarget::Cuda).unwrap();
        cg.optimize().unwrap();
        let module = cg.module().unwrap();
        let file = dir.path().join(format!("{op:?}.bc"));
        let compiler = AotCompiler::new(&owner, AotConfig::new().with_optimization_level(3));
        compiler.compile_to_bitcode(module, &file).unwrap();
        let buffer = MemoryBuffer::create_from_file(&file).unwrap();
        let llvm = Context::create();
        let ir = Module::parse_bitcode_from_buffer(&buffer, &llvm).unwrap();
        ir.verify().unwrap();
        let probe = ir.get_function("scalar_probe").unwrap();
        let double = llvm.f64_type();
        assert_eq!(probe.get_type(), double.fn_type(&[double.into()], false));
        assert_eq!(probe.get_call_conventions(), 0);
        for block in probe.get_basic_blocks() {
            for inst in block.get_instructions() {
                if let Ok(call) = CallSiteValue::try_from(inst) {
                    let callee = call.get_called_fn_value().expect("direct intrinsic");
                    assert!(
                        callee.get_name().to_bytes().starts_with(b"llvm."),
                        "{op:?}: external call"
                    );
                }
            }
        }
        let engine = ir
            .create_jit_execution_engine(OptimizationLevel::None)
            .unwrap();
        // SAFETY: Verified the scalar host ABI in the translated bitcode.
        let function =
            unsafe { engine.get_function::<unsafe extern "C" fn(f64) -> f64>("scalar_probe") }
                .unwrap();
        let edges = [
            0.0,
            f64::from_bits(1),
            f64::MIN_POSITIVE,
            0.5_f64.next_down(),
            0.5,
            0.5_f64.next_up(),
            1.0_f64.next_down(),
            1.0,
            1.0_f64.next_up(),
            1.75,
            2.5,
            4_503_599_627_370_496.0_f64.next_down(),
            4_503_599_627_370_496.0,
            f64::MAX,
            f64::INFINITY,
            f64::from_bits(0x7ff8_0000_0000_0055),
            f64::from_bits(0x7ff0_0000_0000_0055),
        ];
        for x in edges.into_iter().flat_map(|v| [v, -v]) {
            let expected = if x.is_nan() { x } else { reference(x) };
            // SAFETY: Called while the engine and its context are live.
            let actual = unsafe { function.call(x) };
            assert_eq!(actual.to_bits(), expected.to_bits(), "{op:?} {x:?}");
        }

        // Cross-emit only. These are CPU objects, not device images.
        for (triple, machine) in [
            ("x86_64-unknown-linux-gnu", 62_u16),
            ("aarch64-unknown-linux-gnu", 183_u16),
        ] {
            let compiler = AotCompiler::new(
                &owner,
                AotConfig::new()
                    .with_target_triple(triple)
                    .with_optimization_level(3),
            );
            let object_path = dir.path().join(format!("{op:?}.{triple}.o"));
            compiler.compile_to_object(module, &object_path).unwrap();
            let bytes = MemoryBuffer::create_from_file(&object_path).unwrap();
            assert_eq!(&bytes.as_slice()[..4], b"\x7fELF");
            assert_eq!(&bytes.as_slice()[18..20], &machine.to_le_bytes());
            let object = bytes.create_object_file().unwrap();
            let imports = native_symbols::checked_imports(&object, &["scalar_probe"]);
            assert!(imports.is_empty(), "{triple} {op:?} imports {imports:?}");
        }
    }
}

#[test]
fn unsupported_writes_cannot_publish_the_previous_register_or_module() {
    let owner = MlirContext::new().unwrap();
    let mut cg = MlirCodegen::new(&owner, MlirConfig::default()).unwrap();
    let r = Reg(0);
    let ret = || Instruction::Ret { value: r };
    let valid = scalar_module(&[TypeId::INT], TypeId::INT, &[ret()]);
    for (ty, op, reason) in [
        (
            TypeId::FLOAT,
            Instruction::UnaryI {
                op: UnaryIntOp::Inc,
                dst: r,
                src: r,
            },
            "requires an Int",
        ),
        (
            TypeId::INT,
            Instruction::UnaryF {
                op: UnaryFloatOp::Neg,
                dst: r,
                src: r,
            },
            "requires a Float",
        ),
        (
            TypeId::INT,
            Instruction::UnaryF {
                op: UnaryFloatOp::Ceil,
                dst: r,
                src: r,
            },
            "requires a Float",
        ),
        (
            TypeId::FLOAT,
            Instruction::UnaryF {
                op: UnaryFloatOp::Sin,
                dst: r,
                src: r,
            },
            "UnaryF Sin",
        ),
        (
            TypeId::INT,
            Instruction::GpuExtended {
                sub_op: GpuSubOpcode::EventRecord as u8,
                operands: vec![0, 0, 1],
            },
            "GpuExtended",
        ),
    ] {
        cg.lower_vbc_module(&valid, GpuTarget::Cuda).unwrap();
        let input = scalar_module(&[ty, ty], ty, &[Instruction::Nop, op, ret()]);
        let error = cg
            .lower_vbc_module(&input, GpuTarget::Cuda)
            .unwrap_err()
            .to_string();
        assert!(
            error.contains("scalar_probe") && error.contains("pc 1") && error.contains(reason),
            "{error}"
        );
        assert!(cg.gpu_stats().is_none());
        assert!(cg.module().is_err());
        assert!(cg.optimize().is_err());
    }
}

// Drive the actual decoder. A failure in the later MLIR verifier cannot
// establish that the VBC operands were checked by the direct lowerer.
fn reject_instruction(
    owner: &MlirContext,
    target: GpuTarget,
    params: &[TypeId],
    op: Instruction,
    expected: &[&str],
) {
    let mut image = scalar_module(
        params,
        TypeId::UNIT,
        &[Instruction::Nop, op.clone(), Instruction::RetV],
    );
    image.functions[0].register_count = 8;
    let mut offset = 1;
    assert_eq!(
        bytecode::decode_instruction(&image.bytecode, &mut offset).unwrap(),
        op
    );
    assert_eq!(
        bytecode::decode_instruction(&image.bytecode, &mut offset).unwrap(),
        Instruction::RetV
    );
    assert_eq!(offset, image.bytecode.len());

    let direct = reject_image(owner, target, &image);
    for fragment in ["scalar_probe", "pc 1"]
        .into_iter()
        .chain(expected.iter().copied())
    {
        assert!(direct.contains(fragment), "{target:?} {op:?}: {direct}");
    }
}

fn reject_image(owner: &MlirContext, target: GpuTarget, image: &VbcModule) -> verum_common::Text {
    let mut lower =
        VbcToMlirGpuLowering::new(owner.context(), GpuLoweringConfig::for_target(target));
    let good = scalar_module(&[], TypeId::UNIT, &[Instruction::RetV]);
    assert!(lower.lower_module(&good).unwrap().as_operation().verify());
    let direct = lower
        .lower_module(image)
        .err()
        .expect("published invalid GPU module")
        .to_string();
    assert_eq!(lower.stats().functions_lowered, 0);
    assert_eq!(lower.stats().memory_transfers, 0);
    assert_eq!(lower.stats().tensor_ops, 0);
    let mut codegen = MlirCodegen::new(owner, MlirConfig::default()).unwrap();
    codegen.lower_vbc_module(&good, target).unwrap();
    codegen.verify().unwrap();
    let error = codegen
        .lower_vbc_module(image, target)
        .unwrap_err()
        .to_string();
    assert!(error.contains(&direct), "{error}");
    assert!(codegen.gpu_stats().is_none());
    assert!(codegen.module().is_err());
    assert!(codegen.optimize().is_err());
    assert!(codegen.into_module().is_err());
    direct.into()
}

#[test]
fn rejected_arithmetic_identifies_sub_opcode_and_function_byte_pc() {
    use ArithSubOpcode as A;

    let owner = MlirContext::new().unwrap();
    let prefix = Instruction::LoadI {
        dst: Reg(1),
        value: 8192,
    };
    let image = |sub_op: u8, src, dst, widths: &[u8]| {
        let mut operands = vec![dst, 0];
        operands.extend_from_slice(widths);
        let op = Instruction::ArithExtended { sub_op, operands };
        let module = scalar_module(
            &[src],
            TypeId::UNIT,
            &[prefix.clone(), op.clone(), Instruction::RetV],
        );
        let mut pc = 0;
        assert_eq!(
            bytecode::decode_instruction(&module.bytecode, &mut pc).unwrap(),
            prefix
        );
        assert!(pc > 1);
        let mut next = pc;
        assert_eq!(
            bytecode::decode_instruction(&module.bytecode, &mut next).unwrap(),
            op
        );
        (module, pc)
    };
    let check = |module: &VbcModule, pc, label: &str, damaged| {
        let error = reject_image(&owner, GpuTarget::Cuda, module);
        let site = format!("GPU function 'scalar_probe' at pc {pc} (byte offset)");
        assert!(error.contains(&site), "{error}");
        assert!(error.contains("(0xBD)"), "{error}");
        assert!(
            error.contains(&format!("ARITH_EXTENDED {label}")),
            "{error}"
        );
        assert_eq!(error.contains("decode error"), damaged, "{error}");
    };

    let conversions: [(A, TypeId, &[u8]); 9] = [
        (A::SextI, TypeId::INT, &[8, 64]),
        (A::ZextI, TypeId::INT, &[8, 64]),
        (A::FptruncF, TypeId::FLOAT, &[]),
        (A::FpextF, TypeId::FLOAT, &[]),
        (A::IntTrunc, TypeId::INT, &[8]),
        (A::F32ToBits, TypeId::FLOAT, &[]),
        (A::F32FromBits, TypeId::INT, &[]),
        (A::F64ToBits, TypeId::FLOAT, &[]),
        (A::F64FromBits, TypeId::INT, &[]),
    ];
    for (op, src, widths) in conversions {
        let label = format!("sub_op=0x{:02X} {}", op.to_byte(), op.mnemonic());
        for dst in [0, 1] {
            let (module, pc) = image(op.to_byte(), src, dst, widths);
            check(&module, pc, &label, false);
        }
    }
    let (mut unknown, pc) = image(0xFF, TypeId::INT, 0, &[]);
    // A module-relative position would be one byte too large.
    unknown.bytecode.insert(0, 0);
    unknown.functions[0].bytecode_offset = 1;
    check(&unknown, pc, "sub_op=0xFF unknown", false);

    let (mut module, pc) = image(A::IntTrunc.to_byte(), TypeId::INT, 0, &[8]);
    let length = module.functions[0].bytecode_length;
    // The backing bytes still exist. Only report header fields inside the function.
    module.functions[0].bytecode_length = (pc + 3) as u32;
    check(&module, pc, "sub_op=0x74 INT_TRUNC", true);
    module.functions[0].bytecode_length = (pc + 1) as u32;
    check(&module, pc, "missing sub_op", true);

    module.functions[0].bytecode_length = length;
    module.functions[0].is_gpu_only = false;
    append_add(&mut module, "other_gpu", 17);
    let mut lower = VbcToMlirGpuLowering::new(owner.context(), GpuLoweringConfig::default());
    assert!(lower.lower_module(&module).unwrap().as_operation().verify());
    assert_eq!(lower.stats().functions_lowered, 1);
}

#[test]
fn rejected_tensor_reductions_preserve_mode_registers_and_decode_boundary() {
    use verum_vbc::{encoding::encode_reg, instruction::TensorSubOpcode as T};

    let owner = MlirContext::new().unwrap();
    // The second byte of r257 looks like the ALL mode. Never read the
    // discriminator at a fixed index or infer an operation from its slot.
    let image = |mode: u8| {
        let mut operands = Default::default();
        encode_reg(Reg(257), &mut operands);
        operands.push(mode);
        encode_reg(Reg(0), &mut operands);
        encode_reg(Reg(1), &mut operands);
        if mode != 1 {
            encode_reg(Reg(2), &mut operands);
        }
        let reduction = Instruction::TensorExtended {
            sub_op: T::ReduceFromArgs.to_byte(),
            operands,
        };
        let prefix = Instruction::LoadI {
            dst: Reg(3),
            value: 8192,
        };
        let mut module = scalar_module(
            &[TypeId::INT; 3],
            TypeId::UNIT,
            &[prefix.clone(), reduction.clone(), Instruction::RetV],
        );
        module.functions[0].register_count = 258;
        let mut pc = 0;
        assert_eq!(
            bytecode::decode_instruction(&module.bytecode, &mut pc).unwrap(),
            prefix
        );
        assert!(pc > 1);
        if mode <= 2 {
            let mut end = pc;
            assert_eq!(
                bytecode::decode_instruction(&module.bytecode, &mut end).unwrap(),
                reduction
            );
            assert_eq!(
                bytecode::decode_instruction(&module.bytecode, &mut end).unwrap(),
                Instruction::RetV
            );
            assert_eq!(end, module.bytecode.len());
        }
        module.bytecode.insert(0, 0);
        module.functions[0].bytecode_offset = 1;
        (module, pc)
    };
    let reject = |module: &VbcModule, pc: usize| {
        let error = reject_image(&owner, GpuTarget::Cuda, module);
        let site = format!("GPU function 'scalar_probe' at pc {pc} (byte offset)");
        assert!(error.contains(&site) && error.contains("(0xFC)"), "{error}");
        error
    };
    const HEADER: &str = "TENSOR_EXTENDED sub_op=0x16 TENSOR_REDUCE_ARGS";
    for (mode, expected) in [(0, "axis(r2)"), (1, "all"), (2, "keepdim(r2)")] {
        let (module, pc) = image(mode);
        let error = reject(&module, pc);
        assert!(
            error.contains(&format!(
                "{HEADER} mode={expected} dst=r257 storage=r0 operation=r1"
            )),
            "{error}"
        );
        assert!(!error.contains("decode error"), "{error}");
    }
    let (mut invalid, pc) = image(3);
    let error = reject(&invalid, pc);
    assert!(
        error.contains(HEADER) && error.contains("unknown tensor reduction mode"),
        "{error}"
    );
    assert!(
        error.contains("decode error") && !error.contains("mode="),
        "{error}"
    );
    // The next byte is still in the module but outside this function.
    invalid.functions[0].bytecode_length = (pc + 1) as u32;
    let error = reject(&invalid, pc);
    assert!(
        error.contains("TENSOR_EXTENDED missing sub_op") && !error.contains(HEADER),
        "{error}"
    );

    let scalar = Instruction::TensorExtended {
        sub_op: T::GetElementFromArgs.to_byte(),
        operands: [1, 0, 1].into(),
    };
    reject_instruction(
        &owner,
        GpuTarget::Cuda,
        &[TypeId::INT; 2],
        scalar,
        &["TENSOR_EXTENDED sub_op=0x1A TENSOR_GET_ELEMENT_ARGS"],
    );
    let (mut host, _) = image(1);
    host.functions[0].is_gpu_only = false;
    append_add(&mut host, "other_gpu", 17);
    let mut lower = VbcToMlirGpuLowering::new(owner.context(), GpuLoweringConfig::default());
    assert!(lower.lower_module(&host).unwrap().as_operation().verify());
    assert_eq!(lower.stats().functions_lowered, 1);
}

#[cfg(feature = "aot")]
#[test]
fn bitwise_registers_execute_with_wrapping_shift_counts_in_optimized_llvm() {
    use BitwiseOp as Bit;
    use verum_codegen::mlir::aot::{AotCompiler, AotConfig};
    use verum_llvm::{
        OptimizationLevel, context::Context, memory_buffer::MemoryBuffer, module::Module,
    };

    let owner = MlirContext::new().unwrap();
    let dir = tempfile::tempdir().unwrap();
    let compiler = AotCompiler::new(&owner, AotConfig::new().with_optimization_level(3));
    let path = dir.path().join("bitwise.bc");
    for op in [
        Bit::And,
        Bit::Or,
        Bit::Xor,
        Bit::Not,
        Bit::Shl,
        Bit::Shr,
        Bit::Ushr,
    ] {
        let (a, dst) = (Reg(0), Reg(1));
        let b = if op == Bit::Not { Reg(127) } else { dst };
        let code = [
            Instruction::Bitwise { op, dst, a, b },
            Instruction::Ret { value: dst },
        ];
        let image = scalar_module(&[TypeId::INT; 2], TypeId::INT, &code);
        assert_eq!(
            bytecode::decode_instruction(&image.bytecode, &mut 0).unwrap(),
            code[0]
        );
        let mut cg = MlirCodegen::new(&owner, MlirConfig::default()).unwrap();
        cg.lower_vbc_module(&image, GpuTarget::Cuda).unwrap();
        cg.validate_gpu_partition(GpuTarget::Cuda).unwrap();
        cg.optimize().unwrap();
        compiler
            .compile_to_bitcode(cg.module().unwrap(), &path)
            .unwrap();
        let buffer = MemoryBuffer::create_from_file(&path).unwrap();
        let llvm = Context::create();
        let ir = Module::parse_bitcode_from_buffer(&buffer, &llvm).unwrap();
        ir.verify().unwrap();
        let probe = ir.get_function("scalar_probe").unwrap();
        let int = llvm.i64_type();
        assert_eq!(
            probe.get_type(),
            int.fn_type(&[int.into(), int.into()], false)
        );
        assert_eq!(probe.get_call_conventions(), 0);
        let engine = ir
            .create_jit_execution_engine(OptimizationLevel::None)
            .unwrap();
        // SAFETY: The verified function has the exact integer ABI and C convention checked above.
        let function =
            unsafe { engine.get_function::<unsafe extern "C" fn(i64, i64) -> i64>("scalar_probe") }
                .unwrap();
        for x in [i64::MIN, -37, 0, 73, i64::MAX] {
            for y in [i64::MIN, -65, -1, 0, 1, 62, 63, 64, 65, i64::MAX] {
                let expected = match op {
                    Bit::And => x & y,
                    Bit::Or => x | y,
                    Bit::Xor => x ^ y,
                    Bit::Not => !x,
                    Bit::Shl => x.wrapping_shl(y as u32),
                    Bit::Shr => x.wrapping_shr(y as u32),
                    Bit::Ushr => (x as u64).wrapping_shr(y as u32) as i64,
                };
                // SAFETY: The checked function, engine and context are live for the call.
                assert_eq!(unsafe { function.call(x, y) }, expected, "{op:?} {x} {y}");
            }
        }
    }
}

#[test]
fn bitwise_requires_defined_integer_operands_before_emission() {
    let owner = MlirContext::new().unwrap();
    for (op, types, reason) in [
        (BitwiseOp::Not, &[TypeId::FLOAT][..], "requires an Int"),
        (
            BitwiseOp::Shr,
            &[TypeId::INT, TypeId::FLOAT],
            "requires an Int",
        ),
        (BitwiseOp::Or, &[TypeId::INT], "undefined register r1"),
    ] {
        reject_instruction(
            &owner,
            GpuTarget::Cuda,
            types,
            Instruction::Bitwise {
                op,
                dst: Reg(0),
                a: Reg(0),
                b: Reg(1),
            },
            &[reason],
        );
    }
}

#[test]
fn binary_operand_mismatches_fail_before_module_publication() {
    let owner = MlirContext::new().unwrap();
    let (a, b) = (Reg(0), Reg(1));
    let generic = |op| Instruction::BinaryI { op, dst: a, a, b };
    let explicit = Instruction::BinaryF {
        op: BinaryFloatOp::Sub,
        dst: a,
        a,
        b,
    };
    let reject = |types: &[TypeId], op, reason: &str| {
        reject_instruction(&owner, GpuTarget::Cuda, types, op, &[reason]);
    };
    for types in [[TypeId::FLOAT, TypeId::INT], [TypeId::INT, TypeId::FLOAT]] {
        for op in [generic(BinaryIntOp::Sub), explicit.clone()] {
            reject(&types, op, "matching scalar types");
        }
    }
    reject(
        &[TypeId::INT; 2],
        explicit,
        "BinaryF requires two Float operands",
    );
    reject(
        &[TypeId::FLOAT],
        generic(BinaryIntOp::Add),
        "undefined register r1",
    );
    for op in [
        BinaryIntOp::Div,
        BinaryIntOp::Mod,
        BinaryIntOp::Pow,
        BinaryIntOp::UDiv,
        BinaryIntOp::UMod,
    ] {
        reject(
            &[TypeId::FLOAT; 2],
            generic(op),
            "unsupported BinaryI operation on Float",
        );
    }
}

#[test]
fn gpu_alloc_needs_a_bound_device_and_a_byte_extent() {
    let owner = MlirContext::new().unwrap();
    let alloc = |size, device| Instruction::GpuAlloc {
        dst: Reg(4),
        size: Reg(size),
        device: Reg(device),
    };
    let params = &[TypeId::INT, TypeId::INT, TypeId::FLOAT];
    for &target in GpuTarget::ALL {
        reject_instruction(
            &owner,
            target,
            params,
            alloc(0, 1),
            &["GpuAlloc", "device r1", "byte count r0", target.as_str()],
        );
    }
    for (op, reason) in [
        (alloc(0, 3), "undefined register r3"),
        (alloc(0, 2), "device ID requires an Int"),
        (alloc(2, 1), "byte count requires an Int"),
        (alloc(3, 1), "undefined register r3"),
        (alloc(0, 8), "outside register frame"),
    ] {
        reject_instruction(&owner, GpuTarget::Cuda, params, op, &[reason]);
    }
}

#[test]
fn copy_direction_does_not_grant_memory_space_or_extent() {
    let owner = MlirContext::new().unwrap();
    let params = &[TypeId::INT; 2];
    let copy = |direction| Instruction::GpuMemcpy {
        dst: Reg(0),
        src: Reg(1),
        direction,
    };
    for (direction, route, src, dst) in [
        (0, "H2D", "host source r1", "device destination r0"),
        (1, "D2H", "device source r1", "host destination r0"),
        (2, "D2D", "device source r1", "device destination r0"),
    ] {
        reject_instruction(
            &owner,
            GpuTarget::Cuda,
            params,
            copy(direction),
            &[route, src, dst, "buffer extents"],
        );
    }
    for direction in [3, 255] {
        reject_instruction(
            &owner,
            GpuTarget::Cuda,
            params,
            copy(direction),
            &["invalid direction"],
        );
    }
    for (dst, src) in [(0, 2), (2, 1)] {
        reject_instruction(
            &owner,
            GpuTarget::Cuda,
            params,
            Instruction::GpuMemcpy {
                dst: Reg(dst),
                src: Reg(src),
                direction: 0,
            },
            &["undefined register r2"],
        );
    }
}

#[test]
fn attention_checks_optional_mask_scale_and_causal_policy_before_emission() {
    let owner = MlirContext::new().unwrap();
    let params = &[
        TypeId::FLOAT,
        TypeId::FLOAT,
        TypeId::FLOAT,
        TypeId::FLOAT,
        TypeId::FLOAT,
        TypeId::INT,
    ];
    let attention = |mask, scale, causal| Instruction::TensorFlashAttention {
        dst: Reg(7),
        q: Reg(0),
        k: Reg(1),
        v: Reg(2),
        mask,
        scale: Reg(scale),
        causal,
    };
    for (mask, label) in [(None, "mask=none"), (Some(Reg(4)), "mask=r4")] {
        for (causal, policy) in [(false, "causal=false"), (true, "causal=true")] {
            reject_instruction(
                &owner,
                GpuTarget::Cuda,
                params,
                attention(mask, 3, causal),
                &[
                    "TensorFlashAttention",
                    label,
                    policy,
                    "shape-checked tensors",
                ],
            );
        }
    }
    for (op, reason) in [
        (attention(Some(Reg(6)), 3, true), "undefined register r6"),
        (attention(None, 6, true), "undefined register r6"),
        (attention(None, 5, false), "scale requires a Float"),
    ] {
        reject_instruction(&owner, GpuTarget::Cuda, params, op, &[reason]);
    }
}

#[test]
fn gpu_sync_is_not_a_token_and_extended_stream_ops_stay_unsupported() {
    let owner = MlirContext::new().unwrap();
    reject_instruction(
        &owner,
        GpuTarget::Cuda,
        &[TypeId::INT],
        Instruction::GpuSync { stream: Reg(0) },
        &["GpuSync", "async token"],
    );
    for (sub_op, operands) in [
        (GpuSubOpcode::Free, vec![0, 1]),
        (GpuSubOpcode::MemcpyAsync, vec![0, 1, 2, 3, 4]),
    ] {
        let op = Instruction::GpuExtended {
            sub_op: sub_op as u8,
            operands,
        };
        reject_instruction(
            &owner,
            GpuTarget::Cuda,
            &[TypeId::INT; 5],
            op,
            &["GpuExtended sub_op="],
        );
    }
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
            scalar_module(
                &[],
                TypeId::FLOAT,
                &[
                    Instruction::UnaryF {
                        op: UnaryFloatOp::Floor,
                        dst: Reg(0),
                        src: Reg(1),
                    },
                    Instruction::Ret { value: Reg(0) },
                ],
            ),
            "undefined register r1",
        ),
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

fn device_context() -> MlirContext {
    use verum_mlir::{dialect::DialectRegistry, utility::register_all_dialects};
    let owner = MlirContext::new().unwrap();
    let registry = DialectRegistry::new();
    register_all_dialects(&registry);
    owner.context().append_dialect_registry(&registry);
    owner
}

#[test]
fn gpu_object_views_preserve_binary_bytes_and_select_by_full_target() {
    use verum_mlir::ir::{
        Attribute, Module,
        attribute::{GpuObjectAttribute, GpuObjectFormat},
    };
    let owner = device_context();
    let ctx = owner.context();
    // Deliberately short, non-executable fixtures test exactly the byte
    // transport, including invalid UTF-8, a leading NUL and a trailing NUL.
    let input = Module::parse(
        ctx,
        r#"
        module {
          gpu.binary @parallel [
            #gpu.object<#nvvm.target<chip = "sm_80">, assembly = "intermediate">,
            #gpu.object<#nvvm.target<chip = "sm_90">, bin = "\00\FF\80\00">,
            #gpu.object<#nvvm.target<chip = "sm_80">, "A\00B">,
            #gpu.object<#rocdl.target, offload = "bitcode">
          ]
        }"#,
    )
    .unwrap();
    assert!(input.as_operation().verify());
    let targets = gpu_binaries(&input, GpuTarget::Cuda).unwrap();
    assert_eq!(targets.len(), 1);
    let entry = &targets[0];
    assert_eq!(entry.symbol, "parallel");
    assert_eq!(entry.objects().len(), 3);
    assert_eq!(entry.objects()[0].format(), Some(GpuObjectFormat::Assembly));
    let sm90 = Attribute::parse(ctx, r#"#nvvm.target<chip = "sm_90">"#).unwrap();
    let sm80 = Attribute::parse(ctx, r#"#nvvm.target<chip = "sm_80">"#).unwrap();
    let sm70 = Attribute::parse(ctx, r#"#nvvm.target<chip = "sm_70">"#).unwrap();
    let result = entry.device_object(sm90).unwrap();
    assert_eq!(result.format(), Some(GpuObjectFormat::Binary));
    assert_eq!(result.target(), sm90);
    assert_eq!(result.bytes(), &[0, 255, 128, 0]);
    let result = entry.device_object(sm80).unwrap();
    assert_eq!(result.format(), Some(GpuObjectFormat::Fatbin));
    assert_eq!(result.bytes(), b"A\0B");
    assert!(entry.device_object(sm70).is_err());
    let rocm = gpu_binaries(&input, GpuTarget::Rocm).unwrap();
    assert_eq!(rocm[0].objects().len(), 1);
    let intermediate = rocm[0].objects()[0];
    assert_eq!(intermediate.format(), Some(GpuObjectFormat::Offload));
    assert!(rocm[0].device_object(intermediate.target()).is_err());
    assert!(GpuObjectAttribute::try_from(Attribute::unit(ctx)).is_err());
    for target in [GpuTarget::Vulkan, GpuTarget::Metal] {
        let message = gpu_binaries(&input, target).unwrap_err().to_string();
        assert!(
            message.contains("parallel") && message.contains(target.as_str()),
            "{message}"
        );
    }
    // The immutable attribute belongs to the context, not to its operation.
    drop(input);
    assert_eq!(result.bytes(), b"A\0B");
}

#[test]
fn gpu_object_selection_rejects_ambiguous_and_partially_matched_tables() {
    use verum_mlir::ir::Module;
    let owner = device_context();
    let ctx = owner.context();
    let input = Module::parse(
        ctx,
        r#"
        module {
          gpu.binary @ambiguous [
            #gpu.object<#nvvm.target, bin = "first">,
            #gpu.object<#nvvm.target, bin = "second">
          ]
        }"#,
    )
    .unwrap();
    let table = gpu_binaries(&input, GpuTarget::Cuda).unwrap();
    let error = table[0]
        .device_object(table[0].objects()[0].target())
        .unwrap_err()
        .to_string();
    assert!(
        error.contains("Ambiguous") && error.contains("@ambiguous"),
        "{error}"
    );
    let partial = Module::parse(
        ctx,
        r#"
        module {
          gpu.binary @first [#gpu.object<#nvvm.target, "cuda">]
          gpu.binary @second [#gpu.object<#rocdl.target, "rocm">]
        }"#,
    )
    .unwrap();
    let error = gpu_binaries(&partial, GpuTarget::Cuda)
        .unwrap_err()
        .to_string();
    assert!(
        error.contains("@second") && error.contains("cuda"),
        "{error}"
    );
    // The object attribute can represent an empty byte string even though
    // there is nothing there for a device loader to consume.
    let empty = Module::parse(
        ctx,
        r#"module { gpu.binary @empty [#gpu.object<#nvvm.target, bin = "">] }"#,
    )
    .unwrap();
    let error = gpu_binaries(&empty, GpuTarget::Cuda)
        .unwrap_err()
        .to_string();
    assert!(
        error.contains("@empty[0]") && error.contains("payload"),
        "{error}"
    );
}

#[test]
fn unrelated_binary_and_helper_only_module_cannot_pass_as_kernel_output() {
    use verum_codegen::mlir::{GpuPassConfig, GpuPassPipeline};
    use verum_mlir::ir::Module;
    let owner = device_context();
    let ctx = owner.context();
    let pass = GpuPassPipeline::new(ctx, GpuPassConfig::cuda().with_optimization_level(0));
    for (source, expected) in [
        (
            r#"module { gpu.binary @stale [#gpu.object<#nvvm.target, "unrelated">] }"#,
            "Pre-existing gpu.binary",
        ),
        (
            r#"module { gpu.module @empty { gpu.func @helper() { gpu.return } } }"#,
            "No defined gpu.func kernel",
        ),
    ] {
        let mut module = Module::parse(ctx, source).unwrap();
        let error = pass.run(&mut module).unwrap_err().to_string();
        assert!(error.contains(expected), "{error}");
    }
}

#[test]
fn mlir_serializes_a_real_outlined_kernel_to_ptx_without_a_cuda_driver() {
    use verum_mlir::{
        ir::{Module, attribute::GpuObjectFormat},
        pass::{PassManager, conversion},
        utility::{parse_pass_pipeline, register_all_passes},
    };
    verum_codegen::llvm::target_triple::initialize_targets();
    register_all_passes();
    let owner = device_context();
    let ctx = owner.context();
    let mut module = Module::parse(
        ctx,
        r#"
        module {
          gpu.module @device [#nvvm.target<chip = "sm_80">] {
            gpu.func @verum_kernel() kernel {
              gpu.return
            }
          }
        }"#,
    )
    .unwrap();
    let lower = PassManager::new(ctx);
    lower
        .nested_under("gpu.module")
        .add_pass(conversion::create_gpu_ops_to_nvvm_ops());
    lower.run(&mut module).unwrap();
    assert!(module.as_operation().verify());
    let serialize = PassManager::new(ctx);
    parse_pass_pipeline(
        serialize.as_operation_pass_manager(),
        "builtin.module(gpu-module-to-binary{format=assembly})",
    )
    .unwrap();
    serialize.run(&mut module).unwrap();
    assert!(module.as_operation().verify());
    let binaries = gpu_binaries(&module, GpuTarget::Cuda).unwrap();
    assert_eq!(binaries.len(), 1);
    let binary = &binaries[0];
    assert_eq!(binary.symbol, "device");
    assert_eq!(binary.objects().len(), 1);
    let object = binary.objects()[0];
    assert_eq!(object.format(), Some(GpuObjectFormat::Assembly));
    let ptx = std::str::from_utf8(object.bytes()).unwrap();
    assert!(
        ptx.contains(".target sm_80") && ptx.contains(".entry verum_kernel("),
        "{ptx}"
    );
    assert!(binary.device_object(object.target()).is_err());
}
