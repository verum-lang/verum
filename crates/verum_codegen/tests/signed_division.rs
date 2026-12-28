//! Signed VBC division wraps MIN / -1. LLVM forbids even MIN % -1.
use std::sync::Arc;
use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering, target_settings::TargetSettings};
use verum_llvm::{
    OptimizationLevel,
    context::Context,
    module::Linkage,
    passes::PassBuilderOptions,
    values::{BasicValue, InstructionOpcode},
};
use verum_vbc::{
    bytecode::{decode_instructions, encode_instruction},
    deserialize::deserialize_module,
    instruction::{BinaryIntOp as Op, Instruction, Reg},
    interpreter::Interpreter,
    module::{Constant, FunctionDescriptor, FunctionId, ParamDescriptor, VbcModule},
    serialize::serialize_module,
    types::{TypeId, TypeRef},
    validate::validate_module,
};

fn probe(op: Op, ty: TypeId, dynamic: bool, partition: bool) -> VbcModule {
    let mut module = VbcModule::new("signed_division".into());
    let mut function = FunctionDescriptor::new(module.intern_string("probe"));
    function.is_gpu_only = partition;
    function.register_count = 2;
    function.return_type = TypeRef::Concrete(ty);
    if dynamic {
        for _ in 0..2 {
            function.params.push(ParamDescriptor {
                type_ref: TypeRef::Concrete(ty),
                ..Default::default()
            });
        }
    } else {
        let min = if ty == TypeId::I128 {
            i128::MIN
        } else {
            i128::from(i64::MIN)
        };
        for (index, n) in [min, -1].into_iter().enumerate() {
            module.constants.push(if ty == TypeId::I128 {
                Constant::Int128 {
                    raw: n as u128,
                    signed: true,
                }
            } else {
                Constant::Int(n as i64)
            });
            encode_instruction(
                &Instruction::LoadK {
                    dst: Reg(index as u16),
                    const_id: index as u32,
                },
                &mut module.bytecode,
            );
        }
        module.header.constant_pool_count = 2;
    }
    for instruction in [
        Instruction::BinaryI {
            op,
            a: Reg(0),
            b: Reg(1),
            dst: Reg(1),
        },
        Instruction::Ret { value: Reg(1) },
    ] {
        encode_instruction(&instruction, &mut module.bytecode);
    }
    function.bytecode_length = module.bytecode.len() as u32;
    module.add_function(function);
    module.header.function_table_count = 1;
    let mut wire = deserialize_module(&serialize_module(&module).unwrap()).unwrap();
    validate_module(&wire).unwrap();
    wire.functions[0].instructions = Some(decode_instructions(&wire.bytecode).unwrap());
    wire
}

#[test]
fn native_dynamic_signed_operations_guard_the_divisor_before_dividing() {
    for ty in [TypeId::INT, TypeId::I128] {
        for (op, code) in [
            (Op::Div, InstructionOpcode::SDiv),
            (Op::Mod, InstructionOpcode::SRem),
        ] {
            let image = probe(op, ty, true, false);
            let context = Context::create();
            let config = LoweringConfig::debug("division").with_debug_info(false);
            let mut lowering = VbcToLlvmLowering::new(&context, config);
            lowering.lower_module(&image).unwrap();
            lowering.module().verify().unwrap();
            let function = lowering.module().get_function("probe").unwrap();
            let inst = function
                .get_basic_blocks()
                .into_iter()
                .flat_map(|b| b.get_instructions())
                .find(|i| i.get_opcode() == code)
                .expect("real signed arithmetic");
            let divisor = inst.get_operand(1).unwrap().value().unwrap();
            assert_eq!(
                divisor.into_int_value().get_type().get_bit_width(),
                if ty == TypeId::I128 { 128 } else { 64 }
            );
            let select = divisor.as_instruction_value().expect("protected operand");
            assert_eq!(select.get_opcode(), InstructionOpcode::Select);
            let safe = select
                .get_operand(1)
                .unwrap()
                .value()
                .unwrap()
                .into_int_value();
            assert_eq!(safe, safe.get_type().const_int(1, false));
        }
    }
}

#[test]
fn folded_signed_overflow_matches_vm_after_native_optimization() {
    let settings = TargetSettings::resolve(None, None, None).unwrap();
    let machine = settings.machine().unwrap();
    for ty in [TypeId::INT, TypeId::I128] {
        for op in [Op::Div, Op::Mod] {
            let image = probe(op, ty, false, false);
            let interpreted = Interpreter::new(Arc::new(image.clone()))
                .execute_function(FunctionId(0))
                .unwrap();
            let context = Context::create();
            let config = LoweringConfig::debug("division").with_debug_info(false);
            let mut lowering = VbcToLlvmLowering::new(&context, config);
            lowering.lower_module(&image).unwrap();
            let native = lowering.into_module();
            native.verify().unwrap();
            // Keep the actual function and let LLVM remove its unreachable
            // zero trap and unrelated runtime before host execution.
            for function in native.get_functions() {
                if function.count_basic_blocks() > 0 {
                    function.set_linkage(if function.get_name().to_bytes() == b"probe" {
                        Linkage::External
                    } else {
                        Linkage::Internal
                    });
                }
            }
            native
                .run_passes(
                    "globaldce,default<O2>",
                    &machine,
                    PassBuilderOptions::create(),
                )
                .unwrap();
            native.verify().unwrap();
            let f = native.get_function("probe").unwrap();
            assert_eq!(f.get_call_conventions(), 0);
            let wide = ty == TypeId::I128;
            let int = if wide {
                context.i128_type()
            } else {
                context.i64_type()
            };
            assert_eq!(f.get_type(), int.fn_type(&[], false));
            let engine = native
                .create_jit_execution_engine(OptimizationLevel::None)
                .unwrap();
            if wide {
                let expected = if op == Op::Div { i128::MIN } else { 0 };
                assert_eq!(interpreted.as_i128_raw() as i128, expected);
                // SAFETY: Checked the host C ABI above. The JIT remains live.
                let actual = unsafe {
                    engine
                        .get_function::<unsafe extern "C" fn() -> i128>("probe")
                        .unwrap()
                        .call()
                };
                assert_eq!(actual, expected);
            } else {
                let expected = if op == Op::Div { i64::MIN } else { 0 };
                assert_eq!(interpreted.try_as_i64(), Some(expected));
                // SAFETY: Checked the host C ABI above. The JIT remains live.
                let actual = unsafe {
                    engine
                        .get_function::<unsafe extern "C" fn() -> i64>("probe")
                        .unwrap()
                        .call()
                };
                assert_eq!(actual, expected);
            }
        }
    }
}

#[cfg(feature = "aot")]
#[path = "support/native_symbols.rs"]
mod native_symbols;

#[cfg(feature = "aot")]
#[test]
fn mlir_signed_edges_execute_without_new_runtime_imports() {
    use verum_codegen::mlir::{
        GpuTarget, MlirCodegen, MlirConfig, MlirContext,
        aot::{AotCompiler, AotConfig},
    };
    use verum_llvm::{memory_buffer::MemoryBuffer, module::Module};

    let owner = MlirContext::new().unwrap();
    let dir = tempfile::tempdir().unwrap();
    for op in [Op::Div, Op::Mod, Op::UDiv, Op::UMod] {
        let image = probe(op, TypeId::INT, true, true);
        let mut cg = MlirCodegen::new(&owner, MlirConfig::default()).unwrap();
        cg.lower_vbc_module(&image, GpuTarget::Cuda).unwrap();
        cg.validate_gpu_partition(GpuTarget::Cuda).unwrap();
        cg.optimize().unwrap();
        let module = cg.module().unwrap();
        let compiler = AotCompiler::new(&owner, AotConfig::new().with_optimization_level(3));
        let file = dir.path().join("division.bc");
        compiler.compile_to_bitcode(module, &file).unwrap();
        let buffer = MemoryBuffer::create_from_file(&file).unwrap();
        let context = Context::create();
        let ir = Module::parse_bitcode_from_buffer(&buffer, &context).unwrap();
        ir.verify().unwrap();
        let f = ir.get_function("probe").unwrap();
        let int = context.i64_type();
        assert_eq!(f.get_type(), int.fn_type(&[int.into(), int.into()], false));
        assert_eq!(f.get_call_conventions(), 0);
        // Specialize the actual translated program before host execution. A
        // zero input must leave a trap and no path returning a numeric value.
        let zero = ir.clone();
        let specialized = zero.get_function("probe").unwrap();
        specialized
            .get_nth_param(1)
            .unwrap()
            .into_int_value()
            .replace_all_uses_with(int.const_zero());
        let machine = TargetSettings::resolve(None, None, None)
            .unwrap()
            .machine()
            .unwrap();
        zero.run_passes("default<O2>", &machine, PassBuilderOptions::create())
            .unwrap();
        zero.verify().unwrap();
        let specialized = zero.get_function("probe").unwrap();
        assert_eq!(specialized.count_basic_blocks(), 1);
        let block = specialized.get_first_basic_block().unwrap();
        let trap = zero.get_function("llvm.trap").unwrap();
        assert!(
            block
                .get_instructions()
                .filter_map(|op| verum_llvm::values::CallSiteValue::try_from(op).ok())
                .any(|call| call.get_called_fn_value() == Some(trap))
        );
        assert!(block.get_instructions().all(|i| !matches!(
            i.get_opcode(),
            InstructionOpcode::SDiv
                | InstructionOpcode::SRem
                | InstructionOpcode::UDiv
                | InstructionOpcode::URem
                | InstructionOpcode::Return
        )));
        assert_eq!(
            block.get_terminator().unwrap().get_opcode(),
            InstructionOpcode::Unreachable
        );
        let engine = ir
            .create_jit_execution_engine(OptimizationLevel::None)
            .unwrap();
        // SAFETY: Verified the translated function has this host C ABI.
        let run = unsafe { engine.get_function::<unsafe extern "C" fn(i64, i64) -> i64>("probe") }
            .unwrap();
        for a in [i64::MIN, i64::MIN + 1, -7, -1, 0, 1, 7, i64::MAX] {
            for b in [i64::MIN, -3, -1, 1, 3, i64::MAX] {
                let expected = match op {
                    Op::Div => a.wrapping_div(b),
                    Op::Mod => a.wrapping_rem(b),
                    Op::UDiv => (a as u64 / b as u64) as i64,
                    Op::UMod => (a as u64 % b as u64) as i64,
                    _ => unreachable!(),
                };
                // SAFETY: Only nonzero divisors and a live engine.
                assert_eq!(unsafe { run.call(a, b) }, expected, "{op:?} {a} {b}");
            }
        }
        for triple in ["x86_64-unknown-linux-gnu", "aarch64-unknown-linux-gnu"] {
            let config = AotConfig::new()
                .with_target_triple(triple)
                .with_optimization_level(3);
            let object = dir.path().join("division.o");
            AotCompiler::new(&owner, config)
                .compile_to_object(module, &object)
                .unwrap();
            let bytes = MemoryBuffer::create_from_file(&object).unwrap();
            let native = bytes.create_object_file().unwrap();
            let imports = native_symbols::checked_imports(&native, &["probe"]);
            assert!(imports.is_empty(), "{op:?} {triple} {imports:?}");
        }
    }
}
