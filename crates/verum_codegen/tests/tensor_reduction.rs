#[allow(dead_code)]
#[path = "../../verum_vbc/tests/fixtures/joined_task.rs"]
mod joined_task;
#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

use verum_codegen::llvm::verum_llvm::context::Context;
use verum_vbc::VbcModule;

fn image(body: &str) -> VbcModule {
    joined_task::module_from_units("math/tensor.vr TensorStorage ReduceOp", "math/tensor.vr", body, &[])
}

fn wire(module: &VbcModule) -> VbcModule {
    verum_vbc::deserialize::deserialize_module_validated(&verum_vbc::serialize::serialize_module(module).unwrap())
        .unwrap()
}

#[test]
fn reduction_shapes_values_and_types_survive_the_wire() {
    let module = image(include_str!("fixtures/tensor_reduction.vr"));
    joined_task::check_both_images(module.clone(), "core.math.tensor.main", 73);
    #[cfg(target_os = "macos")]
    source_image::run_module(wire(&module), |_| {});
}

#[test]
fn borrowed_tensor_scalar_reads_survive_forwarding_from_a_rebound_record() {
    let module = image(
        r#"
        type Packet is { count: Int, storage: TensorStorage };
        type Envelope is { data: Packet, marker: Int };
        fn filled_pair(n: Float) -> Envelope {
            let storage: TensorStorage = @vbc(TENSOR_FILL, 2, n, 1);
            Envelope { data: Packet { count: 2, storage }, marker: 17 }
        }
        fn read_cell(x: &Envelope, index: Int) -> Float {
            @vbc(TENSOR_GET_SCALAR, x.data.storage, index)
        }
        fn pair_sum(x: &Envelope) -> Float {
            let mut total: Float = 0.0;
            for i in 0..x.data.count {
                total += read_cell(x, i);
            }
            total
        }
        fn replace_pair(x: &mut Envelope) -> Float {
            let before = pair_sum(x);
            *x = filled_pair(4.25);
            before + pair_sum(x)
        }
        fn main() -> Int {
            let fixed = filled_pair(-3.0);
            let mut changed = filled_pair(1.25);
            assert(read_cell(&fixed, 0) == -3.0);
            assert(replace_pair(&mut changed) == 11.0);
            assert(read_cell(&changed, 1) == 4.25 && changed.marker == 17);
            assert(read_cell(&fixed, 1) == -3.0);
            73
        }"#,
    );
    joined_task::check_both_images(module.clone(), "core.math.tensor.main", 73);
    #[cfg(target_os = "macos")]
    source_image::run_module(wire(&module), |_| {});
}

#[test]
fn invalid_operations_axes_dtypes_and_empty_extrema_are_rejected() {
    let invalid = "cannot reduce this tensor axis or element type";
    for (expression, expected) in [
        ("@vbc(TENSOR_REDUCE, x, 0, 1)", invalid),
        ("@vbc(TENSOR_REDUCE_KEEPDIM, x, 0, 8)", invalid),
        ("@vbc(TENSOR_REDUCE, mask, 0, 0)", invalid),
        ("@vbc(TENSOR_REDUCE, empty, 2, 0)", invalid),
        ("@vbc(TENSOR_REDUCE_ALL, empty, 3)", invalid),
        ("@vbc(TENSOR_REDUCE, x, 11, 0)", "invalid tensor operation code"),
        ("@vbc(TENSOR_REDUCE_ALL, x, 257)", "invalid tensor operation code"),
    ] {
        let module = image(&format!(
            r#"
            fn zero_rows(shape: &[USize]) -> TensorStorage {{ @vbc(TENSOR_FILL, shape, 1.0, 1) }}
            fn main() -> Int {{
                let x: TensorStorage = @vbc(TENSOR_FILL, 2, 1.0, 1);
                let empty = zero_rows(&[0]);
                let mask: TensorStorage = @vbc(TENSOR_CMP, x, x, 0);
                let reduced: TensorStorage = {expression};
                @vbc(TENSOR_STORAGE_RANK, reduced)
            }}"#
        ));
        let loaded = wire(&module);
        for candidate in [module, loaded.clone()] {
            let entry = candidate.find_function_by_name("core.math.tensor.main").unwrap();
            let mut vm = verum_vbc::interpreter::Interpreter::try_new_validated(candidate.into()).unwrap();
            vm.run_global_ctors().unwrap();
            let error = vm.execute_function(entry).unwrap_err().to_string();
            assert!(error.contains(expected), "{expression}: {error}");
        }
        #[cfg(target_os = "macos")]
        {
            let run = source_image::execute_module(loaded, |_| {});
            let message = verum_common::Text::from_utf8_lossy(&run.stderr);
            assert!(!run.status.success() && message.contains(expected), "{expression}: {message}");
        }
    }
}

#[test]
fn exponential_reduction_checks_the_target_abi() {
    use verum_codegen::llvm::{
        tensor_ir::TensorIR,
        verum_llvm::{targets::TargetTriple, values::AnyValue},
    };
    let context = Context::create();
    for (triple, allowed) in [("x86_64-unknown-linux-gnu", false), ("aarch64-apple-darwin", true)] {
        let module = context.create_module("reduction");
        module.set_triple(&TargetTriple::create(triple));
        TensorIR::new(&context).emit_tensor_functions(&module).unwrap();
        module.verify().unwrap();
        let kernel = module.get_function("__verum_tensor_reduction").unwrap();
        let ir = kernel.print_to_string().to_string();
        assert_eq!(ir.contains("@llvm.exp.f64"), allowed);
        assert_eq!(ir.contains("@llvm.log.f64"), allowed);
        assert_eq!(ir.contains("unsupported_log_sum_exp"), !allowed);
    }
}

#[test]
fn native_reduction_refuses_a_damaged_envelope_before_reading_registers() {
    use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering};
    use verum_vbc::{Instruction, instruction::TensorSubOpcode};
    let source = image(
        r#"
        fn main() -> Int {
            let x: TensorStorage = @vbc(TENSOR_FILL, 2, 1.0, 1);
            let reduced: TensorStorage = @vbc(TENSOR_REDUCE_ALL, x, 0);
            @vbc(TENSOR_STORAGE_RANK, reduced)
        }"#,
    );
    for (bad, expected) in [
        (&[][..], "missing tensor reduction register"),
        (&[0x80, 1, 1, 2, 3], "invalid tensor reduction register"),
        (&[0x80, 128, 3, 2, 3], "unknown tensor reduction mode"),
        (&[1, 0, 2, 3], "missing tensor reduction register"),
        (&[1, 1, 2, 3, 4], "unexpected trailing tensor reduction operands"),
    ] {
        let mut module = source_image::specialize(wire(&source));
        let entry = module.find_function_by_name("core.math.tensor.main").unwrap();
        let body = module.get_function_mut(entry).unwrap().instructions.as_mut().unwrap();
        let payload = body
            .iter_mut()
            .find_map(|inst| match inst {
                Instruction::TensorExtended { sub_op, operands }
                    if *sub_op == TensorSubOpcode::ReduceFromArgs as u8 =>
                {
                    Some(operands)
                }
                _ => None,
            })
            .unwrap();
        payload.clear();
        payload.extend_from_slice(bad);
        let context = Context::create();
        let mut lowering =
            VbcToLlvmLowering::new(&context, LoweringConfig::debug("malformed_reduction").with_debug_info(false));
        let error = lowering.lower_module(&module).expect_err("bad tensor reduction envelope");
        assert!(error.to_string().contains(expected), "{error}");
    }
}

#[cfg(target_os = "macos")]
#[test]
fn native_axis_uses_the_owned_descriptor_strides_and_checks_the_last_lane() {
    use verum_codegen::llvm::verum_llvm::{AddressSpace, values::InstructionOpcode};
    let body = r#"
        fn input(shape: &[USize]) -> TensorStorage {
            let base: TensorStorage = @vbc(TENSOR_FILL, shape, 1.0, 1);
            @vbc(TENSOR_SET_SCALAR, base, 1, 7.0)
        }
        fn main() -> Int {
            let source = input(&[2, 3]);
            let rows: TensorStorage = @vbc(TENSOR_REDUCE, source, 0, 1);
            let columns: TensorStorage = @vbc(TENSOR_REDUCE, source, 0, 0);
            assert(@vbc(TENSOR_GET_SCALAR, rows, 0) == 3.0);
            assert(@vbc(TENSOR_GET_SCALAR, rows, 1) == 9.0);
            assert(@vbc(TENSOR_GET_SCALAR, columns, 0) == 8.0);
            assert(@vbc(TENSOR_GET_SCALAR, columns, 1) == 2.0);
            73
        }"#;
    let program = wire(&image(body));
    for second in [2, 3] {
        let run = source_image::execute_module(program.clone(), |module| {
            // Change only the fixture constructor. Strides [1,2] describe the
            // same six lanes in column-major order. [1,3] exceeds that span.
            let ctor = module.get_function("core.math.tensor.input").unwrap();
            let ret = ctor
                .get_basic_blocks()
                .into_iter()
                .filter_map(|block| block.get_terminator())
                .find(|i| i.get_opcode() == InstructionOpcode::Return)
                .unwrap();
            let context = module.get_context();
            let builder = context.create_builder();
            builder.position_before(&ret);
            let word = context.i64_type();
            let handle = ret.get_operand(0).unwrap().value().unwrap().into_int_value();
            let header =
                builder.build_int_to_ptr(handle, context.ptr_type(AddressSpace::default()), "input_header").unwrap();
            for (axis, stride) in [1, second].into_iter().enumerate() {
                let offset = word.const_int(72 + axis as u64 * 8, false);
                // SAFETY: the live two-dimensional fixture header owns both stride cells.
                let cell =
                    unsafe { builder.build_in_bounds_gep(context.i8_type(), header, &[offset], "stride") }.unwrap();
                builder.build_store(cell, word.const_int(stride, false)).unwrap();
            }
        });
        let message = verum_common::Text::from_utf8_lossy(&run.stderr);
        if second == 2 {
            assert_eq!(run.status.code(), Some(73), "{message}");
        } else {
            assert!(
                !run.status.success() && message.contains("cannot reduce this tensor axis or element type"),
                "{message}"
            );
        }
    }
}

#[test]
fn reduction_and_scalar_projection_have_different_native_result_types() {
    use verum_codegen::llvm::{tensor_ir::TensorIR, verum_llvm::targets::TargetTriple};
    let context = Context::create();
    let word = context.i64_type();
    let storage = word.fn_type(&[word.into(); 3], false);
    let scalar = context.f64_type().fn_type(&[word.into(); 2], false);
    for triple in ["x86_64-unknown-linux-gnu", "aarch64-apple-darwin"] {
        let module = context.create_module("tensor_result_types");
        module.set_triple(&TargetTriple::create(triple));
        TensorIR::new(&context).emit_tensor_functions(&module).unwrap();
        for (name, signature) in [
            ("verum_tensor_reduce", storage),
            ("verum_tensor_reduce_keepdim", storage),
            ("verum_tensor_get_scalar", scalar),
        ] {
            let function = module.get_function(name).unwrap();
            assert_eq!(function.get_type(), signature);
            assert_eq!(function.get_call_conventions(), 0);
        }
        assert!(module.get_function("verum_tensor_reduce_all").is_none());
        module.verify().unwrap();
    }
    for (name, signature, convention) in [
        ("verum_tensor_reduce", scalar, 0),
        ("verum_tensor_reduce_keepdim", storage, 8),
        ("verum_tensor_get_scalar", storage, 0),
    ] {
        let module = context.create_module("tensor_result_mismatch");
        module.set_triple(&TargetTriple::create("aarch64-apple-darwin"));
        module.add_function(name, signature, None).set_call_conventions(convention);
        let error = TensorIR::new(&context).emit_tensor_functions(&module).unwrap_err().to_string();
        assert!(error.contains("incompatible tensor result ABI") && error.contains(name), "{error}");
    }
}

#[test]
fn scalar_sum_reads_the_reduced_storage_through_wide_registers() {
    use verum_vbc::{
        Instruction,
        bytecode::encode_instruction,
        encoding::encode_reg,
        instruction::{Reg, TensorSubOpcode},
    };
    let mut source = image(
        r#"
        fn filled(shape: &[USize], dtype: Int) -> TensorStorage {
            @vbc(TENSOR_FILL, shape, -2.5, dtype)
        }
        fn aggregate(x: TensorStorage, operation: Int) -> TensorStorage {
            @vbc(TENSOR_REDUCE_ALL, x, operation)
        }
        fn extract(x: TensorStorage, index: Int) -> Float {
            @vbc(TENSOR_GET_SCALAR, x, index)
        }
        fn check(x: TensorStorage, dtype: Int, expected: Float) {
            let reduced = aggregate(x, 0);
            assert(@vbc(TENSOR_STORAGE_RANK, reduced) == 0);
            assert(@vbc(TENSOR_STORAGE_DTYPE, reduced) == dtype);
            assert(extract(reduced, 0) == expected);
        }
        fn main() -> Int {
            check(filled(&[2, 3], 0), 0, -15.0);
            check(filled(&[2, 3], 1), 1, -15.0);
            check(filled(&[], 1), 1, -2.5);
            check(filled(&[0, 3], 0), 0, 0.0);
            check(filled(&[2, 0], 1), 1, 0.0);
            73
        }"#,
    );
    joined_task::check_both_images(source.clone(), "core.math.tensor.main", 73);
    // Keep both source signatures, substituting only the operand register
    // allocation. The low byte of each register differs from its original index.
    for (name, op) in [
        ("core.math.tensor.aggregate", TensorSubOpcode::ReduceFromArgs),
        ("core.math.tensor.extract", TensorSubOpcode::GetElementFromArgs),
    ] {
        let id = source.find_function_by_name(name).unwrap();
        let mut payload = verum_common::List::new().into();
        encode_reg(Reg(300), &mut payload);
        if op == TensorSubOpcode::ReduceFromArgs {
            payload.push(1);
        }
        encode_reg(Reg(258), &mut payload);
        encode_reg(Reg(129), &mut payload);
        let body = [
            Instruction::Mov { dst: Reg(258), src: Reg(0) },
            Instruction::Mov { dst: Reg(129), src: Reg(1) },
            Instruction::TensorExtended { sub_op: op.to_byte(), operands: payload },
            Instruction::Ret { value: Reg(300) },
        ];
        let start = source.bytecode.len() as u32;
        for inst in &body {
            encode_instruction(inst, &mut source.bytecode);
        }
        let length = source.bytecode.len() as u32 - start;
        let function = source.get_function_mut(id).unwrap();
        function.register_count = 301;
        function.register_type_hints.clear();
        function.instructions = Some(body.to_vec());
        function.bytecode_offset = start;
        function.bytecode_length = length;
    }
    joined_task::check_both_images(source.clone(), "core.math.tensor.main", 73);
    #[cfg(target_os = "macos")]
    source_image::run_module(wire(&source), |_| {});
}

#[test]
fn native_rejects_retired_sum_even_in_an_in_memory_instruction() {
    use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering};
    use verum_vbc::{Instruction, instruction::TensorSubOpcode};
    let source = image(
        r#"
        fn main() -> Int {
            let x: TensorStorage = @vbc(TENSOR_FILL, 2, 1.0, 1);
            let reduced: TensorStorage = @vbc(TENSOR_REDUCE_ALL, x, 0);
            @vbc(TENSOR_STORAGE_RANK, reduced)
        }"#,
    );
    for payload in [&[][..], &[0, 1]] {
        let mut module = source_image::specialize(wire(&source));
        let entry = module.find_function_by_name("core.math.tensor.main").unwrap();
        let body = module.get_function_mut(entry).unwrap().instructions.as_mut().unwrap();
        let op = body
            .iter_mut()
            .find(|inst| {
                matches!(
                    inst, Instruction::TensorExtended { sub_op, .. } if *sub_op == TensorSubOpcode::ReduceFromArgs as u8
                )
            })
            .unwrap();
        *op = Instruction::TensorExtended { sub_op: 0x82, operands: payload.to_vec() };
        let context = Context::create();
        let mut lowering =
            VbcToLlvmLowering::new(&context, LoweringConfig::debug("retired_sum").with_debug_info(false));
        let error = lowering.lower_module(&module).expect_err("retired tensor sum");
        assert!(error.to_string().contains("retired tensor SUM"), "{error}");
    }
}
