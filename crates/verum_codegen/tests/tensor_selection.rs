#[allow(dead_code)]
#[path = "../../verum_vbc/tests/fixtures/joined_task.rs"]
mod joined_task;
#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

const NUMERICAL: &str = include_str!("fixtures/tensor_selection.vr");

fn image(body: &str) -> verum_vbc::VbcModule {
    joined_task::module_from_units("math/tensor.vr TensorStorage", "math/tensor.vr", body, &[])
}

fn wire(module: &verum_vbc::VbcModule) -> verum_vbc::VbcModule {
    verum_vbc::deserialize::deserialize_module_validated(&verum_vbc::serialize::serialize_module(module).unwrap())
        .unwrap()
}

fn projected_index(source: &str) -> verum_vbc::VbcModule {
    image(&format!(
        r#"
        type Buffer is {{ sentinel: USize, storage: TensorStorage }};
        type Batch is {{ data: Buffer }};
        fn read(batch: &Batch, index: USize) -> USize {{
            assert(index < 2, "index outside test input");
            @vbc(TENSOR_INDEX_VALUE, batch.data.storage, index)
        }}
        fn lookup(values: &[USize]) -> USize {{
            let storage: TensorStorage = {source};
            let buffer = Buffer {{ sentinel: 7, storage }};
            let batch = Batch {{ data: buffer }};
            read(&batch, 1)
        }}
        fn main() -> Int {{
            if lookup(&[7, 9007199254740993]) == 9007199254740993 {{ 73 }} else {{ 0 }}
        }}"#
    ))
}

#[test]
fn borrowed_index_storage_preserves_integer_lanes_and_requires_the_real_field() {
    use verum_codegen::llvm::{
        LlvmLoweringError, LoweringConfig, VbcToLlvmLowering, verum_llvm::context::Context,
    };
    use verum_vbc::Instruction;

    let module = projected_index("@vbc(TENSOR_FROM_SLICE_USIZE, values)");
    joined_task::check_both_images(module.clone(), "core.math.tensor.main", 73);
    #[cfg(target_os = "macos")]
    source_image::run_module(wire(&module), |_| {});

    // Keep the receiver and projection structure. Replace the final field
    // with an integer of the same physical width, or replace the load itself.
    for replace_load in [false, true] {
        let mut changed = source_image::specialize(wire(&module));
        let id = changed
            .find_function_by_name("core.math.tensor.read")
            .unwrap();
        let body = changed
            .get_function_mut(id)
            .unwrap()
            .instructions
            .as_mut()
            .unwrap();
        let load = body
            .iter_mut()
            .rev()
            .find(|op| matches!(op, Instruction::GetF { .. }))
            .unwrap();
        let Instruction::GetF { dst, field_idx, .. } = load else {
            unreachable!()
        };
        assert_eq!(*field_idx, 1);
        if replace_load {
            *load = Instruction::LoadI {
                dst: *dst,
                value: 7,
            };
        } else {
            *field_idx = 0;
        }
        let context = Context::create();
        let mut lowering = VbcToLlvmLowering::new(
            &context,
            LoweringConfig::debug("borrowed_indices").with_debug_info(false),
        );
        assert!(matches!(
            lowering.lower_module(&changed),
            Err(LlvmLoweringError::UnprovenArrayStorage(message)) if message.contains("integer tensor read")
        ));
    }
}

#[cfg(target_os = "macos")]
#[test]
fn borrowed_tensor_storage_does_not_establish_integer_dtype() {
    let wrong = projected_index("@vbc(TENSOR_FILL, 2, 1.0, 1)");
    let run = source_image::execute_module(wire(&wrong), |_| {});
    assert!(!run.status.success());
    let message = verum_common::Text::from_utf8_lossy(&run.stderr);
    assert!(message.contains("rank-one index tensor"), "{message}");
}

#[test]
fn selection_preserves_values_in_the_source_and_reloaded_program() {
    joined_task::check_both_images(image(NUMERICAL), "core.math.tensor.main", 73);
}

#[cfg(target_os = "macos")]
#[test]
fn native_selection_preserves_precision_and_broadcasts_comparisons() {
    source_image::run_module(wire(&image(NUMERICAL)), |_| {});
}

const REFUSALS: &[(&str, bool)] = &[
    ("@vbc(TENSOR_WHERE, x, x, x)", false),
    ("@vbc(TENSOR_WHERE, mask, x, filled(&[1, 2], 0))", false),
    ("@vbc(TENSOR_WHERE, mask, x, filled(&[2, 1], 1))", false),
    ("@vbc(TENSOR_WHERE, mask, x, filled(&[2], 1))", false),
    ("@vbc(TENSOR_CMP, x, filled(&[2, 2], 0), 0)", false),
    ("@vbc(TENSOR_CMP, x, filled(&[3], 1), 0)", false),
    ("@vbc(TENSOR_CMP, mask, mask, 0)", false),
    ("@vbc(TENSOR_CMP, x, x, 6)", true),
];

fn rejected(expression: &str) -> verum_vbc::VbcModule {
    image(&format!(
        r#"
        fn filled(shape: &[USize], dtype: Int) -> TensorStorage {{ @vbc(TENSOR_FILL, shape, -1.0, dtype) }}
        fn main() -> Int {{
            let x = filled(&[1, 2], 1);
            let mask: TensorStorage = @vbc(TENSOR_CMP, x, x, 0);
            let result: TensorStorage = {expression};
            @vbc(TENSOR_STORAGE_RANK, result)
        }}"#
    ))
}

#[test]
fn source_and_wire_refuse_incompatible_operands() {
    for (expression, invalid_op) in REFUSALS {
        let source = rejected(expression);
        for module in [wire(&source), source] {
            let entry = module.find_function_by_name("core.math.tensor.main").unwrap();
            let mut vm = verum_vbc::interpreter::Interpreter::try_new_validated(module.into()).unwrap();
            vm.run_global_ctors().unwrap();
            let error = vm.execute_function(entry).unwrap_err().to_string();
            let expected = if *invalid_op {
                "invalid tensor operation code"
            } else {
                "expected live kernel-issued tensor storage"
            };
            assert!(error.contains(expected), "{expression}: {error}");
        }
    }
}

#[cfg(target_os = "macos")]
#[test]
fn native_refuses_incompatible_operands() {
    for (expression, invalid_op) in
        REFUSALS.iter().copied().chain([("@vbc(TENSOR_WHERE, mask, filled(&[1, 2], 14), filled(&[1, 2], 14))", false)])
    {
        let run = source_image::execute_module(wire(&rejected(expression)), |_| {});
        let stderr = verum_common::Text::from_utf8_lossy(&run.stderr);
        let expected =
            if invalid_op { "invalid tensor operation code" } else { "invalid tensor storage or geometry axis" };
        assert!(!run.status.success() && stderr.contains(expected), "{expression}: {stderr}");
    }
}

#[cfg(target_os = "macos")]
#[test]
fn native_selection_honors_each_operand_stride_and_preserves_a_nan_payload() {
    use verum_codegen::llvm::verum_llvm::{AddressSpace, values::InstructionOpcode};
    let body = r#"
        fn filled(shape: &[USize], value: Float) -> TensorStorage { @vbc(TENSOR_FILL, shape, value, 1) }
        fn column_major_scores() -> TensorStorage {
            let first = filled(&[2, 2], -1.0);
            @vbc(TENSOR_SET_SCALAR, first, 1, 3.0)
        }
        fn scores_mask() -> TensorStorage {
            @vbc(TENSOR_CMP, column_major_scores(), filled(&[2, 2], 0.0), 5)
        }
        fn column_major_mask() -> TensorStorage { scores_mask() }
        fn broadcast_values() -> TensorStorage {
            let first = filled(&[2, 2], 17.0);
            @vbc(TENSOR_SET_SCALAR, first, 1, 23.0)
        }
        fn column_major_else(nan: Float) -> TensorStorage {
            let base = filled(&[2, 2], nan);
            let next: TensorStorage = @vbc(TENSOR_SET_SCALAR, base, 1, 47.0);
            @vbc(TENSOR_SET_SCALAR, next, 3, 53.0)
        }
        fn main() -> Int {
            let raw = scores_mask();
            assert(@vbc(TENSOR_GET_SCALAR, raw, 1) == 0.0);
            assert(@vbc(TENSOR_GET_SCALAR, raw, 2) == 1.0);
            let mask = column_major_mask();
            let converted: TensorStorage = @vbc(TENSOR_CAST, mask, 0);
            assert(@vbc(TENSOR_GET_SCALAR, converted, 1) == 1.0);
            assert(@vbc(TENSOR_GET_SCALAR, converted, 2) == 0.0);
            let nan: Float = @intrinsic("f64_from_bits", 0x7FF8000000000037);
            let chosen: TensorStorage = @vbc(TENSOR_WHERE, mask, broadcast_values(), column_major_else(nan));
            let first: Float = @vbc(TENSOR_GET_SCALAR, chosen, 0);
            assert(@intrinsic("f64_to_bits", first) == 0x7FF8000000000037);
            assert(@vbc(TENSOR_GET_SCALAR, chosen, 1) == 17.0);
            assert(@vbc(TENSOR_GET_SCALAR, chosen, 2) == 47.0);
            assert(@vbc(TENSOR_GET_SCALAR, chosen, 3) == 53.0);
            73
        }"#;
    source_image::run_module(wire(&image(body)), |module| {
        // The native reshape/transpose API currently materializes dense output.
        // Supply non-dense descriptors over real four-lane allocations.
        // Only these fixture constructors change. Both operators run as emitted.
        let ctx = module.get_context();
        let b = ctx.create_builder();
        let word = ctx.i64_type();
        for (name, strides) in [
            ("core.math.tensor.column_major_scores", [1, 2]),
            ("core.math.tensor.column_major_mask", [1, 2]),
            ("core.math.tensor.broadcast_values", [1, 0]),
            ("core.math.tensor.column_major_else", [1, 2]),
        ] {
            let f = module.get_function(name).unwrap();
            let ret = f
                .get_basic_blocks()
                .into_iter()
                .filter_map(|block| block.get_terminator())
                .find(|i| i.get_opcode() == InstructionOpcode::Return)
                .unwrap();
            b.position_before(&ret);
            let handle = ret.get_operand(0).unwrap().value().unwrap().into_int_value();
            let header = b.build_int_to_ptr(handle, ctx.ptr_type(AddressSpace::default()), "owned_tensor").unwrap();
            for (axis, stride) in strides.into_iter().enumerate() {
                let offset = word.const_int(72 + axis as u64 * 8, false);
                // SAFETY: this live native 2-D header stores its strides at bytes 72 and 80.
                let cell = unsafe { b.build_in_bounds_gep(ctx.i8_type(), header, &[offset], "stride") }.unwrap();
                b.build_store(cell, word.const_int(stride, false)).unwrap();
            }
        }
    });
}

#[test]
fn unsupported_cast_cannot_produce_live_storage() {
    for argument in ["x, 8", "mask, 5", "x, 256"] {
        let module = rejected(&format!("@vbc(TENSOR_CAST, {argument})"));
        for image in [module.clone(), wire(&module)] {
            let entry = image.find_function_by_name("core.math.tensor.main").unwrap();
            let mut vm = verum_vbc::interpreter::Interpreter::try_new_validated(image.into()).unwrap();
            vm.run_global_ctors().unwrap();
            let error = vm.execute_function(entry).unwrap_err().to_string();
            let expected = if argument == "x, 256" { "invalid tensor element dtype" } else { "unsupported tensor dtype conversion" };
            assert!(error.contains(expected), "{argument}: {error}");
        }
        #[cfg(target_os = "macos")]
        {
            let run = source_image::execute_module(wire(&module), |_| {});
            let stderr = verum_common::Text::from_utf8_lossy(&run.stderr);
            assert!(!run.status.success() && stderr.contains("unsupported tensor dtype conversion"), "{argument}: {stderr}");
        }
    }
}
