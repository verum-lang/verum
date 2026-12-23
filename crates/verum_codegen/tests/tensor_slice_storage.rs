#[allow(dead_code)]
#[path = "../../verum_vbc/tests/fixtures/joined_task.rs"]
mod joined_task;
#[cfg(target_os = "macos")]
#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

fn image(source: &str) -> verum_vbc::VbcModule {
    joined_task::module_from_units("math/tensor.vr TensorStorage", "math/tensor.vr", source, &[])
}

#[test]
fn from_slice_materializes_every_real_lane_in_both_tiers() {
    let module = image(include_str!("fixtures/tensor_from_sequence.vr"));
    joined_task::check_both_images(module.clone(), "core.math.tensor.main", 73);
    #[cfg(target_os = "macos")]
    {
        let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
        let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        source_image::run_module(wire, |_| {});
    }
}

#[test]
fn rebuilding_a_tensor_reads_the_current_record_through_shared_and_mutable_callers() {
    let module = image(r#"
        type Payload is { stamp: Int, storage: TensorStorage };
        type Envelope is { data: Payload, mirror: Int };
        fn stamp(x: &Envelope) -> Int { x.data.stamp }
        fn rebuilt(x: &Envelope, values: &[Float], shape: &[USize]) -> Envelope {
            let old = stamp(x);
            let storage: TensorStorage = @vbc(TENSOR_FROM_SLICE, values, shape, 1);
            Envelope { data: Payload { stamp: old + 1, storage }, mirror: stamp(x) }
        }
        fn publish(x: &mut Envelope, values: &[Float], shape: &[USize]) {
            *x = rebuilt(x, values, shape);
        }
        fn main() -> Int {
            let storage: TensorStorage = @vbc(TENSOR_FILL, 2, 3.0, 1);
            let fixed = Envelope { data: Payload { stamp: 16, storage }, mirror: 15 };
            let mut active = rebuilt(&fixed, &[1.0, 2.0], &[2]);
            assert(active.data.stamp == 17 && active.mirror == 16);
            publish(&mut active, &[4.0, 5.0], &[2]);
            assert(active.data.stamp == 18 && active.mirror == 17);
            assert(@vbc(TENSOR_GET_SCALAR, active.data.storage, 1) == 5.0);
            assert(@vbc(TENSOR_GET_SCALAR, fixed.data.storage, 1) == 3.0);
            73
        }"#);
    joined_task::check_both_images(module.clone(), "core.math.tensor.main", 73);
    #[cfg(target_os = "macos")]
    {
        let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
        let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        source_image::run_module(wire, |_| {});
    }
}

#[test]
fn from_slice_rejects_length_mismatches_before_reading_input() {
    for shape in ["&[2, 2]", "&[1]", "&[0]", "&[]"] {
        let source = format!(
            r#"fn construct(values: &[Float], shape: &[USize]) -> TensorStorage {{
                @vbc(TENSOR_FROM_SLICE, values, shape, 1)
            }}
            fn main() -> Int {{
                let value = construct(&[1.0, 2.0], {shape});
                @vbc(TENSOR_STORAGE_RANK, value)
            }}"#
        );
        let module = image(&source);
        let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
        let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        for candidate in [module, wire.clone()] {
            let entry = candidate
                .find_function_by_name("core.math.tensor.main")
                .unwrap();
            let mut vm =
                verum_vbc::interpreter::Interpreter::try_new_validated(candidate.into()).unwrap();
            vm.run_global_ctors().unwrap();
            let error = vm.execute_function(entry).unwrap_err();
            assert!(
                error.to_string().contains("tensor data length must match"),
                "{error}"
            );
        }
        #[cfg(target_os = "macos")]
        {
            let program = source_image::execute_module(wire, |_| {});
            assert!(!program.status.success());
            let stderr = verum_common::Text::from_utf8_lossy(&program.stderr);
            assert!(stderr.contains("invalid real tensor data"), "{stderr}");
        }
    }
}

#[test]
fn nested_slices_preserve_rows_dtype_and_storage_after_the_source_drops() {
    let module = image(include_str!("fixtures/tensor_slice_storage.vr"));
    joined_task::check_both_images(module.clone(), "core.math.tensor.main", 73);
    #[cfg(target_os = "macos")]
    {
        let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
        let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        source_image::run_module(wire, |_| {});
    }
}

#[test]
fn zero_initialization_uses_the_same_shape_evidence_as_fill() {
    let module = image(r#"
        fn zeros(axes: &[USize]) -> TensorStorage {
            @vbc(TENSOR_NEW, &axes[1..3], 1)
        }
        fn main() -> Int {
            let dimensions: [USize; 2] = [2, 3];
            let matrix: TensorStorage = @vbc(TENSOR_NEW, &dimensions[..], 1);
            let vector: TensorStorage = @vbc(TENSOR_NEW, 5, 0);
            let literal: TensorStorage = @vbc(TENSOR_NEW, [4], 1);
            let window = zeros(&[91, 3, 2, 77]);
            assert(@vbc(TENSOR_STORAGE_RANK, window) == 2);
            assert(@vbc(TENSOR_STORAGE_EXTENT, window, 0) == 3);
            assert(@vbc(TENSOR_STORAGE_EXTENT, window, 1) == 2);
            assert(@vbc(TENSOR_STORAGE_RANK, matrix) == 2);
            assert(@vbc(TENSOR_STORAGE_EXTENT, matrix, 0) == 2);
            assert(@vbc(TENSOR_STORAGE_EXTENT, matrix, 1) == 3);
            assert(@vbc(TENSOR_STORAGE_EXTENT, vector, 0) == 5);
            assert(@vbc(TENSOR_STORAGE_EXTENT, literal, 0) == 4);
            let end: Float = @vbc(TENSOR_GET_SCALAR, matrix, 5);
            if end == 0.0 { 73 } else { 0 }
        }
    "#);
    joined_task::check_both_images(module.clone(), "core.math.tensor.main", 73);
    #[cfg(target_os = "macos")]
    {
        let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
        let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        source_image::run_module(wire, |ir| {
            // Check the shape-aware calls before launching the native program.
            let text = ir.print_to_string().to_string();
            assert!(text.matches("call i64 @verum_tensor_fill_sequence(").count() >= 4);
        });
    }
}

#[test]
fn scalar_operations_reject_out_of_bounds_access_on_both_tiers() {
    for (count, index, write) in [(2, 2, false), (2, -1, true), (0, 0, false), (0, 0, true)] {
        let access = if write {
            format!("let changed: TensorStorage = @vbc(TENSOR_SET_SCALAR, source, {index}, 9.5); @vbc(TENSOR_STORAGE_RANK, changed)")
        } else {
            format!("let value: Float = @vbc(TENSOR_GET_SCALAR, source, {index}); value as Int")
        };
        let module = image(&format!(
            "fn main() -> Int {{ let source: TensorStorage = @vbc(TENSOR_FILL, {count}, 5.0, 1); {access} }}"
        ));
        let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
        let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        let expected = "tensor scalar index out of bounds";
        for candidate in [module, wire.clone()] {
            let entry = candidate.find_function_by_name("core.math.tensor.main").unwrap();
            let mut vm = verum_vbc::interpreter::Interpreter::try_new_validated(candidate.into()).unwrap();
            vm.run_global_ctors().unwrap();
            let error = vm.execute_function(entry).unwrap_err();
            assert!(error.to_string().contains(expected), "{access}: {error}");
        }
        #[cfg(target_os = "macos")]
        {
            let program = source_image::execute_module(wire, |_| {});
            let stderr = verum_common::Text::from_utf8_lossy(&program.stderr);
            assert!(!program.status.success() && stderr.contains(expected), "{access}: {stderr}");
        }
    }
}

#[test]
fn slice_refuses_invalid_axis_bounds() {
    let outside = "tensor slice is outside its axes";
    let cases = [
        (2, "2, 1", outside),
        (1, "0", "tensor slice requires start and end for each axis"),
        (4, "0, 1, 0, 2", outside),
        (2, "0, 4", outside),
    ];
    for (count, bounds, vm_message) in cases {
        let source = format!(
            r#"fn main() -> Int {{
                let source: TensorStorage = @vbc(TENSOR_FILL, 3, 5.0, 1);
                let bounds: [USize; {count}] = [{bounds}];
                let part: TensorStorage = @vbc(TENSOR_SLICE, source, &bounds[..]);
                @vbc(TENSOR_STORAGE_RANK, part)
            }}"#
        );
        let module = image(&source);
        let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
        let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        for candidate in [module, wire.clone()] {
            let entry = candidate.find_function_by_name("core.math.tensor.main").unwrap();
            let mut vm = verum_vbc::interpreter::Interpreter::try_new_validated(candidate.into()).unwrap();
            vm.run_global_ctors().unwrap();
            let error = vm.execute_function(entry).unwrap_err();
            assert!(error.to_string().contains(vm_message), "{error}");
        }
        #[cfg(target_os = "macos")]
        {
            let program = source_image::execute_module(wire, |_| {});
            assert!(!program.status.success());
            let stderr = verum_common::Text::from_utf8_lossy(&program.stderr);
            assert!(stderr.contains(outside), "{stderr}");
        }
    }
}

#[test]
fn reshape_validates_shape_views_and_preserves_logical_elements() {
    let module = image(
        r#"fn from_values(data: &[Float], shape: &[USize]) -> TensorStorage {
            @vbc(TENSOR_FROM_SLICE, data, shape, 1)
        }
        fn reshape(data: TensorStorage, shape: &[USize]) -> TensorStorage {
            @vbc(TENSOR_RESHAPE, data, shape)
        }
        fn matrix(axes: &[USize]) -> TensorStorage {
            let data = from_values(&[1.5, -7.0, 3.5, -0.0, 5.5, 9.0], &[2, 3]);
            reshape(data, &axes[1..3])
        }
        fn local_axes() -> TensorStorage {
            let data = from_values(&[1.5, -7.0, 3.5, -0.0, 5.5, 9.0], &[2, 3]);
            let axes: [USize; 4] = [99, 3, 2, 77];
            reshape(data, &axes[1..3])
        }
        fn empty_tail() -> TensorStorage {
            let data = from_values(&[8.5], &[1]);
            let axes: [USize; 4] = [99, 3, 2, 77];
            reshape(data, &axes[4..4])
        }
        fn main() -> Int {
            let tail = empty_tail();
            assert(@vbc(TENSOR_STORAGE_RANK, tail) == 0);
            assert(@vbc(TENSOR_GET_SCALAR, tail, 0) == 8.5);
            let local = local_axes();
            assert(@vbc(TENSOR_STORAGE_RANK, local) == 2);
            assert(@vbc(TENSOR_STORAGE_EXTENT, local, 0) == 3);
            assert(@vbc(TENSOR_STORAGE_EXTENT, local, 1) == 2);
            assert(@vbc(TENSOR_GET_SCALAR, local, 5) == 9.0);
            let result = matrix(&[99, 3, 2, 77]);
            assert(@vbc(TENSOR_STORAGE_RANK, result) == 2);
            assert(@vbc(TENSOR_STORAGE_DTYPE, result) == 1);
            assert(@vbc(TENSOR_STORAGE_EXTENT, result, 0) == 3);
            assert(@vbc(TENSOR_STORAGE_EXTENT, result, 1) == 2);
            assert(@vbc(TENSOR_STORAGE_STRIDE, result, 0) == 2);
            assert(@vbc(TENSOR_STORAGE_STRIDE, result, 1) == 1);
            let flat: TensorStorage = @vbc(TENSOR_RESHAPE, result, 6);
            assert(@vbc(TENSOR_STORAGE_RANK, flat) == 1);
            assert(@vbc(TENSOR_GET_SCALAR, flat, 0) == 1.5);
            assert(@vbc(TENSOR_GET_SCALAR, flat, 1) == -7.0);
            assert(@vbc(TENSOR_GET_SCALAR, flat, 2) == 3.5);
            let signed_zero: Float = @vbc(TENSOR_GET_SCALAR, flat, 3);
            assert(@intrinsic("f64_to_bits", signed_zero) == @intrinsic("f64_to_bits", -0.0));
            assert(@vbc(TENSOR_GET_SCALAR, flat, 4) == 5.5);
            assert(@vbc(TENSOR_GET_SCALAR, flat, 5) == 9.0);
            let scalar = reshape(from_values(&[8.5], &[1]), &[]);
            assert(@vbc(TENSOR_STORAGE_RANK, scalar) == 0);
            assert(@vbc(TENSOR_GET_SCALAR, scalar, 0) == 8.5);
            let empty = reshape(from_values(&[], &[0]), &[2, 0, 4]);
            assert(@vbc(TENSOR_STORAGE_RANK, empty) == 3);
            assert(@vbc(TENSOR_STORAGE_EXTENT, empty, 1) == 0);
            assert(@vbc(TENSOR_STORAGE_STRIDE, empty, 0) == 0);
            assert(@vbc(TENSOR_STORAGE_STRIDE, empty, 1) == 4);
            73
        }"#,
    );
    joined_task::check_both_images(module.clone(), "core.math.tensor.main", 73);
    #[cfg(target_os = "macos")]
    {
        let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
        let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        source_image::run_module(wire, |_| {});
    }
}

#[test]
fn reshape_rejects_mismatched_or_unrepresentable_shapes() {
    let invalid_storage = "expected live kernel-issued tensor storage";
    for (shape, message) in [
        ("&[]", invalid_storage),
        ("&[0]", invalid_storage),
        ("&[2, 2]", invalid_storage),
        ("&[4294967296, 4294967296]", invalid_storage),
        ("&[1, 1, 1, 1, 1, 1, 1, 1, 2]", "tensor rank exceeds"),
    ] {
        let source = format!(
            r#"fn reshape(data: TensorStorage, shape: &[USize]) -> TensorStorage {{
                @vbc(TENSOR_RESHAPE, data, shape)
            }}
            fn main() -> Int {{
                let source: TensorStorage = @vbc(TENSOR_FILL, 2, 5.0, 1);
                let invalid = reshape(source, {shape});
                @vbc(TENSOR_STORAGE_RANK, invalid)
            }}"#
        );
        let module = image(&source);
        let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
        let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        for candidate in [module, wire.clone()] {
            let entry = candidate
                .find_function_by_name("core.math.tensor.main")
                .unwrap();
            let mut vm =
                verum_vbc::interpreter::Interpreter::try_new_validated(candidate.into()).unwrap();
            vm.run_global_ctors().unwrap();
            let error = vm.execute_function(entry).unwrap_err();
            assert!(error.to_string().contains(message), "{shape}: {error}");
        }
        #[cfg(target_os = "macos")]
        {
            let program = source_image::execute_module(wire, |_| {});
            let stderr = verum_common::Text::from_utf8_lossy(&program.stderr);
            assert!(
                !program.status.success() && stderr.contains("invalid tensor reshape"),
                "{shape}: {stderr}"
            );
        }
    }
}

#[cfg(target_os = "macos")]
#[test]
fn native_reshape_follows_source_strides_before_changing_rank() {
    use verum_codegen::llvm::verum_llvm::{AddressSpace, values::InstructionOpcode};
    let module = image(
        r#"fn from_values(data: &[Float], shape: &[USize]) -> TensorStorage {
            @vbc(TENSOR_FROM_SLICE, data, shape, 1)
        }
        fn column_major() -> TensorStorage {
            from_values(&[1.0, 2.0, 3.0, 4.0], &[2, 2])
        }
        fn main() -> Int {
            let flat: TensorStorage = @vbc(TENSOR_RESHAPE, column_major(), 4);
            assert(@vbc(TENSOR_GET_SCALAR, flat, 0) == 1.0);
            assert(@vbc(TENSOR_GET_SCALAR, flat, 1) == 3.0);
            assert(@vbc(TENSOR_GET_SCALAR, flat, 2) == 2.0);
            assert(@vbc(TENSOR_GET_SCALAR, flat, 3) == 4.0);
            73
        }"#,
    );
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    source_image::run_module(wire, |module| {
        // Only the constructor supplies a strided descriptor. Run the actual
        // reshape and reads on this initialized four-element allocation.
        let ctx = module.get_context();
        let b = ctx.create_builder();
        let word = ctx.i64_type();
        let f = module
            .get_function("core.math.tensor.column_major")
            .unwrap();
        let ret = f
            .get_basic_blocks()
            .into_iter()
            .filter_map(|block| block.get_terminator())
            .find(|i| i.get_opcode() == InstructionOpcode::Return)
            .unwrap();
        b.position_before(&ret);
        let handle = ret
            .get_operand(0)
            .unwrap()
            .value()
            .unwrap()
            .into_int_value();
        let header = b
            .build_int_to_ptr(
                handle,
                ctx.ptr_type(AddressSpace::default()),
                "owned_tensor",
            )
            .unwrap();
        for (axis, stride) in [1, 2].into_iter().enumerate() {
            let offset = word.const_int(72 + axis as u64 * 8, false);
            // SAFETY: the owned 2-D header stores strides at bytes 72 and 80.
            let cell = unsafe { b.build_in_bounds_gep(ctx.i8_type(), header, &[offset], "stride") }
                .unwrap();
            b.build_store(cell, word.const_int(stride, false)).unwrap();
        }
    });
}

#[cfg(target_os = "macos")]
#[test]
fn native_packed_shape_rejects_a_range_past_its_allocation() {
    let module = image(
        r#"fn from_values(data: &[Float], shape: &[USize]) -> TensorStorage {
            @vbc(TENSOR_FROM_SLICE, data, shape, 1)
        }
        fn reshape(data: TensorStorage, shape: &[USize]) -> TensorStorage {
            @vbc(TENSOR_RESHAPE, data, shape)
        }
        fn matrix() -> TensorStorage {
            let data = from_values(&[1.0, -2.0, 3.0, 4.0], &[4]);
            let axes: [USize; 4] = [3, 2, 2, 1];
            reshape(data, &axes[3..5])
        }
        fn main() -> Int {
            let value = matrix();
            @vbc(TENSOR_STORAGE_RANK, value)
        }"#,
    );
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    let run = source_image::execute_module(wire, |_| {});
    let stderr = verum_common::Text::from_utf8_lossy(&run.stderr);
    assert!(
        !run.status.success() && stderr.contains("Array index out of bounds"),
        "{stderr}"
    );
}
