//! Logical tensor updates, reductions and neural windows from the stdlib sources.
#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod source;

use verum_vbc::{
    deserialize::deserialize_module_validated, interpreter::Interpreter,
    serialize::serialize_module,
};

#[test]
fn tensor_windows_and_edits_survive_serialization() {
    let module = source::module_with_source_probes(
        &source::probe_source("autodiff_tensor_pullbacks.symbols"),
        &[
            ("math/tensor.vr", &source::probe_source("tensor_windows.vr")),
            ("math/nn.vr", &source::probe_source("conv1d_layer.vr")),
        ],
        &[
            (
                "math/tensor.vr",
                "PartialEq@Device.eq DynTensor<T>.dtype DynTensor<USize>.from_indices DynTensor<USize>.class_index
                 flatten scalar_at narrow slice_storage tensor_slice_axis slice_bounds
                 tensor_buffer real_buffer real_result scatter_add slice_assign selected_axes
                 tensor_abs norm_axis flip chunk window_extent pool_window pool2d
                 max_pool2d avg_pool2d sum_pool2d conv1d conv1d_strided
                 transpose transpose_dims permute DynTensor<T>.permute",
            ),
            (
                "base/primitives.vr",
                // Window widths have type USize. The VBC receiver of their
                // product is the target's concrete unsigned integer type.
                "mount:int_to_float USize.to_float USize.to_int
                 UInt64.to_float UInt64.to_int Int.to_float",
            ),
            ("intrinsics/conversion.vr", "int_to_float"),
            (
                "math/nn.vr",
                "mount:DynTensor mount:add mount:conv1d_strided mount:ComputeDevice Module Module#forward
                 Parameter Parameter.from_tensor Conv1d Module@Conv1d.forward",
            ),
        ],
    );
    let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    for (tier, image) in [("source", module), ("wire", wire)] {
        let valid = [
            "core.math.tensor.probe_axes",
            "core.math.tensor.probe_edits",
            "core.math.tensor.probe_empty_f32",
            "core.math.tensor.probe_pool",
            "core.math.tensor.probe_conv",
            "core.math.nn.probe_layer",
        ];
        let invalid = [
            ("bad_chunk", "chunk size must be positive"),
            ("bad_axes", "duplicate tensor axis"),
            ("bad_index", "scatter_add index out of bounds"),
            ("bad_slice", "slice_assign source shape mismatch"),
            ("bad_stride", "stride and dilation must be positive"),
            ("bad_padding", "window padding exceeds USize"),
            ("bad_dilation", "window exceeds padded input"),
            ("bad_device", "conv1d requires one device"),
        ];
        let image = std::sync::Arc::new(image);
        let mut vm = Interpreter::try_new_validated(image.clone()).unwrap();
        vm.run_global_ctors().unwrap();
        for name in valid {
            let entry = image.find_function_by_name(name).unwrap();
            let result = vm
                .execute_function(entry)
                .unwrap_or_else(|e| panic!("{tier} {name}: {e}"));
            assert_eq!(result.try_as_i64(), Some(73), "{tier} {name}");
        }
        for (name, expected) in invalid {
            let entry = image
                .find_function_by_name(&format!("core.math.tensor.{name}"))
                .unwrap();
            let mut vm = Interpreter::try_new_validated(image.clone()).unwrap();
            vm.run_global_ctors().unwrap();
            let error = vm.execute_function(entry).unwrap_err();
            assert!(
                error.to_string().contains(expected),
                "{tier} {name}: {error}"
            );
        }
    }
}
