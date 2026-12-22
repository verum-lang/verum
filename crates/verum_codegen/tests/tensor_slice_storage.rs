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
