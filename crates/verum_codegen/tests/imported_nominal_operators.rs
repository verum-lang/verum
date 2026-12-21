//! Tier-1 native LLVM execution for imported nominal binary operators (T4707).
#[allow(dead_code)]
#[path = "../../verum_vbc/tests/fixtures/joined_task.rs"]
mod joined_task;
#[cfg(target_os = "macos")]
#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

#[cfg(target_os = "macos")]
#[test]
fn native_imported_device_and_gpu_backend_operators_run_from_wire() {
    let manifest = "\
base/protocols.vr PartialEq PartialEq#eq Eq
math/tensor.vr Device PartialEq@Device.eq
math/gpu.vr GPUBackend PartialEq@GPUBackend.eq
";
    let client = r#"
        module client.native_ops;
        mount core.math.tensor.Device;
        mount core.math.tensor.Device.{CPU, GPU};
        mount core.math.gpu.GPUBackend;

        fn main() -> Int {
            if !(Device.CPU == Device.CPU) { return 1; }
            if Device.CPU == Device.GPU(0) { return 2; }
            if Device.GPU(0) == Device.CPU { return 3; }
            if !(Device.GPU(4) == Device.GPU(4)) { return 4; }
            if Device.GPU(4) == Device.GPU(7) { return 5; }
            if !(CPU == CPU) { return 6; }
            if !(GPU(4) == GPU(4)) { return 7; }
            if GPU(4) == GPU(9) { return 8; }
            if !(GPUBackend.Metal == GPUBackend.Metal) { return 9; }
            if GPUBackend.Metal == GPUBackend.CUDA { return 10; }
            73
        }
    "#;
    let source = joined_task::module_with_source_clients(manifest, &[], &[], &[client]);
    let wire = verum_vbc::deserialize::deserialize_module_validated(
        &verum_vbc::serialize::serialize_module(&source).expect("serialize"),
    )
    .expect("validate wire");
    source_image::run_module(wire, |_| {});
}
