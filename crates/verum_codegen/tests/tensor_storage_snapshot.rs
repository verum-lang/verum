//! A descriptor identifies a kernel result even when two views share backing bytes.
#[allow(dead_code)]
#[path = "../../verum_vbc/tests/fixtures/joined_task.rs"]
mod joined_task;
#[cfg(target_os = "macos")]
#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

use verum_vbc::{
    VbcModule, deserialize::deserialize_module_validated, interpreter::Interpreter,
    serialize::serialize_module,
};

fn image(source: &str) -> VbcModule {
    joined_task::module_from_units(
        "math/tensor.vr TensorStorage",
        "math/tensor.vr",
        source,
        &[],
    )
}

fn round_trip(module: &VbcModule) -> VbcModule {
    deserialize_module_validated(&serialize_module(module).unwrap()).unwrap()
}

#[test]
fn issued_generations_survive_copy_and_distinguish_equal_results() {
    let module = image(
        r#"
        type Envelope is { storage: TensorStorage };
        fn generation(x: &Envelope) -> Int { @vbc(TENSOR_STORAGE_GENERATION, x.storage) }
        fn main() -> Int {
            let storage: TensorStorage = @vbc(TENSOR_FILL, 3, 1.0, 1);
            let first = Envelope { storage };
            let identity = generation(&first);
            assert(identity > 0);
            let second = first;
            assert(generation(&second) == identity && generation(&first) == identity);
            assert(@vbc(TENSOR_STORAGE_BYTES, first.storage) == 24);
            assert(@vbc(TENSOR_STORAGE_OWNERS, first.storage) >= 2);
            let other: TensorStorage = @vbc(TENSOR_FILL, 3, 1.0, 1);
            assert(@vbc(TENSOR_STORAGE_GENERATION, other) != identity);
            let empty: TensorStorage = @vbc(TENSOR_FILL, 0, 1.0, 1);
            assert(@vbc(TENSOR_STORAGE_BYTES, empty) == 0);
            assert(@vbc(TENSOR_STORAGE_OWNERS, empty) == 0);
            assert(@vbc(TENSOR_STORAGE_GENERATION, empty) > 0);
            assert(@vbc(TENSOR_GET_SCALAR, second.storage, 0) == 1.0);
            73
        }"#,
    );
    joined_task::check_both_images(module.clone(), "core.math.tensor.main", 73);
    #[cfg(target_os = "macos")]
    source_image::run_module(round_trip(&module), |_| {});
}

#[test]
fn exhausted_issuer_refuses_to_publish_a_tensor() {
    let wire = round_trip(&image(
        r#"fn main() -> Int {
            let empty: TensorStorage = @vbc(TENSOR_FILL, 0, 1.0, 1);
            @vbc(TENSOR_STORAGE_GENERATION, empty)
        }"#,
    ));
    let limit = u64::from(verum_common::cbgr::GEN_MAX);
    let entry = wire.find_function_by_name("core.math.tensor.main").unwrap();
    let mut vm = Interpreter::try_new_validated(wire.clone().into()).unwrap();
    vm.run_global_ctors().unwrap();
    vm.state.cbgr_generation_counter = limit;
    let error = vm.execute_function(entry).unwrap_err();
    assert!(
        error.to_string().contains("generation space exhausted"),
        "{error}"
    );
    assert_eq!(vm.state.cbgr_generation_counter, limit);
    #[cfg(target_os = "macos")]
    {
        let program = source_image::execute_module(wire, |module| {
            let counter = module.get_global("verum_ir_generation_counter").unwrap();
            let ty = counter
                .get_initializer()
                .unwrap()
                .into_int_value()
                .get_type();
            counter.set_initializer(&ty.const_int(limit, false));
        });
        assert!(!program.status.success());
        let stderr = verum_common::Text::from_utf8_lossy(&program.stderr);
        assert!(stderr.contains("generation space exhausted"), "{stderr}");
    }
}

#[test]
fn tensor_origin_tracks_the_live_payload_and_empty_views_have_no_address() {
    let module = image(
        r#"
        fn main() -> Int {
            let storage: TensorStorage = @vbc(TENSOR_FILL, 3, 2.5, 1);
            let origin: USize = unsafe { @vbc(TENSOR_DATA_PTR_CONST, storage) };
            assert(origin != 0);
            assert(unsafe { @vbc(TENSOR_DATA_PTR, storage) } == origin);
            let other: TensorStorage = @vbc(TENSOR_FILL, 3, 2.5, 1);
            assert(unsafe { @vbc(TENSOR_DATA_PTR_CONST, other) } != origin);
            let empty: TensorStorage = @vbc(TENSOR_FILL, 0, 2.5, 1);
            assert(unsafe { @vbc(TENSOR_DATA_PTR, empty) } == 0);
            assert(unsafe { @vbc(TENSOR_DATA_PTR_CONST, empty) } == 0);
            assert(@vbc(TENSOR_GET_SCALAR, storage, 2) == 2.5);
            73
        }"#,
    );
    joined_task::check_both_images(module.clone(), "core.math.tensor.main", 73);
    #[cfg(target_os = "macos")]
    source_image::run_module(round_trip(&module), |_| {});
}

#[test]
fn shared_storage_allows_reads_and_refuses_writable_origins() {
    let module = image(
        r#"
        type Envelope is { storage: TensorStorage };
        fn main() -> Int {
            let storage: TensorStorage = @vbc(TENSOR_FILL, 3, 1.0, 1);
            let source = Envelope { storage };
            let retained = source;
            assert(unsafe { @vbc(TENSOR_DATA_PTR_CONST, source.storage) } != 0);
            let denied: USize = unsafe { @vbc(TENSOR_DATA_PTR, source.storage) };
            assert(denied == 0);
            assert(@vbc(TENSOR_GET_SCALAR, retained.storage, 2) == 1.0);
            73
        }"#,
    );
    let wire = round_trip(&module);
    let entry = wire.find_function_by_name("core.math.tensor.main").unwrap();
    let mut vm = Interpreter::try_new_validated(wire.clone().into()).unwrap();
    vm.run_global_ctors().unwrap();
    let error = vm.execute_function(entry).unwrap_err();
    assert!(error.to_string().contains("requires unique writable storage"), "{error}");
    #[cfg(target_os = "macos")]
    {
        let program = source_image::execute_module(wire, |_| {});
        assert!(!program.status.success());
        let stderr = verum_common::Text::from_utf8_lossy(&program.stderr);
        assert!(stderr.contains("requires unique writable storage"), "{stderr}");
    }
}

#[test]
fn snapshot_fields_refuse_fabricated_storage() {
    for query in [
        "TENSOR_STORAGE_GENERATION",
        "TENSOR_STORAGE_OWNERS",
        "TENSOR_STORAGE_BYTES",
        "TENSOR_DATA_PTR",
        "TENSOR_DATA_PTR_CONST",
    ] {
        let wire = round_trip(&image(&format!("fn main() -> Int {{ @vbc({query}, 75) }}")));
        let entry = wire.find_function_by_name("core.math.tensor.main").unwrap();
        let mut vm = Interpreter::try_new_validated(wire.clone().into()).unwrap();
        vm.run_global_ctors().unwrap();
        let error = vm.execute_function(entry).unwrap_err();
        assert!(
            error.to_string().contains("tensor storage"),
            "{query} {error}"
        );
        #[cfg(target_os = "macos")]
        {
            let program = source_image::execute_module(wire, |_| {});
            assert!(!program.status.success());
            let stderr = verum_common::Text::from_utf8_lossy(&program.stderr);
            assert!(
                stderr.contains("invalid tensor storage"),
                "{query} {stderr}"
            );
        }
    }
}
