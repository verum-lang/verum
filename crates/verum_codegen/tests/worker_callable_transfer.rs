#![cfg(target_os = "macos")]

#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

#[path = "../../verum_vbc/tests/fixtures/worker_callable.rs"]
mod worker_callable;

#[test]
fn native_worker_admission_inspects_the_original_callable() {
    let module = worker_callable::module();
    let wire = verum_vbc::deserialize::deserialize_module_validated(
        &verum_vbc::serialize::serialize_module(&module).unwrap(),
    ).unwrap();
    let child = source_image::execute_module(wire, |_| {});
    assert_eq!(child.status.code(), Some(73), "{}", String::from_utf8_lossy(&child.stderr));
}

#[test]
fn native_lowering_requires_a_declared_shared_borrow() {
    use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering};
    use verum_llvm::context::Context;

    for source in worker_callable::INVALID_QUERIES {
        let module = source_image::module(source);
        let context = Context::create();
        let mut lowering = VbcToLlvmLowering::new(&context, LoweringConfig::debug("invalid_callback"));
        let error = lowering.lower_module(&module).expect_err("invalid callable borrow was admitted");
        assert!(error.to_string().contains("requires an immutable borrow of a synchronous function and a Bool result"), "{error}");
    }
}
