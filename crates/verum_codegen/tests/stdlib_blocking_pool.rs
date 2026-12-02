#![cfg(target_os = "macos")]

#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

use verum_ast::ItemKind;
use verum_fast_parser::Parser;
use verum_vbc::codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen};

fn public_pool_client(source: &str) -> verum_vbc::VbcModule {
    let mut protocols = Parser::new(include_str!("../../../core/base/protocols.vr"))
        .parse_module().unwrap();
    protocols.items.retain(|item| matches!(&item.kind, ItemKind::Module(_))
        || item.kind.type_or_protocol_name().is_some_and(|name| name.as_str() == "Drop"));
    let pool = Parser::new(include_str!("../../../core/runtime/pool.vr")).parse_module().unwrap();
    let client = Parser::new(source).parse_module().unwrap();
    let units = [&protocols, &pool, &client];
    let mut generator = VbcCodegen::with_config(CodegenConfig::new("pool_contracts"));
    generator.collect_unit_declarations(&units).unwrap();
    generator.resolve_pending_imports();
    generator.compile_unit_items(&units, ItemFailurePolicy::Strict).unwrap();
    let mut image = generator.finalize_module_from_state().unwrap();
    assert!(image.resolve_external_bands().is_empty());
    image.synthesize_intrinsic_band_wrappers();
    image.resolve_protocol_dispatch();
    verum_vbc::deserialize::deserialize_module_validated(
        &verum_vbc::serialize::serialize_module(&image).unwrap(),
    ).unwrap()
}

#[test]
fn native_workers_deliver_results_to_their_public_pool_handles() {
    let image = public_pool_client(concat!(
        include_str!("../../../core-tests/runtime/pool/unit_test.vr"),
        "\nfn main() -> Int { worker_count_default_executes(); completed_task_outlives_its_local_pool(); a_job_can_be_discarded_before_another_is_collected(); 73 }",
    ));
    source_image::run_module(image, |_| {});
}

#[test]
fn native_public_pool_refuses_a_forwarded_capture_before_admission() {
    let image = public_pool_client(r#"
        module pool_contracts;
        mount core.runtime.pool.{ThreadPool, PoolTaskHandle};
        fn queue(action: fn(Int) -> Int) -> PoolTaskHandle { ThreadPool.global_submit(action, 5) }
        fn main() -> Int {
            let mut local = 17;
            let address = &mut local;
            let mut job = queue(|value: Int| { *address += value; *address });
            job.join()
        }
    "#);
    let result = source_image::execute_module(image, |_| {});
    let diagnostic = verum_common::Text::from_utf8_lossy(&result.stderr);
    assert_eq!(result.status.code(), Some(134), "{diagnostic}");
    assert!(diagnostic.as_str().contains(verum_vbc::intrinsics::registry::PoolOperation::CAPTURE_REFUSAL),
        "{diagnostic}");
}
