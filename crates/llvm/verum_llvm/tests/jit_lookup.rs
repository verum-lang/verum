//! Address materialization must fail closed even when LLVM has already
//! assigned the requested function an address. This test never calls it.
use verum_llvm::{
    OptimizationLevel, context::Context, execution_engine::FunctionLookupError,
    memory_buffer::MemoryBuffer, targets::TargetMachine,
};

#[test]
fn unresolved_import_poisons_lookup_on_the_engine_and_all_clones() {
    let context = Context::create();
    let module = context
        .create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(
            br#"
            declare i64 @verum_missing_materialization_test_provider()
            define i64 @requires_provider() {
                %v = call i64 @verum_missing_materialization_test_provider()
                ret i64 %v
            }
            define i64 @other_entry() { ret i64 73 }
        "#,
            "missing-provider",
        ))
        .unwrap();
    module.set_triple(&TargetMachine::get_default_triple());
    module.verify().unwrap();
    let engine = module
        .create_jit_execution_engine(OptimizationLevel::Default)
        .unwrap();
    let before = engine.clone();
    // Lookup forces relocation of this entire object. An unpatched wrapper
    // can return a non-null address here. Do not cast or call that address.
    let first = engine
        .get_function_address("requires_provider")
        .expect_err("unrelocated image");
    let FunctionLookupError::MaterializationFailed(message) = &first else {
        panic!("lost the materialization diagnostic: {first}");
    };
    assert!(message.contains("requires_provider"), "{message}");
    assert!(
        message.contains("verum_missing_materialization_test_provider"),
        "{message}"
    );
    let after = engine.clone();
    for handle in [&before, &after, &engine] {
        for name in ["requires_provider", "other_entry"] {
            assert_eq!(
                handle.get_function_address(name),
                Err(FunctionLookupError::MaterializationFailed(message.clone()))
            );
        }
    }
}
