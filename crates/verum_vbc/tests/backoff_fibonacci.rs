//! Check the private delay calculation before jitter or capping.
#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "support/selected_stdlib.rs"]
mod selected_stdlib;

use verum_vbc::{
    ArchiveBuilder, Value,
    codegen::{ItemFailurePolicy, VbcCodegen},
    interpreter::Interpreter,
};

#[test]
fn fibonacci_delay_saturates_at_the_unsigned_word_boundary() {
    let arithmetic = selected_stdlib::source_unit("intrinsics/arithmetic.vr", "saturating_add", 0);
    let backoff = selected_stdlib::source_unit(
        "async/backoff.vr",
        "mount:saturating_add fibonacci_us UInt64.saturating_add",
        1,
    );
    let mut cg = VbcCodegen::new();
    cg.initialize();
    let files = [&arithmetic, &backoff];
    cg.collect_unit_declarations(&files).unwrap();
    cg.resolve_pending_imports();
    cg.compile_unit_items(&files, ItemFailurePolicy::Strict)
        .unwrap();
    let image = cg.finalize_module().unwrap();
    let mut archive = ArchiveBuilder::new().with_compression();
    archive.add_module(&image.name, &image, &[]).unwrap();
    let wire = archive.finish().load_module_by_index(0).unwrap();
    for module in [image, wire] {
        assert!(
            module
                .find_function_by_name("core.async.backoff.UInt64.saturating_add")
                .is_none()
        );
        let delay = module
            .find_function_by_name("core.async.backoff.fibonacci_us")
            .unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        // F(93) still fits in an unsigned word. F(94) does not.
        let max = u64::MAX;
        for (base, attempt, expected) in [
            (1, 0, 1),
            (1, 91, 12_200_160_415_121_876_738),
            (1, 92, max),
            (1, 93, max),
            (0, 93, 0),
            (max / 2, 1, max - 1),
            (max / 2 + 1, 1, max),
            (max / 3, 2, max),
            (max / 3 + 1, 2, max),
        ] {
            let args = [Value::from_i64(base as i64), Value::from_i64(attempt)];
            let result = vm.execute_function_with_args(delay, &args).unwrap();
            assert_eq!(
                result.try_as_i64().map(|x| x as u64),
                Some(expected),
                "{base}, {attempt}"
            );
        }
    }
}
