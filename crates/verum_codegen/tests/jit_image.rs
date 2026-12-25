//! Preflight the MCJIT image before any function can escape to a caller.

#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering, jit};
use verum_llvm::{
    AddressSpace,
    context::Context,
    memory_buffer::MemoryBuffer,
    module::Module,
    targets::{TargetMachine, TargetTriple},
};

fn image<'ctx>(ctx: &'ctx Context, ir: &str) -> Module<'ctx> {
    let image = ctx
        .create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(
            ir.as_bytes(),
            "jit-image",
        ))
        .unwrap();
    image.set_name("jit-image");
    image.set_triple(&TargetMachine::get_default_triple());
    image.verify().unwrap();
    image
}

#[test]
fn root_selection_retains_indirect_dependencies_and_checks_live_imports() {
    let context = Context::create();
    let signature = context.i64_type().fn_type(&[], false);
    let input = r#"
        @callback = internal global ptr @produce
        define internal i64 @produce() { ret i64 73 }
        define internal i64 @probe() {
            %fn = load ptr, ptr @callback
            %result = call i64 %fn()
            ret i64 %result
        }
        declare i64 @verum_missing_jit_provider()
        define i64 @unrelated() {
            %value = call i64 @verum_missing_jit_provider()
            ret i64 %value
        }
    "#;
    // This materialization must fail even though probe itself is valid.
    let error = jit::prepare(
        image(&context, input),
        &[("probe", signature), ("unrelated", signature)],
    )
    .unwrap_err();
    assert!(
        error.to_string().contains("verum_missing_jit_provider in module jit-image")
            && error.to_string().contains("unrelated"),
        "{error}"
    );
    let engine = jit::prepare(image(&context, input), &[("probe", signature)]).unwrap();
    // SAFETY: prepare checked the defined i64() entry and this fixture's
    // only indirect target is the live, same-signature produce function.
    let result = unsafe {
        engine
            .get_function::<unsafe extern "C" fn() -> i64>("probe")
            .unwrap()
            .call()
    };
    assert_eq!(result, 73);
}

#[test]
fn unresolved_global_and_external_calls_are_rejected_before_execution() {
    let context = Context::create();
    let signature = context.i64_type().fn_type(&[], false);
    for ir in [
        "@absent_verum_jit_symbol = external global i64
         define i64 @probe() { %v = load i64, ptr @absent_verum_jit_symbol ret i64 %v }",
        "declare i64 @absent_verum_jit_symbol()
         define i64 @probe() { %v = call i64 @absent_verum_jit_symbol() ret i64 %v }",
    ] {
        let error = jit::prepare(image(&context, ir), &[("probe", signature)]).unwrap_err();
        assert!(
            error
                .to_string()
                .contains("unresolved JIT import absent_verum_jit_symbol in module jit-image")
                && error.to_string().contains("before materialization")
                && error.to_string().contains("probe"),
            "{error}"
        );
    }
}

#[test]
fn incompatible_main_and_process_start_addresses_never_reach_lookup() {
    let context = Context::create();
    let int = context.i32_type();
    let ptr = context.ptr_type(AddressSpace::default());
    let signature = int.fn_type(&[int.into(), ptr.into()], false);
    for ir in [
        "declare i32 @main(i32, ptr)",
        "define i64 @main() { ret i64 73 }",
        "define i32 @main(i32 %c, ptr %v, ...) { ret i32 73 }",
        "define fastcc i32 @main(i32 %c, ptr %v) { ret i32 73 }",
        "define i32 @main(i32 %c, ptr %v) noreturn { unreachable }",
        "define i32 @main(i32 %c, ptr byval(i8) %v) { ret i32 73 }",
    ] {
        let error = jit::prepare(image(&context, ir), &[("main", signature)]).unwrap_err();
        assert!(
            error.to_string().contains("incompatible JIT ABI for main"),
            "{error}"
        );
    }
    for name in ["_start", "mainCRTStartup"] {
        let ir = format!("define void @{name}() {{ ret void }}");
        let entry = context.void_type().fn_type(&[], false);
        assert!(jit::prepare(image(&context, &ir), &[(name, entry)]).is_err());
        // SAFETY: these modules contain no executable main. Their process
        // root only returns and must not be treated as a fallback.
        let error = unsafe { jit::run_main(image(&context, &ir), "app.vr") }.unwrap_err();
        assert!(
            error.to_string().contains("Missing function: main"),
            "{error}"
        );
    }
}

#[test]
fn rejects_a_foreign_layout_inherited_during_linking_before_mcjit() {
    let context = Context::create();
    let destination = image(&context, "define i64 @entry() { ret i64 1 }");
    let source = image(
        &context,
        r#"target datalayout = "E-p:32:32-i64:64-n8:16:32:64"
           define i64 @other() { ret i64 2 }"#,
    );
    assert!(destination.get_data_layout().as_str().to_bytes().is_empty());
    destination.link_in_module(source).unwrap();
    let signature = context.i64_type().fn_type(&[], false);
    let error = jit::prepare(destination, &[("entry", signature)]).unwrap_err();
    assert!(
        error
            .to_string()
            .contains("JIT data layout does not match the host"),
        "{error}"
    );
}

#[test]
fn rejects_cross_target_and_live_thread_local_before_mcjit() {
    let context = Context::create();
    let signature = context.i64_type().fn_type(&[], false);
    let cross = image(&context, "define i64 @probe() { ret i64 73 }");
    cross.set_triple(&TargetTriple::create("wasm32-unknown-unknown"));
    let error = jit::prepare(cross, &[("probe", signature)]).unwrap_err();
    assert!(error.to_string().contains("does not match host"), "{error}");
    let tls = image(
        &context,
        "@slot = internal thread_local global i64 73
         define i64 @probe() { %v = load i64, ptr @slot ret i64 %v }",
    );
    let error = jit::prepare(tls, &[("probe", signature)]).unwrap_err();
    assert!(
        error.to_string().contains("thread-local global slot"),
        "{error}"
    );
}

#[test]
fn generated_main_uses_the_real_process_wrapper_and_signed_status() {
    let context = Context::create();
    let wire = source_image::specialize(source_image::module(
        r#"
        module program;
        @intrinsic("process_arg_count") fn count() -> Int;
        @intrinsic("process_arg_bytes") fn read(index: Int) -> &[Byte];
        fn main() -> Int {
            if count() != 1 || read(0).len() != 6 { return 1; }
            -73
        }
        "#,
    ));
    let mut lower = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("entry").with_debug_info(false),
    );
    lower.lower_module(&wire).unwrap();
    // SAFETY: the generated program reads only its own borrowed argv and
    // returns an integer. No process exit operation or escaping reference.
    let result = unsafe { jit::run_main(lower.into_module(), "app.vr") }.unwrap();
    assert_eq!(result, -73);
}
