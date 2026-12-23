//! ABI admission is independent of optimization level and debug settings.
//! None of the invalid modules should reach the bitcode reader.
use verum_codegen::llvm::{
    LlvmLoweringError, LoweringConfig, VbcToLlvmLowering,
    verum_llvm::{context::Context, memory_buffer::MemoryBuffer},
};

fn lowering(ctx: &Context) -> VbcToLlvmLowering<'_> {
    VbcToLlvmLowering::new(
        ctx,
        LoweringConfig::debug("call_abi").with_debug_info(false),
    )
}

fn reject(module: &mut VbcToLlvmLowering<'_>, fragments: &[&str]) {
    for roundtrip in [false, true] {
        let error = module.prepare_for_optimization(roundtrip).unwrap_err();
        let LlvmLoweringError::VerificationFailed(message) = error else {
            panic!("expected a verification error, got {error}");
        };
        for &fragment in fragments {
            assert!(
                message.contains(fragment),
                "missing {fragment} in {message}"
            );
        }
    }
}

#[test]
fn wrong_builder_operand_reports_caller_parameter_and_both_types_before_bitcode() {
    let ctx = Context::create();
    let mut native = lowering(&ctx);
    let module = native.module();
    let caller = module.add_function("entry", ctx.void_type().fn_type(&[], false), None);
    let target = module.add_function(
        "set_mode",
        ctx.void_type().fn_type(&[ctx.i32_type().into()], false),
        None,
    );
    let b = ctx.create_builder();
    b.position_at_end(ctx.append_basic_block(caller, "start"));
    // This is the producer shape that the reader rejects as "Invalid record".
    b.build_call(target, &[ctx.i64_type().const_zero().into()], "")
        .unwrap();
    b.build_return(None).unwrap();
    reject(
        &mut native,
        &["entry", "set_mode", "argument 1 expected i32, got i64"],
    );
}

fn from_ir<'ctx>(ctx: &'ctx Context, text: &str) -> VbcToLlvmLowering<'ctx> {
    let ir = MemoryBuffer::create_from_memory_range_copy(text.as_bytes(), "call_abi");
    let module = ctx.create_module_from_ir(ir).unwrap();
    // Opaque pointers permit an explicitly different call signature. A
    // structural verifier on its own cannot establish declaration identity.
    module.verify().expect("well formed LLVM IR");
    let mut native = lowering(ctx);
    native.replace_module(module);
    native
}

#[test]
fn opaque_pointer_calls_cannot_change_a_direct_declaration() {
    let ctx = Context::create();
    for (declaration, call, diagnostic) in [
        (
            "void @sink(i32)",
            "void @sink(i64 0)",
            "argument 1 expected i32, got i64",
        ),
        (
            "void @sink(i32)",
            "void @sink()",
            "expected 1 arguments, got 0",
        ),
        (
            "void @sink()",
            "void @sink(i32 0)",
            "expected 0 arguments, got 1",
        ),
        ("i32 @sink()", "i64 @sink()", "result expected i32, got i64"),
        (
            "void @sink(i32, ...)",
            "void (...) @sink()",
            "expected at least 1 arguments, got 0",
        ),
        (
            "void @sink(i32, ...)",
            "void (i64, ...) @sink(i64 1, ptr null)",
            "argument 1 expected i32, got i64",
        ),
        (
            "void @sink(i32, ...)",
            "void @sink(i32 1)",
            "declared void (i32, ...), called as void (i32)",
        ),
        (
            "fastcc void @sink(i32)",
            "void @sink(i32 1)",
            "calling convention expected",
        ),
    ] {
        let ir =
            format!("declare {declaration}\ndefine void @caller() {{ call {call}\n ret void }}");
        let mut native = from_ir(&ctx, &ir);
        reject(&mut native, &["caller", "sink", diagnostic]);
    }
}

#[test]
fn real_indirect_call_checks_its_own_signature() {
    let ctx = Context::create();
    let mut native = lowering(&ctx);
    let signature = ctx.void_type().fn_type(&[ctx.i32_type().into()], false);
    let caller = native.module().add_function(
        "indirect_entry",
        ctx.void_type()
            .fn_type(&[ctx.ptr_type(Default::default()).into()], false),
        None,
    );
    let target = caller.get_first_param().unwrap().into_pointer_value();
    let b = ctx.create_builder();
    b.position_at_end(ctx.append_basic_block(caller, "start"));
    b.build_indirect_call(signature, target, &[ctx.i64_type().const_zero().into()], "")
        .unwrap();
    b.build_return(None).unwrap();
    reject(
        &mut native,
        &[
            "indirect_entry",
            "<indirect>",
            "argument 1 expected i32, got i64",
        ],
    );
}

#[test]
fn variadic_tails_bundles_indirect_calls_and_invoke_edges_are_not_fixed_parameters() {
    let ctx = Context::create();
    let mut native = from_ir(
        &ctx,
        r#"
        declare i32 @log_event(i32, ...)
        declare fastcc void @notify(i32)
        declare i32 @personality(...)
        define void @entry(ptr %callback) personality ptr @personality {
        start:
            call i32 (i32, ...) @log_event(i32 1)
            call i32 (i32, ...) @log_event(i32 1, double 2.0, i64 3, ptr null)
            call fastcc void @notify(i32 4) [ "deopt"(i64 5) ]
            call void %callback(i64 6)
            call i32 (ptr, ...) %callback(ptr null, double 7.0)
            invoke fastcc void @notify(i32 8) to label %out unwind label %handler
        out:
            ret void
        handler:
            %exc = landingpad { ptr, i32 } cleanup
            resume { ptr, i32 } %exc
        }
    "#,
    );
    for roundtrip in [false, true] {
        native.prepare_for_optimization(roundtrip).unwrap();
        native.verify().unwrap();
        assert!(native.module().get_function("entry").is_some());
    }
}

#[test]
fn abi_checks_do_not_replace_structural_verification() {
    let ctx = Context::create();
    let mut native = lowering(&ctx);
    let f = native
        .module()
        .add_function("broken", ctx.void_type().fn_type(&[], false), None);
    ctx.append_basic_block(f, "unterminated");
    reject(&mut native, &["broken", "terminator"]);
}

#[test]
fn lowering_preserves_invalid_iterator_ir_for_early_diagnosis() {
    let ctx = Context::create();
    let mut native = lowering(&ctx);
    let name = "user.MapIntoIter.next";
    let f = native
        .module()
        .add_function(name, ctx.void_type().fn_type(&[], false), None);
    ctx.append_basic_block(f, "unterminated");
    let ast = verum_fast_parser::Parser::new("fn main() {}")
        .parse_module()
        .unwrap();
    let wire = verum_vbc::codegen::VbcCodegen::new()
        .compile_module(&ast)
        .unwrap();
    native.lower_module(&wire).unwrap();
    reject(&mut native, &[name, "terminator"]);
}
