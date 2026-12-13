//! The selected scalar width and observed accesses must survive VBC lowering.
use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering};
use verum_fast_parser::Parser;
use verum_llvm::{context::Context, values::AnyValue};
use verum_vbc::codegen::{CodegenConfig, VbcCodegen};

#[test]
fn volatile_blocks_are_guarded_scalar_loops_on_both_native_targets() {
    let source = r#"
        fn move_words(p: *const UInt32, q: *mut UInt32, n: USize) {
            unsafe { @intrinsic("volatile_copy", p, q, n); }
        }
        fn fill_words(p: *mut UInt16, x: UInt16, n: USize) {
            unsafe { @intrinsic("volatile_set", p, x, n); }
        }
    "#;
    let ast = Parser::new(source).parse_module().unwrap();
    let module = VbcCodegen::with_config(CodegenConfig::default().with_strict_codegen())
        .compile_module(&ast)
        .unwrap();
    for target in ["x86_64-unknown-linux-gnu", "aarch64-unknown-linux-gnu"] {
        let context = Context::create();
        let lower = |m: &verum_vbc::VbcModule| {
            let mut backend = VbcToLlvmLowering::new(
                &context,
                LoweringConfig::debug("blocks")
                    .with_debug_info(false)
                    .with_target(target),
            );
            backend.lower_module(m)?;
            Ok::<_, verum_codegen::llvm::LlvmLoweringError>(backend.into_module())
        };
        let ir = lower(&module).unwrap();
        ir.verify().unwrap();
        for (name, width, loads) in [("move_words", "i32", 1), ("fill_words", "i16", 0)] {
            let body = ir.get_function(name).unwrap().print_to_string().to_string();
            assert_eq!(body.matches("load volatile").count(), loads, "{body}");
            assert_eq!(body.matches("store volatile").count(), 1, "{body}");
            assert!(body.contains(&format!("store volatile {width}")), "{body}");
            if loads != 0 {
                assert!(
                    body.contains("load volatile i32") && body.contains("volatile_backward"),
                    "{body}"
                );
            }
            assert!(
                body.contains("llvm.objectsize") && body.contains("volatile_count_fits"),
                "{body}"
            );
            assert!(
                body.contains("volatile_empty") && body.contains("llvm.trap"),
                "{body}"
            );
            assert!(
                !body.contains("llvm.memcpy") && !body.contains("llvm.memset"),
                "{body}"
            );
        }
        let mut old = module.clone();
        old.header.version_minor = verum_vbc::format::VOLATILE_BLOCK_VERSION - 1;
        assert!(lower(&old).is_err());
    }
}
