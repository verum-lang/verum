//! A source @const must observe the same ABI as the selected machine,
//! even when the folded output runs in a different (portable) VM.
use verum_ast::MetaValue;
use verum_compiler::{
    CompilerOptions, Session,
    meta::{
        MetaContext,
        const_lowering::{ConstLowering, ConstLoweringError},
        vbc_eval::vbc_eval_meta_expr,
    },
};
use verum_fast_parser::Parser;
use verum_vbc::{codegen::VbcCodegen, interpreter::Interpreter};

fn materialize(ctx: MetaContext) -> Result<verum_ast::Module, ConstLoweringError> {
    let mut module = Parser::new(
        r#"
        type Word is USize;
        type Words is [Word; 3];
        public fn folded_bits() -> Int { @const { USize.bits } }
        public fn folded_size() -> Int { @const { Word.size } }
        public fn folded_stride() -> Int { @const { Words.stride } }
        public fn folded_align() -> Int { @const { USize.alignment } }
        public fn folded_min() -> Int { @const { ISize.min } }
        public fn folded_max() -> Int { @const { ISize.max } }
    "#,
    )
    .parse_module()
    .unwrap();
    let mut pass = ConstLowering::new(ctx);
    pass.register("probe", &module)?;
    pass.lower("probe", &mut module)?;
    Ok(module)
}

fn check(ctx: &mut MetaContext, bits: i64, alignment: i64) {
    let module = materialize(ctx.clone()).unwrap();
    let image = VbcCodegen::new().compile_module(&module).unwrap();
    let mut vm = Interpreter::new(std::sync::Arc::new(image.clone()));
    let signed_max = i64::MAX >> (64 - bits);
    let signed_min = -signed_max - 1;
    for (name, expected) in [
        ("folded_bits", bits),
        ("folded_size", bits / 8),
        ("folded_stride", 3 * (bits / 8)),
        ("folded_align", alignment),
        ("folded_min", signed_min),
        ("folded_max", signed_max),
    ] {
        let id = image.find_function_by_name(name).unwrap();
        let value = vm.execute_function(id).unwrap();
        assert_eq!(
            value.try_as_i64(),
            Some(expected),
            "{name} with {bits} bits"
        );
    }

    // Exercise the optional VBC expression engine directly, without setting a
    // process-wide environment variable during parallel tests.
    let expression = Parser::new("USize.bits").parse_expr().unwrap();
    let expected = MetaValue::Int(i128::from(bits));
    assert_eq!(
        vbc_eval_meta_expr(ctx, &expression, expression.span, &[]).unwrap(),
        expected
    );
    let unsigned_max = (1_i128 << bits) - 1;
    for (name, min, max) in [
        ("ISize", i128::from(signed_min), i128::from(signed_max)),
        ("IntSize", i128::from(signed_min), i128::from(signed_max)),
        ("USize", 0, unsigned_max),
        ("UIntSize", 0, unsigned_max),
        ("UInt64", 0, i128::from(u64::MAX)),
    ] {
        for (property, value) in [("min", min), ("max", max)] {
            let expected = MetaValue::Int(value);
            let input = format!("{name}.{property}");
            let expr = Parser::new(&input).parse_expr().unwrap();
            let meta = ctx.ast_expr_to_meta_expr(&expr).unwrap();
            assert_eq!(
                ctx.eval_meta_expr(&meta).unwrap(),
                expected,
                "{input} on {bits}"
            );
            assert_eq!(
                vbc_eval_meta_expr(ctx, &expr, expr.span, &[]).unwrap(),
                expected,
                "{input} on {bits}"
            );
            let input = format!("type_{property}({name})");
            let expr = Parser::new(&input).parse_expr().unwrap();
            let meta = ctx.ast_expr_to_meta_expr(&expr).unwrap();
            assert_eq!(
                ctx.eval_meta_expr(&meta).unwrap(),
                expected,
                "{input} on {bits}"
            );
        }
    }
    let call = Parser::new("type_bits(USize)").parse_expr().unwrap();
    let meta = ctx.ast_expr_to_meta_expr(&call).unwrap();
    assert_eq!(ctx.eval_meta_expr(&meta).unwrap(), expected);
}

#[test]
#[cfg(feature = "aot")]
fn source_and_meta_engines_follow_the_selected_machine_across_rebinding() {
    let mut ctx = MetaContext::with_using_clause(&["MetaTypes".into()]);
    for (triple, cpu, bits) in [
        ("avr-unknown-none", Some("atmega328p"), 16),
        ("thumbv7em-none-eabi", Some("cortex-m4"), 32),
        ("riscv64-unknown-elf", None, 64),
        ("wasm32-unknown-unknown", None, 32),
        ("msp430-none-elf", None, 16),
    ] {
        let mut options = CompilerOptions::default().with_target(triple);
        options.target_cpu = cpu.map(Into::into);
        let session = Session::new(options);
        let layout = session.declaration_layout().unwrap().unwrap();
        ctx.set_session_target(&session);
        check(&mut ctx, bits, i64::from(layout.data_pointer().alignment()));
    }
    // Directly mutating public cfg must not authorize a cached ISA.
    ctx.target_config = verum_ast::cfg::TargetConfig::for_target("wasm32-unknown-unknown");
    let err = materialize(ctx).unwrap_err();
    assert!(
        err.to_string()
            .contains("differs from the configured session"),
        "{err}"
    );
}

#[test]
fn invalid_target_rejects_a_source_layout_instead_of_folding_portable_bits() {
    let mut ctx = MetaContext::new();
    ctx.set_session_target(&Session::new(
        CompilerOptions::default().with_target("mystery64-unknown-linux"),
    ));
    let err = materialize(ctx).unwrap_err();
    assert!(
        err.to_string().contains("unresolved target layout"),
        "{err}"
    );
}

#[test]
#[cfg(not(feature = "aot"))]
fn portable_bootstrap_only_when_no_machine_was_requested() {
    let mut ctx = MetaContext::with_using_clause(&["MetaTypes".into()]);
    ctx.set_session_target(&Session::new(CompilerOptions::default()));
    check(&mut ctx, 64, 8);
    let mut cpu = CompilerOptions::default();
    cpu.target_cpu = Some("generic".into());
    for options in [
        cpu,
        CompilerOptions::default().with_target("thumbv7em-none-eabi"),
    ] {
        ctx.set_session_target(&Session::new(options));
        let ty = Parser::new("USize").parse_type().unwrap();
        let err = ctx
            .eval_type_property(&ty, verum_ast::TypeProperty::Max)
            .unwrap_err();
        assert!(
            err.to_string()
                .contains("requires a verified machine layout"),
            "{err}"
        );
        let err = materialize(ctx.clone()).unwrap_err();
        assert!(
            err.to_string()
                .contains("requires a verified machine layout"),
            "{err}"
        );
    }
}
