//! Exercise declaration-preserving lowering through the compressed VBC wire.
use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering};
use verum_fast_parser::Parser;
use verum_llvm::{context::Context, values::AnyValue};
use verum_vbc::{
    ArchiveBuilder,
    bytecode::{decode_instructions, jump_offsets_to_instr_indices},
    codegen::VbcCodegen,
};

#[test]
fn scalar_reinterpretation_is_bit_transport_and_preserves_binary32_nan_payloads() {
    let source = r#"
        fn f64_in(x: UInt64) -> Float64 { @intrinsic("bitcast", x) }
        fn f64_out(x: Float64) -> UInt64 { @intrinsic("bitcast", x) }
        fn f32_in(x: UInt32) -> Float32 { @intrinsic("bitcast", x) }
        fn f32_out(x: Float32) -> UInt32 { @intrinsic("bitcast", x) }
        fn typed_in(x: UInt32) -> Float32 { @intrinsic("f32_from_bits", x) }
        fn typed_out(x: Float32) -> UInt32 { @intrinsic("f32_to_bits", x) }
        fn as_signed(x: UInt16) -> Int16 { @intrinsic("bitcast", x) }
        fn as_unsigned(x: Int16) -> UInt16 { @intrinsic("bitcast", x) }
    "#;
    let ast = Parser::new(source).parse_module().unwrap();
    let module = VbcCodegen::new().compile_module(&ast).unwrap();
    let mut builder = ArchiveBuilder::new().with_compression();
    builder.add_module(&module.name, &module, &[]).unwrap();
    let mut module = builder.finish().load_module_by_index(0).unwrap();
    for f in &mut module.functions {
        let start = f.bytecode_offset as usize;
        let mut body =
            decode_instructions(&module.bytecode[start..start + f.bytecode_length as usize])
                .unwrap();
        jump_offsets_to_instr_indices(&mut body);
        f.instructions = Some(body);
    }
    let context = Context::create();
    let mut lowering = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("scalar").with_debug_info(false),
    );
    lowering.lower_module(&module).unwrap();
    lowering.module().verify().unwrap();
    let ir = |name| {
        lowering
            .module()
            .get_function(name)
            .unwrap()
            .print_to_string()
            .to_string()
    };
    for name in [
        "f64_in",
        "f64_out",
        "f32_in",
        "f32_out",
        "typed_in",
        "typed_out",
    ] {
        let body = ir(name);
        assert!(body.contains("bitcast "), "{name}: {body}");
        for forbidden in [
            "sitofp ",
            "uitofp ",
            "fptosi ",
            "fptoui ",
            "llvm.trap",
            "verum_panic",
        ] {
            assert!(!body.contains(forbidden), "{name}: {body}");
        }
        if !name.starts_with("f64") {
            assert!(
                body.contains("icmp ugt") && body.contains("select i1"),
                "{name}: {body}"
            );
        }
    }
    assert!(ir("as_signed").contains("ashr i64"));
    assert!(ir("as_unsigned").contains("lshr i64"));
}
