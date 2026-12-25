//! A single portable image must lower to the selected machine's constants.
use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering, target_settings::TargetSettings};
use verum_fast_parser::Parser;
use verum_llvm::{context::Context, values::AnyValue};
use verum_vbc::{
    codegen::VbcCodegen, deserialize::deserialize_module_validated, serialize::serialize_module,
};

#[test]
fn lowering_uses_target_data_for_word_constants_and_preserves_fixed_widths() {
    let ast = Parser::new(
        r#"
        fn word_bits() -> Int { USize.BITS }
        fn lower() -> ISize { ISize.MIN }
        fn upper() -> ISize { ISize.MAX }
        fn width_limit() -> USize { USize.MAX }
        fn fixed() -> Int { UInt64.BITS }
    "#,
    )
    .parse_module()
    .unwrap();
    let image = VbcCodegen::new().compile_module(&ast).unwrap();
    let wire = serialize_module(&image).unwrap();
    let loaded = deserialize_module_validated(&wire).unwrap();
    for (triple, cpu) in [
        ("avr-unknown-none", "atmega328p"),
        ("msp430-none-elf", ""),
        ("thumbv7em-none-eabihf", "cortex-m4"),
        ("wasm32-unknown-unknown", ""),
        ("riscv64-unknown-elf", ""),
    ] {
        let settings = TargetSettings::resolve(Some(triple), Some(cpu), Some("")).unwrap();
        let bits = settings
            .machine()
            .unwrap()
            .get_target_data()
            .get_pointer_byte_size(None)
            * 8;
        let context = Context::create();
        let mut config = LoweringConfig::debug("declared_words")
            .with_debug_info(false)
            .with_target(settings.triple);
        config.target_cpu = settings.cpu;
        config.target_features = settings.features;
        let mut lowering = VbcToLlvmLowering::new(&context, config);
        lowering
            .lower_module(&loaded)
            .unwrap_or_else(|e| panic!("{triple}: {e}"));
        let module = lowering.into_module();
        module.verify().unwrap();
        let signed = i64::MAX >> (64 - bits);
        for (name, expected) in [
            ("word_bits", i64::from(bits)),
            ("lower", -signed - 1),
            ("upper", signed),
            ("width_limit", (u64::MAX >> (64 - bits)) as i64),
            ("fixed", 64),
        ] {
            let ir = module
                .get_function(name)
                .unwrap()
                .print_to_string()
                .to_string();
            assert!(
                ir.lines()
                    .any(|line| line.trim() == format!("ret i64 {expected}")),
                "{triple}: {ir}"
            );
        }
    }
}
