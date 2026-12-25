//! Compare VM and lowered declarations with LLVM's own size and offset
//! operations. No host C layout or object-file bitness is an oracle here.
use serde::Deserialize;
use verum_ast::cfg::TargetConfig;
use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering, target_settings::TargetSettings};
use verum_common::{List, Text};
use verum_fast_parser::Parser;
use verum_llvm::{AddressSpace, context::Context, passes::PassBuilderOptions, values::AnyValue};
use verum_vbc::{
    codegen::{CodegenConfig, VbcCodegen},
    deserialize::deserialize_module_validated,
    interpreter::Interpreter,
    serialize::serialize_module,
    target::TargetCapabilities,
};

#[derive(Deserialize)]
struct Profile {
    triple: Text,
    #[serde(default)]
    cpu: Text,
    #[serde(default)]
    features: Text,
}

#[test]
fn sdk_profiles_match_machine_declaration_layouts() {
    let ast = Parser::new(
        r#"
        type Word is USize;
        type Callback is fn(Byte) -> Byte;
        type Address is &unsafe Byte;
        type Words is [Word; 3];
        @repr(C) type Header is { tag: Byte, data: [USize; 3], tick: UInt64 };
        fn measure<T>() -> Int { T.size }
        fn direct_probe() -> Int { USize.bits }
        fn generic_probe() -> Int { measure<Word>() }
        fn reference_probe() -> Int { Address.size }
        fn callback_probe() -> Int { Callback.size }
        fn stride_probe() -> Int { Words.stride }
        fn alignment_probe() -> Int { UInt64.alignment }
        fn offset_probe() -> Int { offset_of(Header, tick) }
        fn record_probe() -> Int { Header.size }
    "#,
    )
    .parse_module()
    .unwrap();
    let profiles: List<Profile> =
        serde_json::from_str(include_str!("../../../llvm/emission-profiles.json")).unwrap();
    assert!(!profiles.is_empty());
    let context = Context::create();
    for profile in profiles {
        let name = profile.triple.as_str();
        let settings = TargetSettings::resolve(
            Some(name),
            Some(profile.cpu.as_str()),
            Some(profile.features.as_str()),
        )
        .unwrap();
        let machine = settings
            .machine()
            .unwrap_or_else(|error| panic!("{name}: {error}"));
        let data = machine.get_target_data();
        let module = context.create_module("oracle");
        module.set_data_layout(&data.get_data_layout());
        // LLVMAddFunction places the declaration in the selected machine's
        // program address space, which can differ from the data address space.
        let function =
            module.add_function("callback", context.void_type().fn_type(&[], false), None);
        let code = function.as_global_value().as_pointer_value().get_type();
        let pointer = context.ptr_type(AddressSpace::default());
        let word = context.ptr_sized_int_type(&data, None);
        let record = context.struct_type(
            &[
                context.i8_type().into(),
                word.array_type(3).into(),
                context.i64_type().into(),
            ],
            false,
        );
        let expected = [
            ("direct_probe", data.get_store_size(&pointer) * 8),
            ("generic_probe", data.get_store_size(&pointer)),
            ("reference_probe", data.get_store_size(&pointer)),
            ("callback_probe", data.get_store_size(&code)),
            ("stride_probe", data.get_abi_size(&pointer.array_type(3))),
            (
                "alignment_probe",
                u64::from(data.get_abi_alignment(&context.i64_type())),
            ),
            ("offset_probe", data.offset_of_element(&record, 2).unwrap()),
            ("record_probe", data.get_abi_size(&record)),
        ];
        let layout = TargetSettings::machine_layout(&machine, &context).unwrap();
        assert_eq!(
            u32::from(layout.program_pointer().alignment()),
            data.get_abi_alignment(&code),
            "{name}"
        );
        assert_eq!(
            u32::from(layout.data_pointer().alignment()),
            data.get_abi_alignment(&pointer),
            "{name}"
        );
        let config = CodegenConfig::new("")
            .with_target(TargetConfig::for_target(name))
            .with_target_layout(Some(layout));
        let original = VbcCodegen::with_config(config)
            .compile_module(&ast)
            .unwrap_or_else(|error| panic!("{name}: {error}"));
        let wire = serialize_module(&original).unwrap();
        let image = deserialize_module_validated(&wire).unwrap();
        let mut vm = Interpreter::try_new_validated(image.clone().into()).unwrap();
        vm.state.config.target_capabilities = Some(
            TargetCapabilities {
                layout,
                triple: profile.triple.clone(),
                max_atomic_bits: 0,
                features: Default::default(),
            }
            .into(),
        );
        for (probe, value) in expected {
            let entry = image.find_function_by_name(probe).unwrap();
            let actual = vm.execute_function(entry).unwrap();
            assert_eq!(actual.try_as_i64(), Some(value as i64), "{name} {probe}");
        }
    }
}

#[test]
fn one_wire_function_lowers_to_distinct_native_constants() {
    let ast = Parser::new("fn word_bits() -> Int { USize.bits }")
        .parse_module()
        .unwrap();
    let image = VbcCodegen::new().compile_module(&ast).unwrap();
    let wire = serialize_module(&image).unwrap();
    let loaded = deserialize_module_validated(&wire).unwrap();
    for (triple, cpu) in [
        ("x86_64-unknown-linux-gnu", ""),
        ("thumbv7em-none-eabihf", "cortex-m4"),
    ] {
        let settings = TargetSettings::resolve(Some(triple), Some(cpu), Some("")).unwrap();
        let machine = settings.machine().unwrap();
        let bits = machine
            .get_target_data()
            .get_pointer_byte_size(None)
            * 8;
        let context = Context::create();
        let mut config = LoweringConfig::debug("declarations")
            .with_debug_info(false)
            .with_target(settings.triple);
        config.target_cpu = settings.cpu;
        config.target_features = settings.features;
        let mut lowering = VbcToLlvmLowering::new(&context, config);
        lowering
            .lower_module(&loaded)
            .unwrap_or_else(|error| panic!("{triple}: {error}"));
        let module = lowering.into_module();
        module.verify().unwrap();
        // Debug lowering retains virtual register slots. Promote the actual
        // stores and loads before checking the value reaching each return.
        module
            .run_passes("function(mem2reg)", &machine, PassBuilderOptions::create())
            .unwrap();
        module.verify().unwrap();
        let ir = module
            .get_function("word_bits")
            .unwrap()
            .print_to_string()
            .to_string();
        assert!(
            ir.lines()
                .any(|line| line.trim() == format!("ret i64 {bits}")),
            "{triple}: {ir}"
        );
    }
}

#[test]
fn foreign_word_parameters_and_results_use_target_width_and_declared_signedness() {
    let ast = Parser::new(
        r#"
        extern "C" {
            fn count_unsigned(input: USize) -> USize;
            fn count_signed(input: ISize) -> ISize;
        }
        fn unsigned_probe(input: Int) -> Int { unsafe { count_unsigned(input as USize) as Int } }
        fn signed_probe(input: Int) -> Int { unsafe { count_signed(input as ISize) as Int } }
    "#,
    )
    .parse_module()
    .unwrap();
    let image = VbcCodegen::new().compile_module(&ast).unwrap();
    for (triple, cpu, width) in [
        ("avr-unknown-none", "atmega328p", 16),
        ("msp430-none-elf", "", 16),
        ("thumbv7em-none-eabihf", "cortex-m4", 32),
        ("wasm32-unknown-unknown", "", 32),
        ("riscv64-unknown-elf", "", 64),
    ] {
        let context = Context::create();
        let mut config = LoweringConfig::debug("ffi_width")
            .with_debug_info(false)
            .with_target(triple);
        config.target_cpu = cpu.into();
        let mut lowering = VbcToLlvmLowering::new(&context, config);
        lowering
            .lower_module(&image)
            .unwrap_or_else(|error| panic!("{triple}: {error}"));
        let module = lowering.into_module();
        module.verify().unwrap();
        for (suffix, extend) in [("signed", "sext"), ("unsigned", "zext")] {
            let signature = module
                .get_function(&format!("count_{suffix}"))
                .unwrap()
                .get_type();
            let ty = context.custom_width_int_type(width);
            assert_eq!(signature.get_return_type(), Some(ty.into()), "{triple}");
            assert_eq!(
                signature.get_param_types(),
                [verum_llvm::types::BasicMetadataTypeEnum::from(ty)],
                "{triple}"
            );
            let body = module
                .get_function(&format!("{suffix}_probe"))
                .unwrap()
                .print_to_string()
                .to_string();
            if width < 64 {
                assert!(
                    body.contains(&format!("{extend} i{width} ")),
                    "{triple}: {body}"
                );
            }
        }
    }
}

#[test]
fn raw_callback_does_not_alias_program_and_data_addresses_on_avr() {
    let ast = Parser::new(
        r#"
        extern "C" { fn receive(callback: fn(Int) -> Int); }
        fn identity(x: Int) -> Int { x }
        fn probe() -> Int { unsafe { receive(identity); }; 0 }
    "#,
    )
    .parse_module()
    .unwrap();
    let image = VbcCodegen::new().compile_module(&ast).unwrap();
    let context = Context::create();
    let mut config = LoweringConfig::debug("harvard")
        .with_debug_info(false)
        .with_target("avr-unknown-none");
    config.target_cpu = "atmega328p".into();
    let mut lowering = VbcToLlvmLowering::new(&context, config);
    let failure = lowering.lower_module(&image).unwrap_err().to_string();
    assert!(
        failure.contains("separate program address space"),
        "{failure}"
    );
}
