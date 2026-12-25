//! A single portable image must lower to the selected machine's constants.
use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering, target_settings::TargetSettings};
use verum_fast_parser::Parser;
use verum_llvm::{context::Context, passes::PassBuilderOptions, values::AnyValue};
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
        fn signed_word(value: ISize) -> ISize { value }
        fn unsigned_word(value: USize) -> USize { value }
        fn forwarded() -> ISize { signed_word(lower()) }
        fn raw_input(value: *const Byte) -> Int { 7 }
    "#,
    )
    .parse_module()
    .unwrap();
    let image = VbcCodegen::new().compile_module(&ast).unwrap();
    let wire = serialize_module(&image).unwrap();
    let loaded = deserialize_module_validated(&wire).unwrap();
    use verum_vbc::types::{TypeId, TypeRef};
    for (name, declared) in [
        ("lower", TypeId::I64),
        ("upper", TypeId::I64),
        ("width_limit", TypeId::U64),
    ] {
        let function = loaded
            .get_function(loaded.find_function_by_name(name).unwrap())
            .unwrap();
        assert_eq!(
            function.return_type,
            TypeRef::Concrete(TypeId::PTR),
            "{name}"
        );
        assert_eq!(
            function.semantic_return,
            Some(TypeRef::Concrete(declared)),
            "{name}"
        );
    }
    for (triple, cpu) in [
        ("avr-unknown-none", "atmega328p"),
        ("msp430-none-elf", ""),
        ("thumbv7em-none-eabihf", "cortex-m4"),
        ("wasm32-unknown-unknown", ""),
        ("riscv64-unknown-elf", ""),
    ] {
        let settings = TargetSettings::resolve(Some(triple), Some(cpu), Some("")).unwrap();
        let machine = settings.machine().unwrap();
        let bits = machine.get_target_data().get_pointer_byte_size(None) * 8;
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
        // Debug lowering retains virtual register slots. Promote the actual
        // stores and loads before checking the value reaching each return.
        module
            .run_passes("function(mem2reg)", &machine, PassBuilderOptions::create())
            .unwrap();
        module.verify().unwrap();
        for name in ["signed_word", "unsigned_word"] {
            let function = module.get_function(name).unwrap();
            assert_eq!(
                function.get_type().get_return_type(),
                Some(context.i64_type().into()),
                "{triple} {name}"
            );
            assert_eq!(
                function
                    .get_first_param()
                    .unwrap()
                    .get_type()
                    .into_int_type(),
                context.i64_type(),
                "{triple} {name}"
            );
        }
        let raw = module.get_function("raw_input").unwrap();
        assert!(
            raw.get_first_param().unwrap().get_type().is_pointer_type(),
            "{triple}"
        );
        let forwarded = module.get_function("forwarded").unwrap();
        assert_eq!(
            forwarded.get_type().get_return_type(),
            Some(context.i64_type().into())
        );
        let body = forwarded.print_to_string().to_string();
        assert!(
            !body.contains("inttoptr") && !body.contains("ptrtoint"),
            "{triple}: {body}"
        );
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

#[test]
fn a_word_display_name_without_a_numeric_declaration_keeps_the_pointer_abi() {
    use verum_vbc::{
        bytecode,
        instruction::{Instruction, Reg},
        module::{FunctionDescriptor, FunctionId, VbcModule},
        types::{TypeId, TypeRef},
    };

    // An opaque address can have the same runtime carrier and even the
    // same display spelling. Only a retained scalar declaration authorizes
    // switching to the integer convention.
    let mut image = VbcModule::new("opaque".into());
    let mut descriptor = FunctionDescriptor::new(image.intern_string("null_address"));
    descriptor.id = FunctionId(0);
    descriptor.has_source_body = true;
    descriptor.register_count = 1;
    descriptor.return_type = TypeRef::Concrete(TypeId::PTR);
    descriptor.return_type_name = Some(image.intern_string("ISize"));
    for op in [
        Instruction::LoadI {
            dst: Reg(0),
            value: 0,
        },
        Instruction::Ret { value: Reg(0) },
    ] {
        bytecode::encode_instruction(&op, &mut image.bytecode);
    }
    descriptor.bytecode_length = image.bytecode.len() as u32;
    image.add_function(descriptor);
    image.header.function_table_count = 1;
    let wire = serialize_module(&image).unwrap();
    let loaded = deserialize_module_validated(&wire).unwrap();
    assert!(loaded.functions[0].semantic_return.is_none());

    let context = Context::create();
    let mut config = LoweringConfig::debug("opaque")
        .with_debug_info(false)
        .with_target("avr-unknown-none");
    config.target_cpu = "atmega328p".into();
    let mut lowering = VbcToLlvmLowering::new(&context, config);
    lowering.lower_module(&loaded).unwrap();
    let module = lowering.into_module();
    module.verify().unwrap();
    let function = module.get_function("null_address").unwrap();
    assert!(
        function
            .get_type()
            .get_return_type()
            .unwrap()
            .is_pointer_type()
    );
}

#[test]
fn specialized_word_values_use_integer_slots_without_retyping_addresses() {
    use verum_codegen::llvm::{RegisterType, TypeLowering};
    use verum_vbc::types::{CbgrTier, Mutability, TypeId, TypeRef};

    let context = Context::create();
    let types = TypeLowering::new(&context);
    for id in [TypeId::WORD_SIGNED, TypeId::WORD_UNSIGNED] {
        let word = TypeRef::Concrete(id);
        assert!(matches!(RegisterType::from_type_ref(&word), RegisterType::Int));
        assert_eq!(types.lower_type_ref(&word).unwrap(), context.i64_type().into());
        for tier in [CbgrTier::Tier0, CbgrTier::Tier1, CbgrTier::Tier2] {
            let address = TypeRef::reference(word.clone(), Mutability::Immutable, tier);
            assert!(types.lower_type_ref(&address).unwrap().is_pointer_type());
        }
    }
    assert!(matches!(RegisterType::from_type_id(TypeId::PTR), RegisterType::Pointer));
    assert!(types.lower_type_id(TypeId::PTR).unwrap().is_pointer_type());
}
