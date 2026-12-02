//! Runtime type identity in source bytecode, a reloaded module and a linked image.
#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering, verum_llvm::context::Context};
use verum_fast_parser::Parser;
use verum_vbc::{
    Instruction as I, Reg, TypeId, Value, VbcModule, bytecode::encode_instructions_with_fixup,
    codegen::VbcCodegen, deserialize::deserialize_module_validated, interpreter::Interpreter,
    serialize::serialize_module,
};

fn compile(source: &str) -> VbcModule {
    let source = Parser::new(source).parse_module().expect("source grammar");
    VbcCodegen::new()
        .compile_module(&source)
        .expect("type-test bytecode")
}

fn reload(module: &VbcModule) -> VbcModule {
    deserialize_module_validated(&serialize_module(module).unwrap()).unwrap()
}

fn run_all(module: VbcModule) {
    let wire = reload(&module);
    for image in [module, wire.clone()] {
        let main = image.find_function_by_name("main").unwrap();
        let value = Interpreter::try_new_validated(image.into())
            .unwrap()
            .execute_function(main)
            .unwrap();
        assert_eq!(value.try_as_i64(), Some(73));
    }
    #[cfg(target_os = "macos")]
    source_image::run_module(wire, |_| {});
    #[cfg(not(target_os = "macos"))]
    {
        let wire = source_image::specialize(wire);
        let context = Context::create();
        let mut lowering = VbcToLlvmLowering::new(
            &context,
            LoweringConfig::debug("runtime_type").with_debug_info(false),
        );
        lowering.lower_module(&wire).unwrap();
        lowering.module().verify().unwrap();
    }
}

#[test]
fn scalar_and_nominal_values_match_their_actual_type() {
    run_all(compile(
        r#"
        type Quota is { limit: Int };
        type Audit is { limit: Int };
        fn main() -> Int {
            let number = match 1 { v is Bool => 0, v is Int => 1, _ => 0 };
            let unit = match () { v is () => 1, _ => 0 };
            let flag = match true { v is Int => 0, v is Bool => 2, _ => 0 };
            let fraction = match 1.5 { v is Float => 4, _ => 0 };
            let short = match "hi" { v is Text => 8, _ => 0 };
            let long = match "longer than seven bytes" { v is Text => 16, _ => 0 };
            let record = Quota { limit: 900 };
            let nominal = match record { v is Audit => 0, v is Quota => 42, _ => 0 };
            unit * number + flag + fraction + short + long + nominal
        }
    "#,
    ));
}

#[test]
fn a_control_flow_join_tests_the_executed_producer_even_when_the_operand_is_overwritten() {
    let mut image = compile(
        r#"
        fn selected(first: Bool) -> Int { 0 }
        fn main() -> Int {
            if selected(true) != 17 { return 1; }
            if selected(false) != 56 { return 2; }
            73
        }
    "#,
    );
    let select = image.find_function_by_name("selected").unwrap();
    let body = [
        I::JmpNot {
            cond: Reg(0),
            offset: 3,
        },
        I::LoadI {
            dst: Reg(1),
            value: 1,
        },
        I::Jmp { offset: 2 },
        I::LoadTrue { dst: Reg(1) },
        I::Mov {
            dst: Reg(2),
            src: Reg(1),
        },
        I::IsType {
            dst: Reg(2),
            value: Reg(2),
            type_id: TypeId::INT.0,
        },
        I::JmpNot {
            cond: Reg(2),
            offset: 3,
        },
        I::LoadI {
            dst: Reg(3),
            value: 17,
        },
        I::Ret { value: Reg(3) },
        I::LoadI {
            dst: Reg(3),
            value: 56,
        },
        I::Ret { value: Reg(3) },
    ];
    let function = image.get_function_mut(select).unwrap();
    function.register_count = 4;
    function.instructions = Some(body.into());
    image.bytecode.clear();
    for function in &mut image.functions {
        function.bytecode_offset = image.bytecode.len() as u32;
        function.bytecode_length = encode_instructions_with_fixup(
            function.instructions.as_ref().unwrap(),
            &mut image.bytecode,
        ) as u32;
    }
    run_all(image);
}

#[test]
fn the_vm_checks_boxed_nan_and_does_not_read_an_unowned_address_as_a_record_header() {
    let image = compile(
        r#"
        type Quota is { limit: Int };
        fn test(value: Float) -> Int {
            match value { v is Quota => 1, v is Float => 2, v is Unit => 4, _ => 3 }
        }
    "#,
    );
    for module in [image.clone(), reload(&image)] {
        let entry = module.find_function_by_name("test").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        #[repr(C, align(8))]
        struct Foreign([u32; 8]);
        let mut bytes = Foreign([0; 8]);
        bytes.0[0] = TypeId::FLOAT.0;
        let foreign = Value::from_ptr(bytes.0.as_mut_ptr());
        for (value, expected) in [
            (Value::from_f64(f64::NAN), 2),
            (foreign, 3),
            (Value::unit(), 4),
            (Value::nil(), 3),
        ] {
            assert_eq!(
                vm.execute_function_with_args(entry, &[value])
                    .unwrap()
                    .try_as_i64(),
                Some(expected)
            );
        }
    }
}

#[test]
fn an_erased_parameter_without_an_identity_cannot_authorize_a_native_type_test() {
    let module = compile(
        r#"
        type Service is protocol {};
        type Quota is { limit: Int };
        fn test(value: &dyn Service) -> Int {
            match value { v is Quota => 1, _ => 0 }
        }
    "#,
    );
    let wire = source_image::specialize(reload(&module));
    let context = Context::create();
    let mut lowering = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("erased_type_test").with_debug_info(false),
    );
    let error = lowering
        .lower_module(&wire)
        .expect_err("missing runtime witness");
    assert!(
        error.to_string().contains("requires runtime identity"),
        "{error}"
    );
}
