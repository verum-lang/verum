//! Scalar result declarations survive local binding and generic handoff.
#![cfg(feature = "codegen")]
use verum_fast_parser::Parser;
use verum_vbc::{Value, codegen::VbcCodegen, interpreter::Interpreter};

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

fn execute(source: &str, args: &[Value]) -> Value {
    let ast = Parser::new(source).parse_module().unwrap();
    let module = VbcCodegen::new().compile_module(&ast).unwrap();
    let module = verum_vbc::deserialize::deserialize_module(
        &verum_vbc::serialize::serialize_module(&module).unwrap(),
    )
    .unwrap();
    verum_vbc::validate::validate_module(&module).unwrap();
    let entry = module.find_function_by_name("inspect").unwrap();
    let mut vm = Interpreter::new(module.into());
    vm.run_global_ctors().unwrap();
    vm.execute_function_with_args(entry, args).unwrap()
}

#[test]
fn integer_arithmetic_retains_the_declared_result_through_local_and_generic_call() {
    let result = execute(
        "fn retain<T>(value:T)->T {value}
        fn inspect(count:Int,pos:Int)->Int {
            let remaining=count-pos;
            let rounded=(remaining+3)/4;
            retain(rounded)
        }",
        &[Value::from_i64(292), Value::from_i64(3)],
    );
    assert_eq!(result.try_as_i64(), Some(73));
}

#[test]
fn float_arithmetic_keeps_its_own_carrier() {
    let result = execute(
        "fn retain<T>(value:T)->T {value}
        fn inspect(count:Float,pos:Float)->Float {
            let remaining=count-pos;
            retain(remaining/4.0)
        }",
        &[Value::from_f64(300.0), Value::from_f64(8.0)],
    );
    assert_eq!(result.try_as_f64(), Some(73.0));
}

#[test]
fn logical_results_remain_boolean_across_callable_handoff() {
    let result = execute(
        "fn retain<T>(value:T)->T {value}
        fn inspect(value:Int)->Bool {let accepted=!(value<0) && value<100; retain(accepted)}",
        &[Value::from_i64(73)],
    );
    assert_eq!(result.try_as_bool(), Some(true));
}

#[test]
fn sized_bitwise_literals_retain_their_operand_width_in_aes_and_generic_calls() {
    let module = joined_task::module_from_units(
        "security/cipher/aes.vr xtime",
        "security/cipher/aes.vr",
        r#"
            fn identity<T>(value:T) -> T { value }
            fn combine(b:Byte) -> Byte {
                let high = 0x80 | b;
                let low = high & 0xFF;
                let flipped = 0x31 ^ low;
                identity(flipped)
            }
            fn inspect_masks() -> Int {
                if xtime(0x57_u8) != 0xAE_u8 || xtime(0xAE_u8) != 0x47_u8 { return 1; }
                if combine(0x06_u8) != 0xB7_u8 { return 2; }
                73
            }
        "#,
        &[],
    );
    joined_task::check_both_images(module, "core.security.cipher.aes.inspect_masks", 73);
}

#[test]
fn a_byte_copy_cannot_claim_a_wider_declared_operand_or_out_of_range_literal() {
    for operation in ["b & 0x100", "-1 | b", "b ^ 8_u16", "wider & b"] {
        let source = format!(
            "fn inspect(b:Byte, wider:UInt16)->Byte {{
                let value = {operation};
                if b != 0 {{ value }} else {{ 0_u8 }}
            }}"
        );
        let ast = Parser::new(&source).parse_module().unwrap();
        let error = VbcCodegen::new().compile_module(&ast).err().expect(&source);
        assert!(error.to_string().contains("retained source declaration"), "{source}: {error}");
    }
}

#[test]
fn overloaded_bitwise_calls_keep_their_declared_output() {
    let source = r#"
        type BitAnd<R = Self> is protocol { type Output; fn bitand(self, rhs:R)->Self.Output; };
        type Mask is { bits:Byte };
        type Flag is { set:Bool };
        implement BitAnd for Mask {
            type Output = Flag;
            fn bitand(self, rhs:Self)->Flag { Flag { set: (self.bits & rhs.bits) != 0 } }
        }
        fn combine<T:BitAnd<T, Output=Flag>>(left:T, right:T)->Flag {
            let selected = left & right;
            selected
        }
        fn inspect() -> Int {
            if combine(Mask { bits: 1 }, Mask { bits: 1 }).set { 73 } else { 0 }
        }
    "#;
    let ast = Parser::new(source).parse_module().unwrap();
    let module = VbcCodegen::new().compile_module(&ast).unwrap();
    joined_task::check_both_images(module, "inspect", 73);
}
