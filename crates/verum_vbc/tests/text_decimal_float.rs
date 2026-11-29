#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

use verum_vbc::interpreter::Interpreter;

#[test]
fn parses_decimal_text_at_binary64_precision() {
    let module = joined_task::module_with_units("text/text.vr", r#"
        module core.text.text;
        fn strict_number(text: Text) -> Float {
            match text.parse_float() { Result.Ok(n) => n, _ => panic("expected a decimal") }
        }
        fn valid_number(text: Text) -> Bool { text.parse_float() is Result.Ok(_) }
        fn prefix_number(text: Text) -> Float { text.to_float() }
    "#, &[
        ("base/protocols.vr", "ParseError ParseError.from_message"),
        ("base/mod.vr", "Text"),
        ("text/text.vr", "Text Text.as_bytes Text.parse_float Text.to_float small_decimal_magnitude"),
        ("intrinsics/runtime/text.vr", "text_as_bytes"),
    ]);
    let wire = verum_vbc::serialize::serialize_module(&module).unwrap();
    let decoded = verum_vbc::deserialize::deserialize_module_validated(&wire).unwrap();
    for (route, module) in [("source", module), ("wire", decoded)] {
        let strict = module.find_function_by_name("core.text.text.strict_number").unwrap();
        let prefix = module.find_function_by_name("core.text.text.prefix_number").unwrap();
        let valid = module.find_function_by_name("core.text.text.valid_number").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        vm.run_global_ctors().unwrap();
        for (entry, input, expected) in [
            (strict, "0.75", 0x3fe8_0000_0000_0000),
            (strict, "-.125", 0xbfc0_0000_0000_0000),
            (strict, "3.e+2", 0x4072_c000_0000_0000),
            (strict, "-0", 0x8000_0000_0000_0000),
            (prefix, "  +.75tail", 0x3fe8_0000_0000_0000),
            (prefix, "1e-", 0x3ff0_0000_0000_0000),
        ] {
            let text = vm.alloc_string(input).unwrap();
            let got = vm.execute_function_with_args(entry, &[text]).unwrap();
            assert_eq!(got.try_as_f64().unwrap().to_bits(), expected, "{route} {input}");
        }
        for input in ["", ".", " .75", ".75 ", "1e-", ".75tail"] {
            let text = vm.alloc_string(input).unwrap();
            let got = vm.execute_function_with_args(valid, &[text]).unwrap();
            assert_eq!(got.try_as_bool(), Some(false), "{route} {input:?}");
        }
    }
}
