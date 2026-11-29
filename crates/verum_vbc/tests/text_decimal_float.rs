#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

use verum_vbc::interpreter::Interpreter;

/// Exact decimal expansion for constructing midpoints without binary rounding.
fn scaled_integer(value: u64, base: u8, power: usize) -> String {
    let mut digits: verum_common::List<_> =
        value.to_string().bytes().rev().map(|digit| digit - b'0').collect();
    for _ in 0..power {
        let mut carry = 0;
        for digit in &mut digits {
            let next = *digit * base + carry;
            *digit = next % 10;
            carry = next / 10;
        }
        if carry != 0 { digits.push(carry); }
    }
    digits.iter().rev().map(|digit| char::from(b'0' + digit)).collect()
}

#[test]
fn parses_decimal_text_at_binary64_precision() {
    let module = joined_task::module_from_units(&joined_task::probe_source("text_decimal_float.symbols"), "text/text.vr", r#"
        module core.text.text;
        fn strict_number(text: Text) -> Float {
            match text.parse_float() { Result.Ok(n) => n, _ => panic("expected a decimal") }
        }
        fn valid_number(text: Text) -> Bool { text.parse_float() is Result.Ok(_) }
        fn prefix_number(text: Text) -> Float { text.to_float() }
        fn optional_number(text: Text) -> Float {
            match text.try_to_float() { Maybe.Some(n) => n, _ => panic("expected a decimal") }
        }
    "#, &[]);
    let wire = verum_vbc::serialize::serialize_module(&module).unwrap();
    let decoded = verum_vbc::deserialize::deserialize_module_validated(&wire).unwrap();
    for (route, module) in [("source", module), ("wire", decoded)] {
        let strict = module.find_function_by_name("core.text.text.strict_number").unwrap();
        let prefix = module.find_function_by_name("core.text.text.prefix_number").unwrap();
        let valid = module.find_function_by_name("core.text.text.valid_number").unwrap();
        let optional = module.find_function_by_name("core.text.text.optional_number").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        vm.run_global_ctors().unwrap();
        for (entry, input, expected) in [
            (strict, "0.75", 0x3fe8_0000_0000_0000),
            (strict, "-.125", 0xbfc0_0000_0000_0000),
            (strict, "3.e+2", 0x4072_c000_0000_0000),
            (strict, "-0", 0x8000_0000_0000_0000),
            (prefix, "  +.75tail", 0x3fe8_0000_0000_0000),
            (prefix, "1e-", 0x3ff0_0000_0000_0000),
            (strict, "5e-324", 1),
            (strict, "2e-324", 0),
            (strict, "-1e-9999999999999999999999", 1_u64 << 63),
            (strict, "0e9999999999999999999999", 0),
            (strict, "2.2250738585072014e-308", 0x0010_0000_0000_0000),
            (strict, "2.225073858507201e-308", 0x000f_ffff_ffff_ffff),
            (strict, "1.7976931348623157e308", 0x7fef_ffff_ffff_ffff),
            (strict, "1.7976931348623159e308", 0x7ff0_0000_0000_0000),
            (strict, "1.00000000000000011102230246251565404236316680908203125", 0x3ff0_0000_0000_0000),
            (strict, "1.00000000000000011102230246251565404236316680908203126", 0x3ff0_0000_0000_0001),
            (strict, "1.00000000000000033306690738754696212708950042724609375", 0x3ff0_0000_0000_0002),
            (optional, " 5e-324\t", 1),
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
        let significant = scaled_integer(1, 5, 1075);
        let midpoint = format!("0.{}{significant}", "0".repeat(1075 - significant.len()));
        let mut below = midpoint.clone();
        assert_eq!(below.pop(), Some('5'));
        below.push('4');
        let overflow = scaled_integer((1_u64 << 54) - 1, 2, 970);
        let mut previous = overflow.clone();
        assert_eq!(previous.pop(), Some('2'));
        previous.push('1');
        for (input, bits) in [
            (below, 0),
            (midpoint.clone(), 0),
            (format!("{midpoint}{}1", "0".repeat(1000)), 1),
            (previous, f64::MAX.to_bits()),
            (overflow, f64::INFINITY.to_bits()),
            (format!("0.{}1e5001", "0".repeat(5000)), 1.0_f64.to_bits()),
            (format!("1{}e-5000", "0".repeat(5000)), 1.0_f64.to_bits()),
        ] {
            let text = vm.alloc_string(&input).unwrap();
            let got = vm.execute_function_with_args(strict, &[text]).unwrap();
            assert_eq!(got.try_as_f64().unwrap().to_bits(), bits, "{route} {input}");
        }
        for coefficient in ["1234567890123456789", "9007199254740993", "86420975318642097531"] {
            for scale in [-342, -310, -50, -21, 0, 39, 288] {
                let input = format!("{coefficient}e{scale}");
                let text = vm.alloc_string(&input).unwrap();
                let got = vm.execute_function_with_args(strict, &[text]).unwrap();
                assert_eq!(got.try_as_f64().unwrap().to_bits(), input.parse::<f64>().unwrap().to_bits(), "{route} {input}");
            }
        }
    }
}
