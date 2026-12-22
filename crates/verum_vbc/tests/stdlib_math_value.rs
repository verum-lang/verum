//! Compare the Verum word codec with the actual VBC NaN-box representation.
//! Probes are members of the owner module. Importing methods on an alias is
//! a separate compiler boundary and is not exercised by this test.
#![cfg(feature = "codegen")]

#[path = "support/selected_stdlib.rs"]
pub mod selected_stdlib;

use verum_ast::FileId;
use verum_fast_parser::FastParser;
use verum_vbc::{
    Value,
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    deserialize::deserialize_module_validated,
    interpreter::Interpreter,
    serialize::serialize_module,
};

#[test]
fn math_value_words_follow_vbc_in_source_and_wire_images() {
    let floats =
        selected_stdlib::source_unit("intrinsics/float.vr", "f64_from_bits f64_to_bits", 0);
    let mut owner = selected_stdlib::source_unit(
        "math/internal.vr",
        "mount:f64_from_bits mount:f64_to_bits Value ValueTag VALUE_TAG_MASK VALUE_BOOL VALUE_UNIT \
         boxed_nan overlaps_value_header Value.from_bool Value.from_float Value.from_ptr \
         Value.tag Value.to_float_unchecked VALUE_INT VALUE_PAYLOAD IntegerValue \
         Value.from_int IntegerValue.to_int",
        1,
    );
    let probes = r#"
public fn encode_flag(x: Bool) -> U64 {
    let word = Value.from_bool(x);
    assert(word.tag() is ValueTag.TagBool);
    word
}
public fn encode_integer(n: I64) -> U64 {
    let encoded = Value.from_int(n);
    assert(encoded.to_int() == n);
    match encoded {
        IntegerValue.InlineInt(word) => word,
        IntegerValue.WideInt(payload) => {
            assert(payload == n);
            0_u64
        }
    }
}
public fn decode_inline(word: U64) -> I64 {
    let encoded: IntegerValue = IntegerValue.InlineInt(word);
    encoded.to_int()
}
public fn encode_number(x: Float) -> U64 {
    let word = Value.from_float(x);
    assert(word.tag() is ValueTag.TagFloat);
    assert(f64_to_bits(word.to_float_unchecked()) == f64_to_bits(x));
    word
}
public fn encode_address(address: USize) -> U64 {
    let word = Value.from_ptr(address);
    if address == 0 { assert(word.tag() is ValueTag.TagNull); }
    else { assert(word.tag() is ValueTag.TagPointer); }
    word
}
public fn inspect_word(word: Value) -> Int {
    match word.tag() {
        ValueTag.TagFloat => 0,
        ValueTag.TagInt => 1,
        ValueTag.TagBool => 2,
        ValueTag.TagNull => 3,
        ValueTag.TagUnit => 4,
        ValueTag.TagPointer => 5,
        ValueTag.TagString => 6,
        ValueTag.TagObject => 7,
    }
}
"#;
    let client = FastParser::new()
        .parse_module_str(probes, FileId::new(3))
        .unwrap();
    owner.items.extend(client.items);
    let inputs = [&floats, &owner];
    let mut compiler = VbcCodegen::with_config(CodegenConfig::new(""));
    compiler.initialize();
    compiler.collect_unit_declarations(&inputs).unwrap();
    compiler.resolve_pending_imports();
    compiler
        .compile_unit_items(&inputs, ItemFailurePolicy::Strict)
        .unwrap();
    let mut source = compiler.finalize_module().unwrap();
    source.resolve_protocol_dispatch();
    let wire = deserialize_module_validated(&serialize_module(&source).unwrap()).unwrap();
    for (tier, image) in [("source", source), ("wire", wire)] {
        let [
            encode_flag,
            encode_number,
            encode_address,
            inspect,
            encode_integer,
            decode_inline,
        ] = [
            "encode_flag",
            "encode_number",
            "encode_address",
            "inspect_word",
            "encode_integer",
            "decode_inline",
        ]
        .map(|name| {
            image
                .find_function_by_name(&format!("core.math.internal.{name}"))
                .unwrap()
        });
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        vm.run_global_ctors().unwrap();
        for n in [
            i64::MIN,
            -(1_i64 << 47) - 1,
            -(1_i64 << 47),
            -1,
            0,
            1,
            (1_i64 << 47) - 1,
            1_i64 << 47,
            i64::MAX,
        ] {
            let input = Value::from_i64(n);
            let encoded = vm
                .execute_function_with_args(encode_integer, &[input])
                .unwrap();
            let expected = if (-(1_i64 << 47)..(1_i64 << 47)).contains(&n) {
                input.to_bits()
            } else {
                0
            };
            assert_eq!(encoded.try_as_i64(), Some(expected as i64), "{tier}: {n}");
        }
        for bits in [
            Value::from_bool(true).to_bits(),
            Value::from_i64(i64::MAX).to_bits(),
            Value::from_f64(-0.0).to_bits(),
            0x7ff8_d000_0000_0000,
        ] {
            let error = vm
                .execute_function_with_args(decode_inline, &[Value::from_i64(bits as i64)])
                .expect_err("only a signed inline integer may be decoded without an owner");
            assert!(
                error.to_string().contains("expected an inline VBC integer"),
                "{tier}: {error}"
            );
        }
        for flag in [false, true] {
            let input = Value::from_bool(flag);
            let result = vm
                .execute_function_with_args(encode_flag, &[input])
                .unwrap();
            assert_eq!(
                result.try_as_i64(),
                Some(input.to_bits() as i64),
                "{tier}: {flag}"
            );
        }
        for bits in [
            0,
            (-0.0_f64).to_bits(),
            1,
            (-19.5_f64).to_bits(),
            f64::INFINITY.to_bits(),
            f64::NEG_INFINITY.to_bits(),
            0x7ff0_0000_0000_0023,
            0x7ff8_0000_0000_0123,
            0xfff8_0000_0000_0001,
            0xfff8_7fff_ffff_ffff,
            0xfff8_8000_0000_0000,
            0xfffa_0000_0000_0123,
            0x7ffa_0000_0000_0001,
        ] {
            let input = Value::from_f64(f64::from_bits(bits));
            let result = vm
                .execute_function_with_args(encode_number, &[input])
                .unwrap();
            assert_eq!(
                result.try_as_i64(),
                Some(input.to_bits() as i64),
                "{tier}: {bits:x}"
            );
        }
        // Compare a live allocation with the VM constructor. Synthetic
        // boundary addresses stay integers throughout the test.
        let mut byte = 0u8;
        let ptr = std::ptr::addr_of_mut!(byte);
        for (address, expected) in [
            (0, Value::nil().to_bits()),
            (ptr as i64, Value::from_ptr(ptr).to_bits()),
            (0x1234, 0x7ff8_0000_0000_1234),
            ((1 << 47) - 1, 0x7ff8_7fff_ffff_ffff),
            (1 << 47, 0xfff8_0000_0000_0000),
            ((1 << 48) - 1, 0xfff8_7fff_ffff_ffff),
        ] {
            let result = vm
                .execute_function_with_args(encode_address, &[Value::from_i64(address)])
                .unwrap();
            assert_eq!(
                result.try_as_i64(),
                Some(expected as i64),
                "{tier}: {address:x}"
            );
        }
        // These are integer data, never forged VM pointers or indexed handles.
        for (bits, expected) in [
            (Value::from_f64(f64::NAN).to_bits(), 0),
            (0xfffa_0000_0000_0001, 0),
            (Value::from_i64(-7).to_bits(), 1),
            (Value::from_i64(i64::MAX).to_bits(), 1),
            (0x7ff8_d000_0000_0001, 1),
            (Value::from_bool(true).to_bits(), 2),
            (Value::nil().to_bits(), 3),
            (Value::unit().to_bits(), 4),
            (0x7ff8_0000_0000_0001, 5),
            (0xfff8_0000_0000_0000, 5),
            (Value::from_small_string("short").unwrap().to_bits(), 6),
            (Value::cbgr_regref(0, 1, false).to_bits(), 7),
            (0x7ff8_e000_0000_0001, 7),
            (0x7ff8_a000_0000_0001, 7),
        ] {
            let result = vm
                .execute_function_with_args(inspect, &[Value::from_i64(bits as i64)])
                .unwrap();
            assert_eq!(result.try_as_i64(), Some(expected), "{tier}: {bits:x}");
        }
        let error = vm
            .execute_function_with_args(encode_address, &[Value::from_i64(1 << 48)])
            .unwrap_err();
        assert!(
            error
                .to_string()
                .contains("VBC requires a representable 48-bit address"),
            "{tier}: {error}"
        );
    }
}
