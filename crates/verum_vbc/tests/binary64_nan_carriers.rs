//! Register storage preserves NaN signs and signalling bits independently of VBC transport.
#[path = "fixtures/binary64_nan.rs"]
mod fixture;

use std::hash::{BuildHasher, BuildHasherDefault, DefaultHasher};
use verum_common::Set;
use verum_vbc::{
    FatRef, FunctionId, ThinRef, Value,
    deserialize::deserialize_module_validated,
    interpreter::{Interpreter, InterpreterError},
    module::Constant,
    serialize::serialize_module,
    types::TypeId,
    value::nanbox::{NAN_BITS, NAN_UNIT_HEADER, PAYLOAD_MASK, TAG_MASK, TAG_SHIFT},
};

#[test]
fn ieee_values_remain_disjoint_from_language_values_and_hash_keys() {
    let floating = [
        0x7ff0_0000_0000_0001,
        0xfff0_0000_0000_0001,
        0x7ff7_ffff_ffff_ffff,
        0xfff7_ffff_ffff_ffff,
        0x7ff8_0000_0000_0001,
        0xfff8_0000_0000_0001,
        0x7ff8_8000_0000_0001,
        0xfff8_8000_0000_0001,
        0xfffd_8000_0000_0042,
    ];
    let hasher = BuildHasherDefault::<DefaultHasher>::default();
    let mut values = Set::new();
    for bits in floating {
        let value = Value::from_f64(f64::from_bits(bits));
        assert!(values.insert(value));
        assert_eq!(value.try_as_f64().unwrap().to_bits(), bits);
        assert!(!value.is_ptr() && !value.is_int() && !value.is_cbgr_ref());
        assert_eq!(value.to_string(), "NaN");
        let copy = Value::from_bits(value.to_bits());
        assert_eq!(copy, value);
        assert_eq!(hasher.hash_one(copy), hasher.hash_one(value));
    }
    let tagged = [
        Value::nil(),
        Value::unit(),
        Value::from_bool(true),
        Value::from_i64(-17),
        Value::from_i64(i64::MAX),
        Value::from_i128_raw(u128::MAX),
        Value::from_small_string("abc").unwrap(),
        Value::from_function(FunctionId(7)),
        Value::from_type(TypeId::F64),
        Value::from_generator(23),
        Value::from_thin_ref(ThinRef::null()),
        Value::from_fat_ref(FatRef::null()),
        Value::cbgr_regref(37, 2, true),
        Value::from_bits(NAN_UNIT_HEADER | 1),
    ];
    for value in tagged {
        assert!(value.try_as_f64().is_none());
        assert!(!values.contains(&value));
        let float = Value::from_f64(f64::from_bits(value.bits()));
        assert_ne!(value, float);
        assert!(float.try_as_f64().unwrap().is_nan());
    }
    #[cfg(target_pointer_width = "64")]
    for addr in [1usize, (1 << 47) - 1, 1 << 47, (1 << 48) - 1] {
        let address = std::ptr::without_provenance_mut::<u8>(addr);
        let pointer = Value::from_ptr(address);
        let float = Value::from_f64(f64::from_bits(pointer.bits()));
        assert!(float.is_nan_float() && !float.is_ptr());
        assert_eq!(float.as_f64().to_bits(), pointer.bits());
        assert_eq!(pointer.as_ptr(), address);
    }
}

#[test]
fn register_encoding_preserves_sign_and_the_documented_fraction_bits_for_every_tag() {
    for sign in [0, 1 << 63] {
        for tag in 0..8 {
            for low in [0, 1, (1 << 47) - 1, 1 << 47, PAYLOAD_MASK] {
                let bits = sign | NAN_BITS | (tag << TAG_SHIFT) | low;
                let value = Value::from_f64(f64::from_bits(bits));
                let encoded_by_tag = sign == 0 || tag == 7 || (tag == 0 && low < 1 << 47);
                let actual = value.as_f64().to_bits();
                assert_eq!(actual & !TAG_MASK, bits & !TAG_MASK, "0x{bits:016x}");
                if !encoded_by_tag || tag == 0 {
                    assert_eq!(actual, bits);
                }
                assert_eq!(value.is_nan_float(), encoded_by_tag, "0x{bits:016x}");
                assert!(!value.is_ptr() && !value.is_bool() && !value.is_int());
            }
        }
    }
}

#[test]
fn execution_checks_exactness_when_a_wire_value_enters_a_register() {
    let cases = [
        (0x8000_0000_0000_0000, true),
        (0x7ff0_0000_0000_0000, true),
        (0xfff0_0000_0000_0000, true),
        (0x3ff0_0000_0000_0000, true),
        (0x7ff0_0000_0000_0001, true),
        (0xfff4_0000_0000_0001, true),
        (0x7ff8_0000_0000_0042, true),
        (0xfff8_0000_0000_0042, true),
        (0xfffd_8000_0000_0042, true),
        (0x7ffd_8000_0000_0042, false),
        (0x7fff_ffff_ffff_ffff, false),
        (0xffff_0000_0000_0001, false),
    ];
    let patterns: verum_common::List<_> = cases.iter().map(|&(bits, _)| bits).collect();
    let source = fixture::module(&patterns);
    let wire = deserialize_module_validated(&serialize_module(&source).unwrap()).unwrap();
    for module in [source, wire] {
        for (index, &(bits, _)) in cases.iter().enumerate() {
            let Constant::Float(value) = module.constants[index] else {
                panic!("expected float")
            };
            assert_eq!(value.to_bits(), bits);
        }
        let module = std::sync::Arc::new(module);
        let mut vm = Interpreter::try_new_validated(module.clone()).unwrap();
        let idle = module.find_function_by_name("without_float").unwrap();
        assert_eq!(vm.execute_function(idle).unwrap().try_as_i64(), Some(73));
        for (index, &(bits, exact)) in cases.iter().enumerate() {
            for (load, operation) in [
                ("pool", "LoadConst"),
                ("immediate", "LoadF"),
                ("bitcast", "F64FromBits"),
            ] {
                let entry = module
                    .find_function_by_name(&format!("{load}_{index}"))
                    .unwrap();
                let result = vm.execute_function(entry);
                if exact {
                    assert_eq!(result.unwrap().as_i64() as u64, bits, "{operation}");
                } else {
                    let InterpreterError::UnsupportedRuntimeOperation {
                        operation: reported,
                        reason,
                    } = result.unwrap_err()
                    else {
                        panic!("expected register-limit diagnostic")
                    };
                    assert_eq!(reported.as_str(), operation);
                    assert!(reason.contains(&format!("0x{bits:016x}")));
                }
            }
        }
    }
}

#[cfg(feature = "ffi")]
#[test]
fn scalar_ffi_preserves_representable_nan_bits_in_both_directions() {
    use verum_vbc::ffi::{CTypeRuntime, Marshaller};
    let mut marshaller = Marshaller::new();
    for bits in [
        0x7ff0_0000_0000_0001,
        0xfff4_0000_0000_0011,
        0x7ff8_0000_0000_1234,
        0xfff8_0000_0000_1234,
        0xfffd_0000_0000_1234,
    ] {
        let value = marshaller.c_to_value(bits, CTypeRuntime::F64).unwrap();
        assert_eq!(
            marshaller.value_to_c(value, CTypeRuntime::F64).unwrap(),
            bits
        );
    }
}

#[test]
fn script_globals_retain_nan_sign_and_signalling_bits_across_the_vm() {
    use verum_vbc::interpreter::script_engine::{ScriptEngine, ScriptValueOwned};
    let module = std::sync::Arc::new(fixture::module(&[]));
    let mut engine = ScriptEngine::new();
    for bits in [
        0x7ff0_0000_0000_0001,
        0xfff4_0000_0000_0001,
        0x7ff8_0000_0000_0042,
        0xfff8_0000_0000_0042,
    ] {
        engine.set_global("nan", ScriptValueOwned::Float(f64::from_bits(bits)));
        let outcome = engine.run_to_outcome(module.clone(), "without_float", &[]);
        assert!(outcome.is_ok(), "{:?}", outcome.error_message());
        let Some(ScriptValueOwned::Float(value)) = engine.get_global("nan") else {
            panic!("expected binary64 script global")
        };
        assert_eq!(value.to_bits(), bits);
    }
}
