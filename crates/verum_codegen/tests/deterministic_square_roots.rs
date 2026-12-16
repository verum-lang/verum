//! Test deterministic roots against exact IEEE encodings across serialization.
#[cfg(target_os = "macos")]
#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;
#[allow(dead_code)]
#[path = "../../verum_vbc/tests/support/stdlib_client.rs"]
mod stdlib_client;

use verum_vbc::{
    Instruction, bytecode::decode_instructions, deserialize::deserialize_module_validated,
    instruction::MathSubOpcode, serialize::serialize_module,
};

#[test]
fn deterministic_roots_preserve_width_and_ieee_boundaries() {
    let client = r#"
        mount core.math.ieee754_deterministic.{sqrt, sqrtf};

        fn root64(x: UInt64) -> UInt64 {
            @intrinsic("f64_to_bits", sqrt(@intrinsic("f64_from_bits", x)))
        }
        fn root32(x: UInt32) -> UInt32 {
            @intrinsic("f32_to_bits", sqrtf(@intrinsic("f32_from_bits", x)))
        }
        fn main() -> Int {
            if root64(0) != 0 { return 1; }
            if root64(0x8000000000000000_u64) != 0x8000000000000000_u64 { return 2; }
            if root64(1) != 0x1e60000000000000_u64 { return 3; }
            if root64(0x4000000000000000_u64) != 0x3ff6a09e667f3bcd_u64 { return 4; }
            if root64(0x3ff0000000000001_u64) != 0x3ff0000000000000_u64 { return 5; }
            if root64(0x3ff0000000000002_u64) != 0x3ff0000000000001_u64 { return 6; }
            if root64(0x7ff0000000000000_u64) != 0x7ff0000000000000_u64 { return 7; }
            if (root64(0xbff0000000000000_u64) & 0x7fffffffffffffff_u64) <= 0x7ff0000000000000_u64 { return 8; }
            if root32(0) != 0 { return 11; }
            if root32(0x80000000_u32) != 0x80000000_u32 { return 12; }
            if root32(1) != 0x1a3504f3_u32 { return 13; }
            if root32(0x40000000_u32) != 0x3fb504f3_u32 { return 14; }
            if root32(0x3f800001_u32) != 0x3f800000_u32 { return 15; }
            if root32(0x3f800002_u32) != 0x3f800001_u32 { return 16; }
            if root32(0x7f800000_u32) != 0x7f800000_u32 { return 17; }
            if (root32(0xbf800000_u32) & 0x7fffffff_u32) <= 0x7f800000_u32 { return 18; }
            73
        }
    "#;
    let module = stdlib_client::module("math/ieee754_deterministic.vr sqrt sqrtf", client);
    let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    // Converting a wider result back to bits can hide a width error.
    for (name, op) in [
        ("sqrt", MathSubOpcode::SqrtF64),
        ("sqrtf", MathSubOpcode::SqrtF32),
    ] {
        let mut owners = wire.functions.iter().filter(|function| {
            wire.get_string(function.name)
                .and_then(|name| name.rsplit('.').next())
                == Some(name)
        });
        let function = owners.next().unwrap();
        assert!(owners.next().is_none());
        let start = function.bytecode_offset as usize;
        let end = start + function.bytecode_length as usize;
        let code = decode_instructions(&wire.bytecode[start..end]).unwrap();
        assert!(
            code.iter().any(|i| matches!(i,
            Instruction::MathExtended { sub_op, .. } if *sub_op == op as u8)),
            "{name}: {code:?}"
        );
    }
    for image in [module, wire.clone()] {
        let entry = image.find_function_by_name("main").unwrap();
        let mut vm = verum_vbc::interpreter::Interpreter::try_new_validated(image.into()).unwrap();
        let result = vm.execute_function(entry).unwrap();
        assert_eq!(result.try_as_i64(), Some(73));
    }
    for target in ["aarch64-unknown-linux-gnu", "x86_64-unknown-linux-gnu"] {
        use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering};
        let context = verum_llvm::context::Context::create();
        let config = LoweringConfig::debug("roots")
            .with_debug_info(false)
            .with_target(target);
        let mut lowering = VbcToLlvmLowering::new(&context, config);
        let mut image = wire.clone();
        for f in &mut image.functions {
            let start = f.bytecode_offset as usize;
            let end = start + f.bytecode_length as usize;
            let mut code = decode_instructions(&image.bytecode[start..end]).unwrap();
            verum_vbc::bytecode::jump_offsets_to_instr_indices(&mut code);
            f.instructions = Some(code);
        }
        lowering.lower_module(&image).unwrap();
        let lowered = lowering.module();
        lowered.verify().unwrap();
        for bits in ["f32", "f64"] {
            let name = format!("llvm.sqrt.{bits}");
            assert!(lowered.get_function(&name).is_some(), "missing {name}");
        }
    }
    #[cfg(target_os = "macos")]
    source_image::run_module(wire, |_| {});
}

// Generate the reference encodings independently by expressing each input in
// units of the minimum subnormal. For adjacent possible answers l and h in
// those same units, compare (l+h)^2 with 4*(x^2+y^2), or (l+h)^3 with
// 8*x*2^(2*(bias+fraction_bits-1)). At equality keep the even encoding.
#[test]
fn integer_root_rounding_survives_serialization_and_native_lowering() {
    let client = r#"
        mount core.math.ieee754_deterministic.{hypot, hypotf, cbrt, cbrtf};

        fn h64(x: UInt64, y: UInt64) -> UInt64 {
            @intrinsic("f64_to_bits", hypot(@intrinsic("f64_from_bits", x), @intrinsic("f64_from_bits", y)))
        }
        fn h32(x: UInt32, y: UInt32) -> UInt32 {
            @intrinsic("f32_to_bits", hypotf(@intrinsic("f32_from_bits", x), @intrinsic("f32_from_bits", y)))
        }
        fn c64(x: UInt64) -> UInt64 {
            @intrinsic("f64_to_bits", cbrt(@intrinsic("f64_from_bits", x)))
        }
        fn c32(x: UInt32) -> UInt32 {
            @intrinsic("f32_to_bits", cbrtf(@intrinsic("f32_from_bits", x)))
        }
        fn main() -> Int {
            if h64(0x8000000000000000_u64, 0) != 0 { return 1; }
            if h64(1, 1) != 1 { return 2; }
            if h64(0xfffffffffffff_u64, 0x10000000000000_u64) != 0x16a09e667f3bcc_u64 { return 3; }
            if h64(0x3ff0000000000000_u64, 0x3e50000000000000_u64) != 0x3ff0000000000000_u64 { return 4; }
            if h64(0x3e50000000000001_u64, 0xbff0000000000000_u64) != 0x3ff0000000000001_u64 { return 5; }
            // Scaled 3-4-5 triples exactly halfway between adjacent normal numbers.
            if h64(0x13333333333335_u64, 0x1999999999999c_u64) != 0x20000000000002_u64 { return 6; }
            if h64(0x1333333333333b_u64, 0x199999999999a4_u64) != 0x20000000000006_u64 { return 7; }
            if h64(0x7fefffffffffffff_u64, 0x7fefffffffffffff_u64) != 0x7ff0000000000000_u64 { return 8; }
            if h64(0x7ff8000000000000_u64, 0xfff0000000000000_u64) != 0x7ff0000000000000_u64 { return 9; }
            if h64(0x7ff0000000000001_u64, 0) != 0x7ff8000000000000_u64 { return 10; }
            if h32(0x80000000_u32, 0) != 0 { return 11; }
            if h32(1, 1) != 1 { return 12; }
            if h32(0x7fffff_u32, 0x800000_u32) != 0xb504f2_u32 { return 13; }
            if h32(0x99999f_u32, 0xccccd4_u32) != 0x1000004_u32 { return 14; }
            if h32(0x9999a5_u32, 0xccccdc_u32) != 0x100000a_u32 { return 15; }
            if h32(0x7f7fffff_u32, 0x7f7fffff_u32) != 0x7f800000_u32 { return 16; }
            if h32(0xff800000_u32, 0x7fc00000_u32) != 0x7f800000_u32 { return 17; }
            if h32(0x7f800001_u32, 0) != 0x7fc00000_u32 { return 18; }
            if c64(0x8000000000000000_u64) != 0x8000000000000000_u64 { return 21; }
            if c64(1) != 0x2990000000000000_u64 { return 22; }
            if c64(0xfffffffffffff_u64) != 0x2aa428a2f98d728a_u64 { return 23; }
            if c64(0x4000000000000000_u64) != 0x3ff428a2f98d728b_u64 { return 24; }
            if c64(0xc01fffffffffffff_u64) != 0xc000000000000000_u64 { return 25; }
            if c64(0x7fefffffffffffff_u64) != 0x554428a2f98d728b_u64 { return 26; }
            if c64(0xfff0000000000000_u64) != 0xfff0000000000000_u64 { return 27; }
            if c64(0x7ff7ffffffffffff_u64) != 0x7ff8000000000000_u64 { return 28; }
            if c32(0x80000000_u32) != 0x80000000_u32 { return 31; }
            if c32(1) != 0x26a14518_u32 { return 32; }
            if c32(0x7fffff_u32) != 0x2a7fffff_u32 { return 33; }
            if c32(0xc0000000_u32) != 0xbfa14518_u32 { return 34; }
            if c32(0x40ffffff_u32) != 0x40000000_u32 { return 35; }
            if c32(0x7f7fffff_u32) != 0x54cb2ff5_u32 { return 36; }
            if c32(0xff800000_u32) != 0xff800000_u32 { return 37; }
            if c32(0x7f800001_u32) != 0x7fc00000_u32 { return 38; }
            73
        }
    "#;
    let module = stdlib_client::module(
        "math/ieee754_deterministic.vr square_low square_high round_root hypot_magnitude cbrt_magnitude hypot hypotf cbrt cbrtf",
        client,
    );
    let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    for image in [module, wire.clone()] {
        let entry = image.find_function_by_name("main").unwrap();
        let mut vm = verum_vbc::interpreter::Interpreter::try_new_validated(image.into()).unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
    }
    #[cfg(target_os = "macos")]
    source_image::run_module(wire, |_| {});
}

#[test]
fn base_two_exponentials_agree_across_serialization_and_native_lowering() {
    check_exp_log_client(
        r#"
        fn main() -> Int {
            test_exp2_special_values();
            test_exp2_subnormal_rounding();
            test_exp2_overflow_and_fractions();
            test_exp2_adjacent_inputs_near_one();
            73
        }
        "#,
    );
}

#[test]
fn natural_exponentials_agree_across_serialization_and_native_lowering() {
    check_exp_log_client(
        r#"
        fn main() -> Int {
            test_exp_special_values();
            test_exp_rounding_near_one();
            test_exp_range_boundaries();
            test_exp_reduction_and_scale();
            test_exp_midpoints_and_samples();
            73
        }
        "#,
    );
}

#[test]
fn exponential_minus_one_agrees_across_serialization_and_native_lowering() {
    check_exp_log_client(
        r#"
        fn main() -> Int {
            test_expm1_special_values();
            test_expm1_cancellation();
            test_expm1_range_boundaries();
            test_expm1_reduction_and_rounding();
            73
        }
        "#,
    );
}

#[test]
fn logarithms_agree_across_serialization_and_native_lowering() {
    check_exp_log_client(
        r#"
        fn main() -> Int {
            test_log_special_values();
            test_log_range_and_powers();
            test_log_reduction_and_rounding();
            73
        }
        "#,
    );
}

fn check_exp_log_client(entry: &str) {
    let client = format!(
        "{}\n{entry}",
        include_str!("../../../core-tests/math/ieee754_deterministic/unit_test.vr")
    );
    let module = stdlib_client::module(
        "math/ieee754_deterministic.vr round_root exp2_digits exp2_fraction exp2_argument scaled_product exp2_series exp2_round scaled_round expm1_round exp_remainder exp_interval exp_magnitude exp expf exp2 exp2f expm1 expm1f log_fraction log_quotient log_interval log_magnitude log_result64 log_result32 ln lnf log2 log2f",
        &client,
    );
    let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    for image in [module, wire.clone()] {
        let entry = image.find_function_by_name("main").unwrap();
        let mut vm = verum_vbc::interpreter::Interpreter::try_new_validated(image.into()).unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
    }
    #[cfg(target_os = "macos")]
    source_image::run_module(wire, |_| {});
}
