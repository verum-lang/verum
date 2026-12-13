//! Test the public square roots against exact IEEE encodings across serialization.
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
