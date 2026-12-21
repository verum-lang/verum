//! Native AOT + Tier-0 parity verification for escaped `RandomU64`/`RandomFloat`
//! wire instructions and mixed 64/128-bit `UDiv`/`UMod` boundaries (T1960).
#![cfg(target_os = "macos")]

#[path = "support/source_image.rs"]
mod source_image;

use std::sync::Arc;
use verum_vbc::{
    FunctionId,
    bytecode::encode_instructions_with_fixup,
    deserialize::deserialize_module_validated,
    instruction::{BinaryIntOp, CompareOp, Instruction, Reg},
    interpreter::Interpreter,
    module::{Constant, FunctionDescriptor, VbcModule},
    serialize::serialize_module,
    types::{TypeId, TypeRef},
};

fn build_main_module(
    name: &str,
    register_count: u16,
    constants: Vec<Constant>,
    instructions: Vec<Instruction>,
) -> VbcModule {
    let mut module = VbcModule::new(name.to_string());
    module.constants = constants;
    module.header.constant_pool_count = module.constants.len() as u32;
    let mut bytecode = Vec::new();
    encode_instructions_with_fixup(&instructions, &mut bytecode);
    let fn_name = module.intern_string("main");
    let mut desc = FunctionDescriptor::new(fn_name);
    desc.id = FunctionId(0);
    desc.bytecode_offset = 0;
    desc.bytecode_length = bytecode.len() as u32;
    desc.register_count = register_count;
    desc.return_type = TypeRef::Concrete(TypeId::INT);
    desc.instructions = Some(instructions);
    module.bytecode = bytecode;
    module.add_function(desc);
    module
}

fn verify_both_tiers_exit_73(module: VbcModule) {
    let bytes = serialize_module(&module).expect("serialize");
    let wire = deserialize_module_validated(&bytes).expect("deserialize");
    for image in [module, wire.clone()] {
        let mut vm = Interpreter::new(Arc::new(image));
        let val = vm.execute_function(FunctionId(0)).expect("Tier-0 exec");
        assert_eq!(val.as_i64(), 73, "Tier-0 expected 73, got {val:?}");
    }
    let out = source_image::execute_module(wire, |_| {});
    assert_eq!(
        out.status.code(),
        Some(73),
        "Tier-1 AOT expected exit 73; stdout={}\nstderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
}

#[test]
fn random_u64_then_umod_and_random_float_match_across_tiers() {
    // r0 = RandomU64; r1 = 3; r2 = r0 umod r1 (in 0..3)
    // r3 = 10.0; r4 = 20.0; r5 = RandomFloat(r3, r4)
    // verify 0 <= r2 < 3 and 10.0 <= r5 < 20.0 -> return 73
    let module = build_main_module(
        "t1960_rng_parity",
        12,
        vec![
            Constant::Int(3),
            Constant::Float(10.0),
            Constant::Float(20.0),
            Constant::Int(0),
            Constant::Int(73),
            Constant::Int(11),
            Constant::Int(12),
        ],
        vec![
            Instruction::RandomU64 { dst: Reg(0) },
            Instruction::LoadK {
                dst: Reg(1),
                const_id: 0,
            },
            Instruction::BinaryI {
                op: BinaryIntOp::UMod,
                dst: Reg(2),
                a: Reg(0),
                b: Reg(1),
            },
            Instruction::LoadK {
                dst: Reg(6),
                const_id: 3,
            },
            Instruction::CmpI {
                op: CompareOp::Lt,
                dst: Reg(7),
                a: Reg(2),
                b: Reg(6),
            },
            Instruction::JmpIf {
                cond: Reg(7),
                offset: 12,
            },
            Instruction::CmpI {
                op: CompareOp::Ge,
                dst: Reg(7),
                a: Reg(2),
                b: Reg(1),
            },
            Instruction::JmpIf {
                cond: Reg(7),
                offset: 10,
            },
            Instruction::LoadK {
                dst: Reg(3),
                const_id: 1,
            },
            Instruction::LoadK {
                dst: Reg(4),
                const_id: 2,
            },
            Instruction::RandomFloat {
                dst: Reg(5),
                low: Reg(3),
                high: Reg(4),
            },
            Instruction::CmpF {
                op: CompareOp::Lt,
                dst: Reg(8),
                a: Reg(5),
                b: Reg(3),
            },
            Instruction::JmpIf {
                cond: Reg(8),
                offset: 7,
            },
            Instruction::CmpF {
                op: CompareOp::Ge,
                dst: Reg(8),
                a: Reg(5),
                b: Reg(4),
            },
            Instruction::JmpIf {
                cond: Reg(8),
                offset: 5,
            },
            Instruction::LoadK {
                dst: Reg(9),
                const_id: 4,
            },
            Instruction::Ret { value: Reg(9) },
            // pc 17: bad umod
            Instruction::LoadK {
                dst: Reg(9),
                const_id: 5,
            },
            Instruction::Ret { value: Reg(9) },
            // pc 19: bad float
            Instruction::LoadK {
                dst: Reg(9),
                const_id: 6,
            },
            Instruction::Ret { value: Reg(9) },
        ],
    );
    verify_both_tiers_exit_73(module);
}

#[test]
fn udiv_and_umod_wide_and_narrow_boundaries_match_across_tiers() {
    // Check in both Tier 0 and Tier 1 AOT:
    // 1. u64::MAX / 10 == 1_844_674_407_370_955_161 and u64::MAX % 10 == 5
    // 2. u128::MAX / u64::MAX == (1u128 << 64) + 1 (zero-extended narrow divisor!)
    // 3. ((1u128 << 64) + 7) % u64::MAX == 8
    let module = build_main_module(
        "t1960_unsigned_parity",
        16,
        vec![
            Constant::Int(u64::MAX as i64),                             // 0
            Constant::Int(10),                                          // 1
            Constant::Int(1_844_674_407_370_955_161u64 as i64),         // 2
            Constant::Int(5),                                           // 3
            Constant::Int128 { raw: u128::MAX, signed: false },         // 4
            Constant::Int128 { raw: (1u128 << 64) + 1, signed: false }, // 5
            Constant::Int128 { raw: (1u128 << 64) + 7, signed: false }, // 6
            Constant::Int128 { raw: 8, signed: false },                 // 7
            Constant::Int(73),                                          // 8
            Constant::Int(21),                                          // 9
        ],
        vec![
            Instruction::LoadK { dst: Reg(0), const_id: 0 },
            Instruction::LoadK { dst: Reg(1), const_id: 1 },
            Instruction::BinaryI { op: BinaryIntOp::UDiv, dst: Reg(2), a: Reg(0), b: Reg(1) },
            Instruction::LoadK { dst: Reg(3), const_id: 2 },
            Instruction::CmpI { op: CompareOp::Ne, dst: Reg(4), a: Reg(2), b: Reg(3) },
            Instruction::JmpIf { cond: Reg(4), offset: 18 },
            Instruction::BinaryI { op: BinaryIntOp::UMod, dst: Reg(2), a: Reg(0), b: Reg(1) },
            Instruction::LoadK { dst: Reg(3), const_id: 3 },
            Instruction::CmpI { op: CompareOp::Ne, dst: Reg(4), a: Reg(2), b: Reg(3) },
            Instruction::JmpIf { cond: Reg(4), offset: 14 },
            // 128-bit dividend / narrow 64-bit u64::MAX divisor
            Instruction::LoadK { dst: Reg(5), const_id: 4 },
            Instruction::BinaryI { op: BinaryIntOp::UDiv, dst: Reg(6), a: Reg(5), b: Reg(0) },
            Instruction::LoadK { dst: Reg(7), const_id: 5 },
            Instruction::CmpI { op: CompareOp::Ne, dst: Reg(4), a: Reg(6), b: Reg(7) },
            Instruction::JmpIf { cond: Reg(4), offset: 9 },
            // ((1<<64) + 7) % u64::MAX == 8
            Instruction::LoadK { dst: Reg(8), const_id: 6 },
            Instruction::BinaryI { op: BinaryIntOp::UMod, dst: Reg(9), a: Reg(8), b: Reg(0) },
            Instruction::LoadK { dst: Reg(10), const_id: 7 },
            Instruction::CmpI { op: CompareOp::Ne, dst: Reg(4), a: Reg(9), b: Reg(10) },
            Instruction::JmpIf { cond: Reg(4), offset: 4 },
            Instruction::LoadK { dst: Reg(11), const_id: 8 },
            Instruction::Ret { value: Reg(11) },
            // pc 22 (Wait: 5+18=23, 9+14=23, 14+9=23, 19+4=23 -> add Nop at pc 22!)
            Instruction::Nop,
            Instruction::LoadK { dst: Reg(11), const_id: 9 },
            Instruction::Ret { value: Reg(11) },
        ],
    );
    verify_both_tiers_exit_73(module);
}
