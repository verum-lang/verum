//! Wire-envelope RNG (`Instruction::RandomU64`/`RandomFloat`) and checked
//! mixed inline/boxed/128-bit unsigned arithmetic (`UDiv`/`UMod`) tests (T1960).
use std::sync::Arc;
use verum_vbc::{
    FunctionId,
    bytecode::{decode_instruction, encode_instruction},
    deserialize::deserialize_module_validated,
    instruction::{
        BinaryIntOp, Instruction, Opcode, Reg, TENSOR_EXT_ESCAPE_SUB_OP, TensorExtSubOpcode,
        TensorSubOpcode,
    },
    interpreter::{Interpreter, InterpreterError},
    module::{ConstId, Constant, FunctionDescriptor, VbcModule},
    serialize::serialize_module,
    types::{TypeId, TypeRef},
    value::Value,
};

fn build_single_fn_module(
    name: &str,
    register_count: u16,
    constants: Vec<Constant>,
    instructions: Vec<Instruction>,
) -> VbcModule {
    let mut module = VbcModule::new(name.to_string());
    module.constants = constants;
    module.header.constant_pool_count = module.constants.len() as u32;
    let mut bytecode = Vec::new();
    for instr in &instructions {
        encode_instruction(instr, &mut bytecode);
    }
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

fn run_source_and_wire(module: VbcModule) -> Value {
    let bytes = serialize_module(&module).expect("serialize");
    let wire = deserialize_module_validated(&bytes).expect("deserialize");
    let mut vm_src = Interpreter::new(Arc::new(module));
    let src_val = vm_src.execute_function(FunctionId(0)).expect("exec source");
    let mut vm_wire = Interpreter::new(Arc::new(wire));
    let wire_val = vm_wire.execute_function(FunctionId(0)).expect("exec wire");
    assert_eq!(src_val.is_boxed_i128(), wire_val.is_boxed_i128());
    if src_val.is_boxed_i128() {
        assert_eq!(src_val.as_i128_raw(), wire_val.as_i128_raw());
    } else if src_val.is_int() {
        assert_eq!(src_val.as_i64(), wire_val.as_i64());
    }
    src_val
}

#[test]
fn random_u64_and_random_float_use_escaped_envelope_and_roundtrip() {
    for instr in [
        Instruction::RandomU64 { dst: Reg(0) },
        Instruction::RandomU64 { dst: Reg(200) },
        Instruction::RandomFloat {
            dst: Reg(1),
            low: Reg(2),
            high: Reg(3),
        },
        Instruction::RandomFloat {
            dst: Reg(150),
            low: Reg(151),
            high: Reg(260),
        },
    ] {
        let mut wire = Vec::new();
        encode_instruction(&instr, &mut wire);
        assert_eq!(wire[0], Opcode::TensorExtended.to_byte());
        assert_eq!(wire[1], 0xFF, "must use 0xFF escaped carrier: {wire:?}");
        let mut offset = 0;
        let decoded = decode_instruction(&wire, &mut offset).expect("decode escaped RNG");
        assert_eq!(offset, wire.len());
        assert_eq!(decoded, instr);
    }

    // Trailing operand byte inside an escaped envelope must be rejected.
    let bad_trailing = vec![
        Opcode::TensorExtended.to_byte(),
        0xFF,
        3,
        TensorExtSubOpcode::RandomU64.to_byte(),
        0,
        99,
    ];
    let mut offset = 0;
    assert!(
        decode_instruction(&bad_trailing, &mut offset).is_err(),
        "trailing operand byte in escaped RandomU64 must be rejected"
    );

    // Historical bare wire bytes remain decodable for migration and canonicalize on re-encode.
    let legacy_u64 = vec![
        Opcode::TensorExtended.to_byte(),
        TensorExtSubOpcode::RandomU64.to_byte(),
        5,
    ];
    let mut off = 0;
    assert_eq!(
        decode_instruction(&legacy_u64, &mut off).unwrap(),
        Instruction::RandomU64 { dst: Reg(5) }
    );
    assert_eq!(off, legacy_u64.len());
}

#[test]
fn unescaped_legacy_random_bytecode_is_rejected_without_misreading_operands() {
    for raw in [
        vec![
            Opcode::TensorExtended.to_byte(),
            TensorExtSubOpcode::RandomU64.to_byte(),
            0,
            Opcode::Ret.to_byte(),
            0,
        ],
        vec![
            Opcode::TensorExtended.to_byte(),
            TensorExtSubOpcode::RandomFloat.to_byte(),
            0,
            1,
            2,
            Opcode::Ret.to_byte(),
            0,
        ],
    ] {
        let mut module = VbcModule::new("legacy_unescaped_rng".to_string());
        let fn_name = module.intern_string("main");
        let mut desc = FunctionDescriptor::new(fn_name);
        desc.id = FunctionId(0);
        desc.bytecode_offset = 0;
        desc.bytecode_length = raw.len() as u32;
        desc.register_count = 4;
        desc.return_type = TypeRef::Concrete(TypeId::INT);
        module.bytecode = raw;
        module.add_function(desc);

        let mut vm = Interpreter::new(Arc::new(module));
        let err = vm
            .execute_function(FunctionId(0))
            .expect_err("unescaped legacy RandomU64/RandomFloat must be rejected");
        assert!(
            matches!(err, InterpreterError::InvalidBytecode { .. }),
            "expected InvalidBytecode, got {err:?}"
        );
    }
}

#[test]
fn random_u64_followed_by_umod_executes_without_panic_across_registers() {
    for dst_reg in [0u16, 2, 7, 130, 256] {
        let count_reg = dst_reg + 1;
        let out_reg = dst_reg + 2;
        let module = build_single_fn_module(
            "rng_then_umod",
            out_reg + 1,
            vec![Constant::Int(3)],
            vec![
                Instruction::RandomU64 { dst: Reg(dst_reg) },
                Instruction::LoadK {
                    dst: Reg(count_reg),
                    const_id: ConstId(0).0,
                },
                Instruction::BinaryI {
                    op: BinaryIntOp::UMod,
                    dst: Reg(out_reg),
                    a: Reg(dst_reg),
                    b: Reg(count_reg),
                },
                Instruction::Ret {
                    value: Reg(out_reg),
                },
            ],
        );
        let bytes = serialize_module(&module).unwrap();
        let wire = deserialize_module_validated(&bytes).unwrap();
        let arc_wire = Arc::new(wire);
        for _ in 0..32 {
            let mut vm = Interpreter::new(Arc::clone(&arc_wire));
            let val = vm.execute_function(FunctionId(0)).unwrap();
            assert!(val.is_int(), "expected integer remainder, got {val:?}");
            let r = val.as_i64();
            assert!(
                (0..3).contains(&r),
                "RandomU64 % 3 out of range [0, 3): {r}"
            );
        }
    }
}

#[test]
fn random_float_produces_values_in_requested_range() {
    let module = build_single_fn_module(
        "rng_float_range",
        4,
        vec![Constant::Float(10.0), Constant::Float(20.0)],
        vec![
            Instruction::LoadK {
                dst: Reg(1),
                const_id: 0,
            },
            Instruction::LoadK {
                dst: Reg(2),
                const_id: 1,
            },
            Instruction::RandomFloat {
                dst: Reg(0),
                low: Reg(1),
                high: Reg(2),
            },
            Instruction::Ret { value: Reg(0) },
        ],
    );
    let bytes = serialize_module(&module).unwrap();
    let wire = Arc::new(deserialize_module_validated(&bytes).unwrap());
    for _ in 0..32 {
        let mut vm = Interpreter::new(Arc::clone(&wire));
        let v = vm.execute_function(FunctionId(0)).unwrap();
        let f = v.try_as_f64().expect("RandomFloat must return f64");
        assert!(
            (10.0..20.0).contains(&f),
            "RandomFloat out of [10.0, 20.0): {f}"
        );
    }
}

#[test]
fn udiv_and_umod_handle_mixed_inline_and_boxed_64bit_boundaries() {
    let cases: &[(u64, u64)] = &[
        (u64::MAX, 10),
        (u64::MAX, 3),
        (u64::MAX, u64::MAX),
        (10, u64::MAX),
        (0, u64::MAX),
        (1u64 << 63, 3),
        (1u64 << 63, 1u64 << 63),
        (1u64 << 47, 7),         // first boxed positive beyond 48-bit inline signed range
        ((1u64 << 47) - 1, 7),   // max inline positive
        (0xFFFF_FFFF_FFFF_FFFE, 5), // inline -2 interpreted as u64
        (0x0000_8000_0000_0000, 1u64 << 47),
        (0xDEAD_BEEF_CAFE_BABE, 997),
        (997, 0xDEAD_BEEF_CAFE_BABE),
    ];

    for &(a, b) in cases {
        for (op, expected) in [
            (BinaryIntOp::UDiv, a / b),
            (BinaryIntOp::UMod, a % b),
        ] {
            let module = build_single_fn_module(
                "u64_mixed",
                4,
                vec![Constant::Int(a as i64), Constant::Int(b as i64)],
                vec![
                    Instruction::LoadK {
                        dst: Reg(0),
                        const_id: 0,
                    },
                    Instruction::LoadK {
                        dst: Reg(1),
                        const_id: 1,
                    },
                    Instruction::BinaryI {
                        op,
                        dst: Reg(2),
                        a: Reg(0),
                        b: Reg(1),
                    },
                    Instruction::Ret { value: Reg(2) },
                ],
            );
            let val = run_source_and_wire(module);
            assert!(val.is_int(), "expected int for {a} {op:?} {b}, got {val:?}");
            assert_eq!(
                val.as_i64() as u64,
                expected,
                "mismatch for {a:#x} {op:?} {b:#x}"
            );
        }
    }
}

#[test]
fn udiv_and_umod_zero_extend_narrow_64bit_operands_against_128bit_values() {
    let cases: &[(Constant, Constant, u128, u128)] = &[
        // u128::MAX / u64::MAX == (1<<64) + 1, rem == 0 (sign-extension bug gave 1, 0!)
        (
            Constant::Int128 {
                raw: u128::MAX,
                signed: false,
            },
            Constant::Int(u64::MAX as i64),
            (1u128 << 64) + 1,
            0,
        ),
        // ((1<<64) + 7) / u64::MAX == 1, rem == 8
        (
            Constant::Int128 {
                raw: (1u128 << 64) + 7,
                signed: false,
            },
            Constant::Int(u64::MAX as i64),
            1,
            8,
        ),
        // (1<<100) / (1<<63) == 1<<37, rem == 0
        (
            Constant::Int128 {
                raw: 1u128 << 100,
                signed: false,
            },
            Constant::Int((1u64 << 63) as i64),
            1u128 << 37,
            0,
        ),
        // narrow u64::MAX / (1<<64) == 0, rem == u64::MAX
        (
            Constant::Int(u64::MAX as i64),
            Constant::Int128 {
                raw: 1u128 << 64,
                signed: false,
            },
            0,
            u64::MAX as u128,
        ),
    ];

    for (ca, cb, expected_div, expected_mod) in cases {
        for (op, expected) in [
            (BinaryIntOp::UDiv, *expected_div),
            (BinaryIntOp::UMod, *expected_mod),
        ] {
            let module = build_single_fn_module(
                "u128_mixed",
                4,
                vec![ca.clone(), cb.clone()],
                vec![
                    Instruction::LoadK {
                        dst: Reg(0),
                        const_id: 0,
                    },
                    Instruction::LoadK {
                        dst: Reg(1),
                        const_id: 1,
                    },
                    Instruction::BinaryI {
                        op,
                        dst: Reg(2),
                        a: Reg(0),
                        b: Reg(1),
                    },
                    Instruction::Ret { value: Reg(2) },
                ],
            );
            let val = run_source_and_wire(module);
            assert!(
                val.is_boxed_i128() && !val.boxed_i128_is_signed(),
                "expected unsigned 128-bit result for {op:?}, got {val:?}"
            );
            assert_eq!(val.as_i128_raw(), expected, "mismatch for {op:?}");
        }
    }
}

#[test]
fn udiv_and_umod_reject_zero_divisor_and_non_integer_operands_cleanly() {
    // Division by zero across inline, boxed-64, and boxed-128 dividends.
    for (ca, cb) in [
        (Constant::Int(42), Constant::Int(0)),
        (Constant::Int(u64::MAX as i64), Constant::Int(0)),
        (
            Constant::Int128 {
                raw: 1u128 << 90,
                signed: false,
            },
            Constant::Int(0),
        ),
    ] {
        for op in [BinaryIntOp::UDiv, BinaryIntOp::UMod] {
            let module = build_single_fn_module(
                "div_zero",
                4,
                vec![ca.clone(), cb.clone()],
                vec![
                    Instruction::LoadK {
                        dst: Reg(0),
                        const_id: 0,
                    },
                    Instruction::LoadK {
                        dst: Reg(1),
                        const_id: 1,
                    },
                    Instruction::BinaryI {
                        op,
                        dst: Reg(2),
                        a: Reg(0),
                        b: Reg(1),
                    },
                    Instruction::Ret { value: Reg(2) },
                ],
            );
            let mut vm = Interpreter::new(Arc::new(module));
            let err = vm.execute_function(FunctionId(0)).expect_err("must fail");
            assert!(
                matches!(err, InterpreterError::DivisionByZero),
                "expected DivisionByZero, got {err:?}"
            );
        }
    }

    // Non-integer operands (Nil, Unit, Float, Variant `Some(2)`) must return
    // TypeMismatch cleanly instead of panicking or reinterpreting tag bits.
    let bad_operands: Vec<(&str, Vec<Instruction>)> = vec![
        ("nil", vec![Instruction::LoadNil { dst: Reg(0) }]),
        ("unit", vec![Instruction::LoadUnit { dst: Reg(0) }]),
        (
            "float",
            vec![Instruction::LoadF {
                dst: Reg(0),
                value: 3.5,
            }],
        ),
        (
            "some_variant",
            vec![
                Instruction::LoadI {
                    dst: Reg(3),
                    value: 2,
                },
                Instruction::MakeVariant {
                    dst: Reg(0),
                    tag: 1,
                    field_count: 1,
                },
                Instruction::SetVariantData {
                    variant: Reg(0),
                    field: 0,
                    value: Reg(3),
                },
            ],
        ),
    ];

    for (label, setup) in bad_operands {
        for op in [BinaryIntOp::UDiv, BinaryIntOp::UMod] {
            let mut instrs = setup.clone();
            instrs.push(Instruction::LoadI {
                dst: Reg(1),
                value: 3,
            });
            instrs.push(Instruction::BinaryI {
                op,
                dst: Reg(2),
                a: Reg(0),
                b: Reg(1),
            });
            instrs.push(Instruction::Ret { value: Reg(2) });
            let module = build_single_fn_module("bad_operand", 5, vec![], instrs);
            let mut vm = Interpreter::new(Arc::new(module));
            let err = vm
                .execute_function(FunctionId(0))
                .expect_err(&format!("{label} {op:?} must reject non-integer"));
            assert!(
                matches!(err, InterpreterError::TypeMismatch { .. }),
                "{label} {op:?}: expected TypeMismatch, got {err:?}"
            );
        }
    }
}

#[test]
fn tensor_batch_norm_does_not_collide_with_escaped_rng_or_permission_envelope() {
    assert_eq!(
        TensorSubOpcode::from_byte(TENSOR_EXT_ESCAPE_SUB_OP),
        None,
        "0xFF escape marker must not map to any TensorSubOpcode"
    );
    assert_ne!(
        TensorSubOpcode::BatchNorm.to_byte(),
        TENSOR_EXT_ESCAPE_SUB_OP,
        "BatchNorm must not share the 0xFF TensorExtSubOpcode escape byte"
    );

    // `core/intrinsics/tensor.vr::tensor_batch_norm` takes 5 arguments (r0..r4)
    // and allocates dst = r5 (0x05 == TensorExtSubOpcode::RandomU64). Verify
    // every colliding destination register byte round-trips intact through the
    // bytecode codec and module serializer/validator.
    for dst_byte in [0x05u8, 0x06, 0x1C, 0x1D, 0x1E, 0x1F] {
        let instr = Instruction::TensorExtended {
            sub_op: TensorSubOpcode::BatchNorm.to_byte(),
            operands: vec![dst_byte, 0, 1, 2, 3, 4],
        };
        let mut wire = Vec::new();
        encode_instruction(&instr, &mut wire);
        let mut offset = 0;
        let decoded = decode_instruction(&wire, &mut offset)
            .expect("BatchNorm with colliding dst register byte must decode cleanly");
        assert_eq!(offset, wire.len());
        assert_eq!(decoded, instr);

        let module = build_single_fn_module(
            "batch_norm_wire",
            (dst_byte as u16) + 1,
            vec![],
            vec![instr, Instruction::Ret { value: Reg(dst_byte as u16) }],
        );
        let bytes = serialize_module(&module).expect("serialize BatchNorm module");
        let validated =
            deserialize_module_validated(&bytes).expect("validate BatchNorm wire module");
        let mut vm = Interpreter::new(Arc::new(validated));
        // Passing nil tensor handles exercises the BatchNorm handler without
        // colliding with RandomU64 (which would overwrite r5 with a random u64).
        let out = vm.execute_function(FunctionId(0)).expect("exec BatchNorm");
        assert!(
            out.is_nil(),
            "dst=r{dst_byte}: BatchNorm on nil tensor must not misdispatch to RandomU64/etc., got {out:?}"
        );
    }
}
