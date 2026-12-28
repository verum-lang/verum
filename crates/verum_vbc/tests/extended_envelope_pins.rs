//! Envelope pins for the extended-carrier class-kill (T0409/T0410/T0411/
//! T0412/T0414/T0415/T0416/T0418/T0429).
//!
//! The length prefix bounds handler reads. Surplus bytes are skipped on
//! success. An incomplete operand must fail before it consumes another
//! instruction, even if that instruction begins with a valid register.

use std::sync::Arc;
use verum_vbc::bytecode;
use verum_vbc::instruction::{
    ArithSubOpcode, CharSubOpcode, Instruction, LogSubOpcode, MathSubOpcode, Reg, SimdSubOpcode,
};
use verum_vbc::interpreter::{Interpreter, InterpreterError};
use verum_vbc::module::{FunctionDescriptor, FunctionId, VbcModule};
use verum_vbc::types::StringId;
use verum_vbc::value::Value;

fn create_module(bytecode_data: Vec<u8>, register_count: u16) -> Arc<VbcModule> {
    let mut module = VbcModule::new("envelope_pins".to_string());
    let mut func = FunctionDescriptor::new(StringId::EMPTY);
    func.id = FunctionId(0);
    func.bytecode_offset = 0;
    func.bytecode_length = bytecode_data.len() as u32;
    func.register_count = register_count;
    module.functions.push(func);
    module.header.function_table_count = module.functions.len() as u32;
    module.bytecode = bytecode_data;
    Arc::new(module)
}

fn run_with_regs(instructions: &[Instruction], register_count: u16) -> Value {
    let mut bc = Vec::new();
    for instr in instructions {
        bytecode::encode_instruction(instr, &mut bc);
    }
    let module = create_module(bc, register_count);
    let mut interp = Interpreter::new(module);
    interp
        .execute_function(FunctionId(0))
        .expect("execution failed")
}

fn run(instructions: &[Instruction]) -> Value {
    run_with_regs(instructions, 256)
}

/// Sentinel returned by the instruction AFTER the malformed carrier. Reading
/// it back proves the stream stayed aligned across the carrier.
const SENTINEL: i64 = 41;

fn survives(carrier: Instruction) -> i64 {
    run(&[
        carrier,
        Instruction::LoadSmallI {
            dst: Reg(0),
            value: SENTINEL as i8,
        },
        Instruction::Ret { value: Reg(0) },
    ])
    .as_i64()
}

// ============================================================================
// Under-declared envelopes cannot supply operands from the next instruction.
// ============================================================================

#[test]
fn incomplete_operands_fail_inside_the_envelope() {
    for instruction in [
        Instruction::MathExtended {
            sub_op: MathSubOpcode::SinF64 as u8,
            operands: vec![2],
        },
        Instruction::ArithExtended {
            sub_op: ArithSubOpcode::CheckedAddI as u8,
            operands: vec![2],
        },
        Instruction::CharExtended {
            sub_op: CharSubOpcode::IsAlphabeticAscii as u8,
            operands: vec![2],
        },
        Instruction::SimdExtended {
            sub_op: SimdSubOpcode::Splat as u8,
            operands: vec![2],
        },
    ] {
        let mut bytes = Vec::new();
        bytecode::encode_instruction(&instruction, &mut bytes);
        let end = bytes.len();
        bytecode::encode_instruction(&Instruction::RetV, &mut bytes);
        let result = Interpreter::new(create_module(bytes, 256)).execute_function(FunctionId(0));
        assert!(matches!(result, Err(InterpreterError::InvalidBytecode { pc, .. }) if pc == end));
    }
}

#[test]
fn raw_slice_requires_an_integer_even_when_the_length_bits_are_zero() {
    use verum_vbc::encoding::RawSliceOperands;
    let view = RawSliceOperands::new(Reg(2), Reg(0), Reg(1), 1).unwrap();
    let instructions = [
        Instruction::LoadI { dst: view.ptr, value: 0 },
        Instruction::LoadF { dst: view.len, value: 0.0 },
        view.instruction(),
        Instruction::RetV,
    ];
    let mut bytes = Default::default();
    bytecode::encode_instructions(&instructions, &mut bytes);
    let mut vm = Interpreter::new(create_module(bytes, 3));
    let error = vm.execute_function(FunctionId(0)).unwrap_err();
    assert!(matches!(error, InterpreterError::InvalidOperand { message }
        if message.contains("raw slice length")));
}

#[test]
fn raw_slice_uses_its_exact_operand_envelope_and_element_width() {
    use verum_vbc::{encoding::RawSliceOperands, instruction::CbgrSubOpcode};
    for stride in [1, 2, 4, 8] {
        let view = RawSliceOperands::new(Reg(270), Reg(128), Reg(258), stride).unwrap();
        let operation = view.instruction();
        let Instruction::CbgrExtended { ref operands, .. } = operation else { unreachable!() };
        assert_eq!(RawSliceOperands::decode(operands, &mut 0).unwrap(), view);
        let storage = [0_u64; 73];
        let mut length_operands = vec![];
        verum_vbc::encoding::encode_reg(Reg(0), &mut length_operands);
        verum_vbc::encoding::encode_reg(view.dst, &mut length_operands);
        let result = run_with_regs(&[
            Instruction::LoadI { dst: view.ptr, value: storage.as_ptr() as i64 },
            Instruction::LoadI { dst: view.len, value: 73 },
            operation,
            Instruction::CbgrExtended {
                sub_op: CbgrSubOpcode::SliceLen as u8,
                operands: length_operands,
            },
            Instruction::Ret { value: Reg(0) },
        ], 271);
        assert_eq!(result.as_i64(), 73);
    }
    for invalid in [&[0, 1, 2][..], &[0, 1, 2, 3], &[0, 1, 2, 1, 8], &[0x81]] {
        let instructions = [Instruction::CbgrExtended {
            sub_op: CbgrSubOpcode::RefSliceRaw as u8,
            operands: invalid.into(),
        }, Instruction::RetV];
        let mut bytes = vec![];
        bytecode::encode_instructions(&instructions, &mut bytes);
        let module = create_module(bytes, 3);
        let error = Interpreter::new(module).execute_function(FunctionId(0)).unwrap_err();
        assert!(matches!(error, InterpreterError::InvalidBytecode { .. }), "{error}");
    }
}

#[test]
fn packed_array_formats_bound_the_registers_and_the_envelope() {
    use verum_vbc::encoding::PackedArrayLayout;
    use verum_vbc::instruction::MemSubOpcode::*;
    use verum_vbc::validate::validate_module;

    // r127, r128 and r256 straddle both one-byte truncation boundaries.
    for (op, bytes, format) in [
        (NewByteArray, &[127, 0x80, 128, 0x81, 0][..], 1),
        (NewTypedArray, &[127, 0x80, 128, 0x84, 0x81, 0], 0x84),
        (TypedArrayLoad, &[127, 0x80, 128, 0x81, 0, 0x88], 0x88),
        (TypedArrayStore, &[127, 0x80, 128, 0x81, 0, 2], 2),
    ] {
        let array = PackedArrayLayout::for_subopcode(op.to_byte())
            .unwrap()
            .decode(bytes, &mut 0)
            .unwrap();
        assert_eq!(array.regs, [Reg(127), Reg(128), Reg(256)]);
        assert_eq!(array.format, format);
        let mut bc = vec![];
        bytecode::encode_instructions(
            &[
                Instruction::MemExtended {
                    sub_op: op.to_byte(),
                    operands: bytes.into(),
                },
                Instruction::RetV,
            ],
            &mut bc,
        );
        validate_module(&create_module(bc.clone(), 257)).unwrap();
        assert!(matches!(
            validate_module(&create_module(bc, 256)),
            Err(verum_vbc::error::VbcError::RegisterOutOfBounds { reg: 256, .. })
        ));
    }

    for (op, bytes) in [
        (NewByteArray, &[0x80, 126, 125][..]), // truncated producer at r128
        (NewTypedArray, &[0, 1, 4, 0x81]),
        (TypedArrayLoad, &[0, 1, 2, 0x82]),
        (TypedArrayElementAddr, &[0, 1, 2, 3]),
        (TypedArrayStore, &[0, 1, 2, 0x84]),
        (ByteArrayStore, &[0, 1, 2, 0]),
    ] {
        let mut bc = vec![];
        bytecode::encode_instructions(
            &[
                Instruction::MemExtended {
                    sub_op: op.to_byte(),
                    operands: bytes.into(),
                },
                Instruction::RetV,
            ],
            &mut bc,
        );
        let module = create_module(bc, 300);
        assert!(validate_module(&module).is_err(), "{op:?}");
        let error = Interpreter::new(module)
            .execute_function(FunctionId(0))
            .unwrap_err();
        assert!(
            matches!(error, InterpreterError::InvalidBytecode { .. }),
            "{op:?}: {error}"
        );
    }
}

// ============================================================================
// Over-declared envelopes — surplus bytes must be skipped, not executed.
// ============================================================================

#[test]
fn math_carrier_over_declared_skips_surplus_operand_bytes() {
    // Three operand bytes declared, two consumed. The stray third byte is
    // `Opcode::Ret`'s value — if it were decoded as an instruction the
    // function would return the wrong register (or fault).
    assert_eq!(
        survives(Instruction::MathExtended {
            sub_op: MathSubOpcode::SinF64 as u8,
            operands: vec![2, 1, 0x00],
        }),
        SENTINEL
    );
}

#[test]
fn arith_carrier_over_declared_skips_surplus_operand_bytes() {
    assert_eq!(
        survives(Instruction::ArithExtended {
            sub_op: ArithSubOpcode::CheckedAddI as u8,
            operands: vec![2, 1, 3, 0x00, 0x00],
        }),
        SENTINEL
    );
}

#[test]
fn char_carrier_over_declared_skips_surplus_operand_bytes() {
    assert_eq!(
        survives(Instruction::CharExtended {
            sub_op: CharSubOpcode::IsAlphabeticAscii as u8,
            operands: vec![2, 1, 0x00, 0x00],
        }),
        SENTINEL
    );
}

// ============================================================================
// Wide registers (>= 128) — two-byte operands must survive the envelope.
// ============================================================================

#[test]
fn wide_register_operands_survive_the_envelope() {
    // `encode_operands` emits two bytes for a register >= 128. A carrier
    // built entirely from wide registers must still hand off cleanly to the
    // next instruction.
    let result = run_with_regs(
        &[
            Instruction::LoadI {
                dst: Reg(131),
                value: 4242,
            },
            Instruction::SimdExtended {
                sub_op: SimdSubOpcode::Splat as u8,
                operands: vec![0x80, 130, 0x80, 131],
            },
            Instruction::Mov {
                dst: Reg(0),
                src: Reg(130),
            },
            Instruction::Ret { value: Reg(0) },
        ],
        256,
    );
    assert_eq!(result.as_i64(), 4242);
}

// ============================================================================
// Operand-shape pins: the arm must consume what the emitter packs.
// ============================================================================

#[test]
fn simd_insert_reads_the_lane_as_a_register_not_a_u8_immediate() {
    // T0411. `encode_operands` packs the lane index as a REGISTER, so a lane
    // register >= 128 occupies two bytes. Reading it with `read_u8` consumed
    // only the first, and the following `val` operand was then decoded from
    // the leftover byte — yielding a completely different register.
    //
    // Wire: [dst=r5][vec=r6][lane=r130 (0x80,130)][val=r7].
    // Correct read  -> val = r7   -> dst receives 777.
    // read_u8 lane  -> val = r519 -> dst receives that register's contents.
    let result = run_with_regs(
        &[
            Instruction::LoadI {
                dst: Reg(7),
                value: 777,
            },
            Instruction::SimdExtended {
                sub_op: SimdSubOpcode::Insert as u8,
                operands: vec![5, 6, 0x80, 130, 7],
            },
            Instruction::Mov {
                dst: Reg(0),
                src: Reg(5),
            },
            Instruction::Ret { value: Reg(0) },
        ],
        600,
    );
    assert_eq!(
        result.as_i64(),
        777,
        "Insert must consume the lane operand as a register"
    );
}

/// T0418: the level arms must log the MESSAGE operand, not the destination
/// temp. stderr is the only observable, so the assertion runs against a
/// re-exec of this same test binary — dependency-free, no fd plumbing.
#[test]
fn log_info_logs_the_message_operand_not_the_dst_temp() {
    const CHILD: &str = "VBC_T0418_LOG_PIN_CHILD";
    const TEST: &str = "log_info_logs_the_message_operand_not_the_dst_temp";

    if std::env::var(CHILD).is_ok() {
        // r3 carries the message; r2 is the dst slot the emitter always packs
        // and this void sub-op never writes.
        run_with_regs(
            &[
                Instruction::LoadI {
                    dst: Reg(3),
                    value: 987_654,
                },
                Instruction::LogExtended {
                    sub_op: LogSubOpcode::Info as u8,
                    operands: vec![2, 3],
                },
                Instruction::LoadSmallI {
                    dst: Reg(0),
                    value: 1,
                },
                Instruction::Ret { value: Reg(0) },
            ],
            32,
        );
        return;
    }

    let output = std::process::Command::new(std::env::current_exe().expect("test binary path"))
        .args([TEST, "--exact", "--nocapture"])
        .env(CHILD, "1")
        .output()
        .expect("re-exec test binary");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("[INFO] 987654"),
        "log must emit the message operand; stderr was: {stderr}"
    );
}

#[test]
fn volatile_transfer_encoding_checks_version_width_registers_and_exact_arity() {
    use verum_vbc::{instruction::MemSubOpcode, validate::validate_module};
    for op in [MemSubOpcode::VolatileCopy, MemSubOpcode::VolatileSet] {
        let image = |operands: &[u8], limit| {
            let mut code = verum_common::List::new().into();
            bytecode::encode_instructions(
                &[Instruction::MemExtended {
                    sub_op: op.to_byte(),
                    operands: operands.into(),
                }, Instruction::RetV],
                &mut code,
            );
            create_module(code, limit)
        };
        let valid = [127, 0x80, 128, 0x81, 0, 4];
        let mut module = image(&valid, 257);
        validate_module(&module).unwrap();
        Arc::make_mut(&mut module).header.version_minor = verum_vbc::format::VOLATILE_BLOCK_VERSION - 1;
        assert!(validate_module(&module).is_err());
        assert!(validate_module(&image(&valid, 256)).is_err());
        for malformed in [&[0, 1, 2][..], &[0, 1, 2, 0], &[0, 1, 2, 3], &[0, 1, 2, 0x84], &[0, 1, 2, 4, 5]] {
            let module = image(malformed, 3);
            assert!(validate_module(&module).is_err());
            let err = Interpreter::new(module).execute_function(FunctionId(0)).unwrap_err();
            assert!(matches!(err, InterpreterError::InvalidBytecode { .. }), "{err:?}");
        }
    }
}

fn expect_rdma_unavailable(error: InterpreterError, mnemonic: &str) {
    assert!(
        matches!(&error, InterpreterError::UnsupportedRuntimeOperation{operation,reason}
        if operation.as_str()==mnemonic && reason.as_str()=="RDMA requires a remote tensor transport provider"),
        "{error:?}"
    );
}

#[test]
fn rdma_carriers_check_the_exact_envelope_before_refusing_transport() {
    use verum_vbc::{
        error::VbcError,
        instruction::{MlSubOpcode as M, Opcode, TensorSubOpcode as T},
    };
    for (tensor, legacy, n) in [
        (T::RdmaCreateRef, M::RdmaCreateRef, 3),
        (T::RdmaFetch, M::RdmaFetch, 2),
        (T::RdmaWrite, M::RdmaWrite, 3),
        (T::RdmaCheckValid, M::RdmaCheckValid, 2),
    ] {
        for (opcode, sub_op, count, operation) in [
            (
                Opcode::TensorExtended,
                tensor.to_byte(),
                n,
                tensor.mnemonic(),
            ),
            (Opcode::MlExtended, legacy.to_byte(), 2, legacy.mnemonic()),
        ] {
            let wire = |payload: &[u8]| {
                let mut bytes = vec![opcode as u8, sub_op, payload.len() as u8];
                bytes.extend_from_slice(payload);
                // A following instruction must never complete a missing register.
                bytecode::encode_instruction(&Instruction::RetV, &mut bytes);
                bytes
            };
            let mut args = vec![0; count - 1];
            verum_vbc::encoding::encode_reg(Reg(128), &mut args);
            let valid = wire(&args);
            assert_eq!(bytecode::decode_instructions(&valid).unwrap().len(), 2);
            let execute = |bytes, registers| {
                Interpreter::new(create_module(bytes, registers))
                    .execute_function(FunctionId(0))
                    .unwrap_err()
            };
            expect_rdma_unavailable(execute(valid.clone(), 129), operation);
            assert!(matches!(
                execute(valid, 128),
                InterpreterError::InvalidBytecode { .. }
            ));
            // Missing register, truncated wide register, surplus operand,
            // non-minimal encoding and an index larger than Reg::MAX.
            let mut bad = vec![0; count - 1];
            for suffix in [&[][..], &[0x80], &[1, 2], &[0x80, 0], &[0xff, 0xff]] {
                bad.truncate(count - 1);
                bad.extend_from_slice(suffix);
                let bytes = wire(&bad);
                assert!(
                    matches!(
                        bytecode::decode_instruction(&bytes, &mut 0),
                        Err(VbcError::InvalidInstructionEncoding { .. })
                    ),
                    "{operation} {bad:?}"
                );
                assert!(
                    matches!(
                        execute(bytes, 129),
                        InterpreterError::InvalidBytecode { .. }
                    ),
                    "{operation} {bad:?}"
                );
            }
        }
    }
}

#[cfg(feature = "codegen")]
#[test]
fn registry_rdma_calls_refuse_in_source_and_restored_modules() {
    use verum_fast_parser::Parser;
    use verum_vbc::codegen::VbcCodegen;
    for (source, operation) in [
        (
            "fn probe()->Int { @vbc(RDMA_CREATE_REF, 0, 0) }",
            "RDMA_CREATE_REF",
        ),
        ("fn probe()->Int { @vbc(RDMA_FETCH, 0) }", "RDMA_FETCH"),
        (
            "fn probe()->Int { @vbc(RDMA_WRITE, 0, 0); 17 }",
            "RDMA_WRITE",
        ),
        (
            "fn probe()->Bool { @vbc(RDMA_CHECK_VALID, 0) }",
            "RDMA_CHECK_VALID",
        ),
    ] {
        let ast = Parser::new(source).parse_module().unwrap();
        let module = VbcCodegen::new().compile_module(&ast).unwrap();
        let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
        let restored = verum_vbc::deserialize::deserialize_module(&bytes).unwrap();
        for module in [module, restored] {
            let probe = module.find_function_by_name("probe").unwrap();
            let error = Interpreter::new(Arc::new(module))
                .execute_function(probe)
                .unwrap_err();
            expect_rdma_unavailable(error, operation);
        }
    }
}
