//! # Band-wrapper expansion for registry intrinsics (T0103 LEG-2b)
//!
//! Cross-module band `Call`s recorded against intrinsic fn-forms
//! (`core.base.primitives.eq`, `core.intrinsics.memory.ptr_offset`, …)
//! can reach module assembly with NO body under the recorded name:
//! the defining module's template body was never materialized into
//! this compile, and the re-export spelling (`core.base.primitives.eq`
//! for `core.intrinsics.arithmetic.eq`) defeats ranked suffix
//! resolution. Tier-0 fails those calls loud (`FunctionNotFound`);
//! Tier-1 AOT degraded them to silent const-zero stubs.
//!
//! This module turns a REGISTRY intrinsic into a self-contained
//! wrapper body — params in `r0..rN`, result in `r(N)`, `Ret` — so
//! `VbcModule::synthesize_intrinsic_band_wrappers` can materialize a
//! callee for such a band name once, at module assembly, for BOTH
//! tiers. The registry stays the one strategy authority
//! (docs/architecture/intrinsic-dispatch-contract.md §1).
//!
//! ## Fidelity contract
//!
//! Every arm here MIRRORS the corresponding call-site expansion in
//! `codegen/expressions.rs` (`emit_intrinsic_instructions` and its
//! per-strategy helpers) instruction-for-instruction — that expansion
//! is what the same intrinsic compiles to at an in-module call site,
//! and what the archived template bodies already contain. A strategy
//! whose call-site expansion needs codegen-context knowledge
//! (compile-time constants, tensor shapes, call-site pointer strides
//! other than the default) is NOT synthesized — `expand_intrinsic_wrapper`
//! returns `None` and the band name stays loudly unresolved.
//! `tests` below pin representative sequences byte-for-byte; if the
//! call-site emitter changes shape, change it here in the same commit.

use super::registry::{CodegenStrategy, InlineSequenceId, Intrinsic};
use verum_common::List;
use crate::instruction::{
    ArithSubOpcode, AtomicRmwOp, BinaryFloatOp, BinaryIntOp, BitwiseOp, CompareOp, FloatToIntMode,
    Instruction, Opcode, Reg, UnaryFloatOp, UnaryIntOp,
};

/// A synthesized wrapper body: straight-line instructions ending in
/// `Ret`, with params in `r0..param_count` and `register_count`
/// covering every register the body touches.
#[derive(Debug)]
pub struct WrapperBody {
    /// The wrapper's instructions (branch-free, ends with `Ret`).
    pub instructions: Vec<Instruction>,
    /// Total registers used (params + dest + temps).
    pub register_count: u16,
}

/// Bump-allocating instruction sink. `free` is intentionally absent:
/// wrapper bodies are tiny and a strictly-growing register file keeps
/// the expansion trivially deterministic.
struct Emitter {
    out: Vec<Instruction>,
    next_reg: u16,
}

impl Emitter {
    fn emit(&mut self, instr: Instruction) {
        self.out.push(instr);
    }
    fn alloc_temp(&mut self) -> Reg {
        let r = Reg(self.next_reg);
        self.next_reg += 1;
        r
    }
}

fn extended_operands(dest: Reg, args: &[Reg]) -> Vec<u8> {
    let mut operands = Vec::with_capacity(2 + args.len() * 2);
    crate::encoding::encode_reg(dest, &mut operands);
    for a in args {
        crate::encoding::encode_reg(*a, &mut operands);
    }
    operands
}

/// A byte span writes through the first operand. The public raw-address
/// result reuses that register after the operation has succeeded.
pub(crate) fn byte_span_instructions(
    seq: InlineSequenceId, dest: Reg, args: &[Reg],
) -> Option<[Instruction; 2]> {
    let &[dst, value, size] = args else { return None };
    Some([
        Instruction::FfiExtended {
            sub_op: seq.byte_span_opcode()?.to_byte(),
            operands: extended_operands(dst, &[value, size]),
        },
        Instruction::Mov { dst: dest, src: dst },
    ])
}

/// Share the destination-first encoding between direct and first-class calls.
pub(crate) fn raw_word_instruction(
    seq: InlineSequenceId, dest: Reg, args: &[Reg],
) -> Option<Instruction> {
    let sub_op = seq.raw_word_opcode()?.to_byte();
    // Fixed-width access opcodes pair a load with its following store.
    let arity = 1 + usize::from(sub_op & 1);
    (args.len() == arity).then(|| Instruction::MemExtended {
        sub_op, operands: extended_operands(dest, args),
    })
}

/// Nullity observes the address. General value equality distinguishes
/// a null pointer from the integer zero and can follow a reference.
pub(crate) fn pointer_is_null(dest: Reg, pointer: Reg) -> Instruction {
    Instruction::MemExtended {
        sub_op: crate::instruction::MemSubOpcode::PtrIsNull.to_byte(),
        operands: extended_operands(dest, &[pointer]),
    }
}

pub(crate) fn sign_extend_integer(value: Reg, bits: u8) -> Instruction {
    let mut operands = extended_operands(value, &[value]);
    operands.extend([bits, 64]);
    Instruction::ArithExtended { sub_op: ArithSubOpcode::SextI.to_byte(), operands }
}

/// A compare-exchange owns a fresh (observed, success) tuple. Normalize just
/// its observed field so both result shapes retain the declared signed value.
pub(crate) fn signed_observed_result(dest: Reg, bits: u8, tuple_word: Option<Reg>) -> List<Instruction> {
    let Some(word) = tuple_word else { return List::from_single(sign_extend_integer(dest, bits)); };
    List::from_iter([
        Instruction::GetF { dst: word, obj: dest, field_idx: 0 },
        sign_extend_integer(word, bits),
        Instruction::SetF { obj: dest, field_idx: 0, value: word },
    ])
}

/// The same issued word operands reach direct calls and first-class wrappers.
pub(crate) fn x25519_instruction(dest: Reg, words: &[Reg]) -> Option<Instruction> {
    (words.len() == crate::encoding::X25519_INPUT_WORDS).then(|| Instruction::MemExtended {
        sub_op: crate::instruction::MemSubOpcode::X25519ScalarMult.to_byte(),
        operands: extended_operands(dest, words),
    })
}

/// Direct calls and first-class declarations have one tuple destination.
pub(crate) fn rdtscp_instruction(dst: Reg) -> Instruction {
    Instruction::TimeExtended {
        sub_op: crate::instruction::TimeSubOpcode::Rdtscp.to_byte(),
        operands: extended_operands(dst, &[]),
    }
}

pub(crate) fn reference_counts_instruction(dst: Reg) -> Instruction {
    Instruction::CbgrExtended {
        sub_op: crate::instruction::CbgrSubOpcode::GetStats.to_byte(),
        operands: extended_operands(dst, &[]),
    }
}

/// Encode system-call registers identically in inline and first-class calls.
pub(crate) fn system_register_instruction(
    op: crate::instruction::SysSubOpcode, dst: Reg, args: &[Reg],
) -> Instruction {
    Instruction::SysExtended { sub_op: op.to_byte(), operands: extended_operands(dst, args) }
}

/// One fixed-byte producer for inline calls and synthesized intrinsic bodies.
/// `src` is preserved by the caller when it aliases `dest`; the four temporary
/// registers are distinct from both. Extended operands use the wire encoder.
pub(crate) fn fixed_endian_bytes(
    src: Reg,
    dest: Reg,
    byte_width: u8,
    little_endian: bool,
    [index, byte, shifted, mask]: [Reg; 4],
) -> List<Instruction> {
    let mut instructions = List::new();
    instructions.push(Instruction::LoadI { dst: index, value: i64::from(byte_width) });
    instructions.push(Instruction::LoadI { dst: byte, value: 0 });
    instructions.push(Instruction::MemExtended {
        sub_op: crate::instruction::MemSubOpcode::NewByteArray.to_byte(),
        operands: extended_operands(dest, &[index, byte]),
    });
    instructions.push(Instruction::LoadI { dst: mask, value: 0xFF });
    for output in 0..byte_width {
        let input_byte = if little_endian { output } else { byte_width - 1 - output };
        instructions.push(Instruction::LoadI { dst: index, value: i64::from(input_byte) * 8 });
        instructions.push(Instruction::Bitwise { op: BitwiseOp::Shr, dst: shifted, a: src, b: index });
        instructions.push(Instruction::Bitwise { op: BitwiseOp::And, dst: byte, a: shifted, b: mask });
        instructions.push(Instruction::LoadI { dst: index, value: i64::from(output) });
        instructions.push(Instruction::MemExtended {
            sub_op: crate::instruction::MemSubOpcode::ByteArrayStore.to_byte(),
            operands: extended_operands(dest, &[index, byte]),
        });
    }
    instructions
}

/// Expand a registry intrinsic into a wrapper body, or `None` when the
/// strategy is not synthesizable without call-site context.
pub fn expand_intrinsic_wrapper(intr: &Intrinsic) -> Option<WrapperBody> {
    let n = intr.param_count as u16;
    let args: Vec<Reg> = (0..n).map(Reg).collect();
    let dest = Reg(n);
    let mut e = Emitter {
        out: Vec::new(),
        next_reg: n + 1,
    };

    let emitted = match &intr.strategy {
        CodegenStrategy::IntegerConstant(value) => {
            e.emit(Instruction::LoadI { dst: dest, value: *value });
            true
        }
        CodegenStrategy::X25519ScalarMult => {
            e.emit(x25519_instruction(dest, &args)?);
            true
        }
        CodegenStrategy::Rdtscp => {
            e.emit(rdtscp_instruction(dest));
            true
        }
        CodegenStrategy::SystemRegisters(op) => {
            e.emit(system_register_instruction(*op, dest, &args));
            true
        }
        CodegenStrategy::LinuxSignal(op) => {
            e.emit(op.instruction(dest, args[0]));
            true
        }
        CodegenStrategy::DirectOpcode(op) => expand_direct(&mut e, *op, &args, dest),
        CodegenStrategy::OpcodeWithMode(op, mode) => {
            expand_with_mode(&mut e, *op, *mode, &args, dest)
        }
        CodegenStrategy::OpcodeWithSize(op, size) => {
            expand_with_size(&mut e, *op, *size, &args, dest)
        }
        CodegenStrategy::ArithExtendedOpcode(sub) => {
            if args.is_empty() {
                false
            } else {
                e.emit(Instruction::ArithExtended {
                    sub_op: *sub as u8,
                    operands: extended_operands(dest, &args),
                });
                true
            }
        }
        CodegenStrategy::MathExtendedOpcode(sub) => {
            e.emit(Instruction::MathExtended {
                sub_op: *sub as u8,
                operands: extended_operands(dest, &args),
            });
            true
        }
        CodegenStrategy::InlineSequence(InlineSequenceId::CbgrGetStats) => {
            e.emit(reference_counts_instruction(dest));
            true
        }
        CodegenStrategy::InlineSequence(seq) => {
            expand_sequence(&mut e, *seq, &args, dest, 8)
        }
        CodegenStrategy::InlineSequenceWithWidth(seq, width) => {
            expand_sequence(&mut e, *seq, &args, dest, *width)
        }
        // Compile-time constants, tensor/GPU trees, wrapping/saturating
        // width-typed strategies and everything else need call-site or
        // type context this synthesis point does not have.
        _ => false,
    };
    if !emitted {
        return None;
    }

    if let Some(bits) = intr.signed_observed_bits() {
        let word = (intr.return_count == 2).then(|| e.alloc_temp());
        for instruction in signed_observed_result(dest, bits, word) { e.emit(instruction); }
    }
    e.emit(Instruction::Ret { value: dest });
    Some(WrapperBody {
        register_count: e.next_reg,
        instructions: e.out,
    })
}

/// Mirror of `emit_intrinsic_direct_opcode` for the opcodes that can
/// appear as cross-module intrinsic fn-forms. Unknown opcodes return
/// `false` (no wrapper) rather than the call-site `LoadNil` fallback:
/// a silent nil-returning wrapper would recreate exactly the
/// const-zero class this synthesis exists to remove.
fn expand_direct(e: &mut Emitter, op: Opcode, args: &[Reg], dest: Reg) -> bool {
    let bin_i = |e: &mut Emitter, biop: BinaryIntOp| {
        e.emit(Instruction::BinaryI {
            op: biop,
            dst: dest,
            a: args[0],
            b: args[1],
        });
    };
    let bin_f = |e: &mut Emitter, bfop: BinaryFloatOp| {
        e.emit(Instruction::BinaryF {
            op: bfop,
            dst: dest,
            a: args[0],
            b: args[1],
        });
    };
    let bitwise = |e: &mut Emitter, bop: BitwiseOp| {
        e.emit(Instruction::Bitwise {
            op: bop,
            dst: dest,
            a: args[0],
            b: args[1],
        });
    };
    let cmp_i = |e: &mut Emitter, cop: CompareOp| {
        e.emit(Instruction::CmpI {
            op: cop,
            dst: dest,
            a: args[0],
            b: args[1],
        });
    };

    match op {
        Opcode::AddI if args.len() >= 2 => bin_i(e, BinaryIntOp::Add),
        Opcode::SubI if args.len() >= 2 => bin_i(e, BinaryIntOp::Sub),
        Opcode::MulI if args.len() >= 2 => bin_i(e, BinaryIntOp::Mul),
        Opcode::DivI if args.len() >= 2 => bin_i(e, BinaryIntOp::Div),
        Opcode::ModI if args.len() >= 2 => bin_i(e, BinaryIntOp::Mod),
        Opcode::AddF if args.len() >= 2 => bin_f(e, BinaryFloatOp::Add),
        Opcode::SubF if args.len() >= 2 => bin_f(e, BinaryFloatOp::Sub),
        Opcode::MulF if args.len() >= 2 => bin_f(e, BinaryFloatOp::Mul),
        Opcode::DivF if args.len() >= 2 => bin_f(e, BinaryFloatOp::Div),
        Opcode::Band if args.len() >= 2 => bitwise(e, BitwiseOp::And),
        Opcode::Bor if args.len() >= 2 => bitwise(e, BitwiseOp::Or),
        Opcode::Bxor if args.len() >= 2 => bitwise(e, BitwiseOp::Xor),
        Opcode::Bnot if !args.is_empty() => {
            e.emit(Instruction::Bitwise {
                op: BitwiseOp::Not,
                dst: dest,
                a: args[0],
                b: args[0],
            });
        }
        Opcode::Shl if args.len() >= 2 => bitwise(e, BitwiseOp::Shl),
        Opcode::Shr if args.len() >= 2 => bitwise(e, BitwiseOp::Shr),
        Opcode::Ushr if args.len() >= 2 => bitwise(e, BitwiseOp::Ushr),
        Opcode::EqI if args.len() >= 2 => cmp_i(e, CompareOp::Eq),
        Opcode::NeI if args.len() >= 2 => cmp_i(e, CompareOp::Ne),
        Opcode::LtI if args.len() >= 2 => cmp_i(e, CompareOp::Lt),
        Opcode::LeI if args.len() >= 2 => cmp_i(e, CompareOp::Le),
        Opcode::GtI if args.len() >= 2 => cmp_i(e, CompareOp::Gt),
        Opcode::GeI if args.len() >= 2 => cmp_i(e, CompareOp::Ge),
        Opcode::NegI if !args.is_empty() => {
            e.emit(Instruction::UnaryI {
                op: UnaryIntOp::Neg,
                dst: dest,
                src: args[0],
            });
        }
        Opcode::NegF if !args.is_empty() => {
            e.emit(Instruction::UnaryF {
                op: UnaryFloatOp::Neg,
                dst: dest,
                src: args[0],
            });
        }
        Opcode::AbsF if !args.is_empty() => {
            e.emit(Instruction::UnaryF {
                op: UnaryFloatOp::Abs,
                dst: dest,
                src: args[0],
            });
        }
        Opcode::AtomicLoad if args.len() >= 2 => {
            e.emit(Instruction::AtomicLoad {
                dst: dest,
                ptr: args[0],
                ordering: 2,
                size: 8,
            });
        }
        Opcode::AtomicStore if args.len() >= 2 => {
            e.emit(Instruction::AtomicStore {
                ptr: args[0],
                val: args[1],
                ordering: 2,
                size: 8,
            });
            e.emit(Instruction::LoadNil { dst: dest });
        }
        Opcode::AtomicCas if args.len() >= 3 => {
            e.emit(Instruction::AtomicCas {
                dst: dest,
                ptr: args[0],
                expected: args[1],
                desired: args[2],
                ordering: 4,
                size: 8,
            });
        }
        Opcode::AtomicFence => {
            e.emit(Instruction::AtomicFence { ordering: 2 });
            e.emit(Instruction::LoadNil { dst: dest });
        }
        Opcode::Deref if !args.is_empty() => {
            e.emit(Instruction::Deref {
                dst: dest,
                ref_reg: args[0],
            });
        }
        Opcode::DerefMut if args.len() >= 2 => {
            e.emit(Instruction::DerefMut {
                ref_reg: args[0],
                value: args[1],
            });
            e.emit(Instruction::LoadNil { dst: dest });
        }
        Opcode::Unreachable => {
            e.emit(Instruction::Unreachable);
            e.emit(Instruction::LoadNil { dst: dest });
        }
        Opcode::LoadI => {
            e.emit(Instruction::LoadI {
                dst: dest,
                value: 0,
            });
        }
        Opcode::CvtIF => {
            let src = if !args.is_empty() { args[0] } else { dest };
            e.emit(Instruction::CvtIF { dst: dest, src });
        }
        Opcode::CvtFI => {
            let src = if !args.is_empty() { args[0] } else { dest };
            e.emit(Instruction::CvtFI {
                mode: FloatToIntMode::Trunc,
                dst: dest,
                src,
            });
        }
        _ => return false,
    }
    true
}

/// Mirror of `emit_intrinsic_opcode_with_mode`.
fn expand_with_mode(e: &mut Emitter, op: Opcode, mode: u8, args: &[Reg], dest: Reg) -> bool {
    match op {
        Opcode::AtomicLoad if !args.is_empty() => {
            e.emit(Instruction::AtomicLoad {
                dst: dest,
                ptr: args[0],
                ordering: mode,
                size: 8,
            });
            true
        }
        Opcode::AtomicStore if args.len() >= 2 => {
            e.emit(Instruction::AtomicStore {
                ptr: args[0],
                val: args[1],
                ordering: mode,
                size: 8,
            });
            e.emit(Instruction::LoadNil { dst: dest });
            true
        }
        Opcode::AtomicFence => {
            e.emit(Instruction::AtomicFence { ordering: mode });
            e.emit(Instruction::LoadNil { dst: dest });
            true
        }
        _ => expand_direct(e, op, args, dest),
    }
}

/// Mirror of `emit_intrinsic_opcode_with_size`.
fn expand_with_size(e: &mut Emitter, op: Opcode, size: u8, args: &[Reg], dest: Reg) -> bool {
    match op {
        Opcode::AtomicLoad if !args.is_empty() => {
            e.emit(Instruction::AtomicLoad {
                dst: dest,
                ptr: args[0],
                ordering: 1,
                size,
            });
            true
        }
        Opcode::AtomicStore if args.len() >= 2 => {
            e.emit(Instruction::AtomicStore {
                ptr: args[0],
                val: args[1],
                ordering: 2,
                size,
            });
            e.emit(Instruction::LoadNil { dst: dest });
            true
        }
        Opcode::AtomicCas if args.len() >= 3 => {
            e.emit(Instruction::AtomicCas {
                dst: dest,
                ptr: args[0],
                expected: args[1],
                desired: args[2],
                ordering: 4,
                size,
            });
            true
        }
        _ => expand_direct(e, op, args, dest),
    }
}

/// Mirror of `emit_arith_extended_unary` / `_binary` / `_ternary`.
fn arith_extended(e: &mut Emitter, sub: ArithSubOpcode, dest: Reg, srcs: &[Reg]) {
    e.emit(Instruction::ArithExtended {
        sub_op: sub.to_byte(),
        operands: extended_operands(dest, srcs),
    });
}

/// Encode the same register-sized ordering and unit result in source and archive wrappers.
pub(crate) fn ordered_fence(compiler_only: bool, order: Reg, dest: Reg) -> [Instruction; 2] {
    use crate::instruction::SyncSubOpcode;
    let scope = if compiler_only { SyncSubOpcode::CompilerFence } else { SyncSubOpcode::ThreadFence };
    let mut operands = Vec::new();
    crate::encoding::encode_reg(order, &mut operands);
    [Instruction::SyncExtended { sub_op: scope as u8, operands }, Instruction::LoadUnit { dst: dest }]
}

/// Mirror of the synthesizable arms of `emit_intrinsic_inline_sequence`.
fn expand_sequence(
    e: &mut Emitter,
    seq: InlineSequenceId,
    args: &[Reg],
    dest: Reg,
    byte_width: u8,
) -> bool {
    if let Some(operation) = raw_word_instruction(seq, dest, args) {
        e.emit(operation);
        return true;
    }
    match seq {
        InlineSequenceId::FenceSeq | InlineSequenceId::CompilerFenceSeq => {
            let [order] = args else { return false };
            for instruction in ordered_fence(seq == InlineSequenceId::CompilerFenceSeq, *order, dest) {
                e.emit(instruction);
            }
        }
        InlineSequenceId::CharGeneralCategory => {
            let [scalar] = args else { return false };
            e.emit(crate::unicode_category::instruction(dest, *scalar));
        }
        InlineSequenceId::TextAppendReserved => {
            e.emit(Instruction::TextExtended {
                sub_op: crate::instruction::TextSubOpcode::AppendReserved as u8,
                operands: extended_operands(dest, args),
            });
        }
        InlineSequenceId::TextSliceChecked => {
            e.emit(Instruction::TextExtended {
                sub_op: crate::instruction::TextSubOpcode::Slice as u8,
                operands: extended_operands(dest, args),
            });
        }
        InlineSequenceId::TextHasPrefix => {
            e.emit(Instruction::TextExtended {
                sub_op: crate::instruction::TextSubOpcode::HasPrefix as u8,
                operands: extended_operands(dest, args),
            });
        }
        InlineSequenceId::TextHasSuffix => {
            e.emit(Instruction::TextExtended {
                sub_op: crate::instruction::TextSubOpcode::HasSuffix as u8,
                operands: extended_operands(dest, args),
            });
        }
        InlineSequenceId::TextTrimChecked => {
            e.emit(Instruction::TextExtended {
                sub_op: crate::instruction::TextSubOpcode::Trim as u8,
                operands: extended_operands(dest, args),
            });
        }
        InlineSequenceId::TextSplitChecked => {
            e.emit(Instruction::TextExtended {
                sub_op: crate::instruction::TextSubOpcode::Split as u8,
                operands: extended_operands(dest, args),
            });
        }
        InlineSequenceId::TextFxHash => {
            e.emit(Instruction::TextExtended {
                sub_op: crate::instruction::TextSubOpcode::FxHash as u8,
                operands: extended_operands(dest, args),
            });
        }
        InlineSequenceId::TextEqChecked => {
            e.emit(Instruction::TextExtended {
                sub_op: crate::instruction::TextSubOpcode::Eq as u8,
                operands: extended_operands(dest, args),
            });
        }
        InlineSequenceId::TextCmpChecked => {
            e.emit(Instruction::TextExtended {
                sub_op: crate::instruction::TextSubOpcode::Cmp as u8,
                operands: extended_operands(dest, args),
            });
        }
        InlineSequenceId::TextTryZeroOwned => {
            e.emit(Instruction::TextExtended {
                sub_op: crate::instruction::TextSubOpcode::TryZeroOwned as u8,
                operands: extended_operands(dest, args),
            });
        }
        InlineSequenceId::MapStorageInit | InlineSequenceId::MapStorageTake | InlineSequenceId::MapStorageClearControl | InlineSequenceId::MapStorageProbeHash | InlineSequenceId::MapStorageProbeKey | InlineSequenceId::MapStorageReadValue | InlineSequenceId::MapStorageReplaceValue | InlineSequenceId::HeapSlotInit | InlineSequenceId::HeapSlotTake | InlineSequenceId::HeapSlotDrop | InlineSequenceId::HeapSlotTryReleaseCallable | InlineSequenceId::HeapSlotBorrow { .. }
            | InlineSequenceId::SharedSlotInit | InlineSequenceId::SharedSlotTake | InlineSequenceId::SharedSlotDrop => return false,
        InlineSequenceId::DequeStorageTake
        | InlineSequenceId::DequeStorageWrite
        | InlineSequenceId::DequeStorageResize
        | InlineSequenceId::DequeStorageRef
        | InlineSequenceId::DequeStorageRefMut
        | InlineSequenceId::DequeStorageSlice
        | InlineSequenceId::DequeStorageSliceMut
        | InlineSequenceId::ListStorageRead
        | InlineSequenceId::ListStorageWrite
        | InlineSequenceId::ListStorageMove
        | InlineSequenceId::ListStorageTransfer
        | InlineSequenceId::ListStorageResize => {
            let sub_op = match seq {
                InlineSequenceId::DequeStorageTake => crate::instruction::MemSubOpcode::DequeStorageTake,
                InlineSequenceId::DequeStorageWrite => crate::instruction::MemSubOpcode::DequeStorageWrite,
                InlineSequenceId::DequeStorageResize => crate::instruction::MemSubOpcode::DequeStorageResize,
                InlineSequenceId::DequeStorageRef => crate::instruction::MemSubOpcode::DequeStorageRef,
                InlineSequenceId::DequeStorageRefMut => crate::instruction::MemSubOpcode::DequeStorageRefMut,
                InlineSequenceId::DequeStorageSlice => crate::instruction::MemSubOpcode::DequeStorageSlice,
                InlineSequenceId::DequeStorageSliceMut => crate::instruction::MemSubOpcode::DequeStorageSliceMut,
                InlineSequenceId::ListStorageRead => {
                    crate::instruction::MemSubOpcode::ListStorageRead
                }
                InlineSequenceId::ListStorageWrite => {
                    crate::instruction::MemSubOpcode::ListStorageWrite
                }
                InlineSequenceId::ListStorageResize => {
                    crate::instruction::MemSubOpcode::ListStorageResize
                }
                InlineSequenceId::ListStorageTransfer => {
                    crate::instruction::MemSubOpcode::ListStorageTransfer
                }
                _ => crate::instruction::MemSubOpcode::ListStorageMove,
            };
            e.emit(Instruction::MemExtended {
                sub_op: sub_op.to_byte(),
                operands: extended_operands(dest, args),
            });
        }
        InlineSequenceId::ListStorageStride | InlineSequenceId::ListStorageEmptyLike => {
            let operation = if matches!(seq, InlineSequenceId::ListStorageEmptyLike) {
                crate::instruction::MemSubOpcode::ListStorageEmptyLike
            } else {
                crate::instruction::MemSubOpcode::ListStorageStride
            };
            e.emit(Instruction::MemExtended {
                sub_op: operation.to_byte(),
                operands: extended_operands(dest, args),
            });
        }
        InlineSequenceId::BytesFindByte if args.len() == 4 => {
            e.emit(Instruction::MemExtended {
                sub_op: crate::instruction::MemSubOpcode::BytesFindByte.to_byte(),
                operands: extended_operands(dest, args),
            });
        }
        InlineSequenceId::BytesCmp if args.len() == 6 => {
            e.emit(Instruction::MemExtended {
                sub_op: crate::instruction::MemSubOpcode::BytesCmp.to_byte(),
                operands: extended_operands(dest, args),
            });
        }
        InlineSequenceId::Memcpy | InlineSequenceId::Memmove | InlineSequenceId::Memset => {
            let Some(operations) = byte_span_instructions(seq, dest, args) else { return false };
            for operation in operations { e.emit(operation); }
        }
        InlineSequenceId::Memcmp | InlineSequenceId::MemcmpBytes if args.len() >= 3 => {
            let mut operands = Vec::<u8>::new();
            crate::encoding::encode_reg(dest, &mut operands);
            crate::encoding::encode_reg(args[0], &mut operands);
            crate::encoding::encode_reg(args[1], &mut operands);
            crate::encoding::encode_reg(args[2], &mut operands);
            e.emit(Instruction::FfiExtended {
                sub_op: 0x46, // CMemcmp
                operands,
            });
        }
        // The wrapper synthesis point has no call-site pointee type, so
        // it takes the default 8-byte Value stride — the same stride the
        // archived template body was compiled with (`ptr_offset<T>`'s
        // own signature resolves to the default). The `&unsafe Byte`
        // stride-1 refinement is call-site-only by design.
        InlineSequenceId::PtrOffset | InlineSequenceId::PtrSubSeq if args.len() >= 2 => {
            let sub_op = if matches!(seq, InlineSequenceId::PtrOffset) {
                0x13 // MemSubOpcode::PtrAdd (element-scaled ×8)
            } else {
                0x14 // MemSubOpcode::PtrSub (element-scaled ×8)
            };
            let mut operands = Vec::<u8>::new();
            crate::encoding::encode_reg(dest, &mut operands);
            crate::encoding::encode_reg(args[0], &mut operands);
            crate::encoding::encode_reg(args[1], &mut operands);
            e.emit(Instruction::MemExtended { sub_op, operands });
        }
        InlineSequenceId::CheckedAdd
        | InlineSequenceId::CheckedSub
        | InlineSequenceId::CheckedMul
        | InlineSequenceId::CheckedDiv
            if args.len() >= 2 =>
        {
            let sub_op = match seq {
                InlineSequenceId::CheckedAdd => ArithSubOpcode::CheckedAddI as u8,
                InlineSequenceId::CheckedSub => ArithSubOpcode::CheckedSubI as u8,
                InlineSequenceId::CheckedMul => ArithSubOpcode::CheckedMulI as u8,
                _ => ArithSubOpcode::CheckedDivI as u8,
            };
            let mut operands = Vec::<u8>::new();
            crate::encoding::encode_reg(dest, &mut operands);
            crate::encoding::encode_reg(args[0], &mut operands);
            crate::encoding::encode_reg(args[1], &mut operands);
            e.emit(Instruction::ArithExtended { sub_op, operands });
        }
        InlineSequenceId::OverflowingAdd
        | InlineSequenceId::OverflowingSub
        | InlineSequenceId::OverflowingMul
            if args.len() >= 2 =>
        {
            let sub_op = match seq {
                InlineSequenceId::OverflowingAdd => ArithSubOpcode::OverflowingAddI as u8,
                InlineSequenceId::OverflowingSub => ArithSubOpcode::OverflowingSubI as u8,
                _ => ArithSubOpcode::OverflowingMulI as u8,
            };
            let mut operands = Vec::<u8>::new();
            crate::encoding::encode_reg(dest, &mut operands);
            crate::encoding::encode_reg(args[0], &mut operands);
            crate::encoding::encode_reg(args[1], &mut operands);
            e.emit(Instruction::ArithExtended { sub_op, operands });
        }
        InlineSequenceId::AtomicFetchAdd
        | InlineSequenceId::AtomicFetchSub
        | InlineSequenceId::AtomicFetchAnd
        | InlineSequenceId::AtomicFetchOr
        | InlineSequenceId::AtomicFetchXor
            if args.len() >= 2 =>
        {
            // Mirrors the codegen arm: ONE indivisible RMW opcode, not
            // a load / modify / single-shot-CAS sequence that drops
            // updates when threads interleave.
            let op = match seq {
                InlineSequenceId::AtomicFetchAdd => AtomicRmwOp::Add,
                InlineSequenceId::AtomicFetchSub => AtomicRmwOp::Sub,
                InlineSequenceId::AtomicFetchAnd => AtomicRmwOp::And,
                InlineSequenceId::AtomicFetchOr => AtomicRmwOp::Or,
                _ => AtomicRmwOp::Xor,
            };
            e.emit(op.encode(dest, args[0], args[1], byte_width));
        }
        InlineSequenceId::AtomicExchange if args.len() >= 2 => {
            // The swap form of the same indivisible RMW opcode. Kept in
            // lockstep with the codegen inline path and the fetch arm
            // above so the wrapper-synthesis and call-site emitters can
            // never disagree on how an atomic exchange lowers.
            e.emit(AtomicRmwOp::Xchg.encode(dest, args[0], args[1], byte_width));
        }
        InlineSequenceId::Clz => arith_extended(e, ArithSubOpcode::Clz, dest, args),
        InlineSequenceId::Ctz => arith_extended(e, ArithSubOpcode::Ctz, dest, args),
        InlineSequenceId::ClzU32 => {
            let clz_tmp = e.alloc_temp();
            arith_extended(e, ArithSubOpcode::Clz, clz_tmp, args);
            let thirty_two = e.alloc_temp();
            e.emit(Instruction::LoadI {
                dst: thirty_two,
                value: 32,
            });
            e.emit(Instruction::BinaryI {
                op: BinaryIntOp::Sub,
                dst: dest,
                a: clz_tmp,
                b: thirty_two,
            });
        }
        InlineSequenceId::CtzU32 if !args.is_empty() => {
            let guard = e.alloc_temp();
            e.emit(Instruction::LoadI {
                dst: guard,
                value: 1i64 << 32,
            });
            let masked = e.alloc_temp();
            e.emit(Instruction::Bitwise {
                op: BitwiseOp::Or,
                dst: masked,
                a: args[0],
                b: guard,
            });
            arith_extended(e, ArithSubOpcode::Ctz, dest, &[masked]);
        }
        InlineSequenceId::Ilog2 => {
            let clz_tmp = e.alloc_temp();
            arith_extended(e, ArithSubOpcode::Clz, clz_tmp, args);
            let sixty_three = e.alloc_temp();
            e.emit(Instruction::LoadI {
                dst: sixty_three,
                value: 63,
            });
            e.emit(Instruction::BinaryI {
                op: BinaryIntOp::Sub,
                dst: dest,
                a: sixty_three,
                b: clz_tmp,
            });
        }
        InlineSequenceId::Popcnt => arith_extended(e, ArithSubOpcode::Popcnt, dest, args),
        InlineSequenceId::Bswap => arith_extended(e, ArithSubOpcode::Bswap, dest, args),
        InlineSequenceId::Bitreverse => {
            arith_extended(e, ArithSubOpcode::BitReverse, dest, args)
        }
        InlineSequenceId::ByteSwapBits => {
            let rev_tmp = e.alloc_temp();
            arith_extended(e, ArithSubOpcode::BitReverse, rev_tmp, args);
            arith_extended(e, ArithSubOpcode::Bswap, dest, &[rev_tmp]);
        }
        InlineSequenceId::NullPtr => {
            e.emit(Instruction::LoadI {
                dst: dest,
                value: 0,
            });
        }
        InlineSequenceId::PtrIsNull if !args.is_empty() => {
            e.emit(pointer_is_null(dest, args[0]));
        }
        InlineSequenceId::RotateLeft => {
            arith_extended(e, ArithSubOpcode::RotateLeft, dest, args)
        }
        InlineSequenceId::RotateRight => {
            arith_extended(e, ArithSubOpcode::RotateRight, dest, args)
        }
        InlineSequenceId::Fshl if args.len() >= 3 => {
            arith_extended(e, ArithSubOpcode::FunnelShiftLeft, dest, args)
        }
        InlineSequenceId::Fshr if args.len() >= 3 => {
            arith_extended(e, ArithSubOpcode::FunnelShiftRight, dest, args)
        }
        InlineSequenceId::F32ToBits
        | InlineSequenceId::F32FromBits
        | InlineSequenceId::F64ToBits
        | InlineSequenceId::F64FromBits => {
            let sub = match seq {
                InlineSequenceId::F32ToBits => ArithSubOpcode::F32ToBits,
                InlineSequenceId::F32FromBits => ArithSubOpcode::F32FromBits,
                InlineSequenceId::F64ToBits => ArithSubOpcode::F64ToBits,
                _ => ArithSubOpcode::F64FromBits,
            };
            let src = if !args.is_empty() { args[0] } else { dest };
            e.emit(Instruction::ArithExtended {
                sub_op: sub as u8,
                operands: extended_operands(dest, &[src]),
            });
        }
        InlineSequenceId::ToLeBytes | InlineSequenceId::ToBeBytes => {
            let src = if !args.is_empty() { args[0] } else { dest };
            let temporaries = [e.alloc_temp(), e.alloc_temp(), e.alloc_temp(), e.alloc_temp()];
            for instruction in fixed_endian_bytes(
                src, dest, byte_width, seq == InlineSequenceId::ToLeBytes, temporaries,
            ) {
                e.emit(instruction);
            }
        }
        InlineSequenceId::FromLeBytes | InlineSequenceId::FromBeBytes => {
            let width = byte_width as usize;
            let src = if !args.is_empty() { args[0] } else { dest };
            e.emit(Instruction::LoadI {
                dst: dest,
                value: 0,
            });
            let byte_reg = e.alloc_temp();
            let shifted_reg = e.alloc_temp();
            let idx_reg = e.alloc_temp();
            let shift_amt = e.alloc_temp();
            for i in 0..width {
                e.emit(Instruction::LoadI {
                    dst: idx_reg,
                    value: i as i64,
                });
                e.emit(Instruction::GetE {
                    dst: byte_reg,
                    arr: src,
                    idx: idx_reg,
                });
                let shift_bits = if matches!(seq, InlineSequenceId::FromLeBytes) {
                    i * 8
                } else {
                    (width - 1 - i) * 8
                };
                if shift_bits == 0 {
                    e.emit(Instruction::Bitwise {
                        op: BitwiseOp::Or,
                        dst: dest,
                        a: dest,
                        b: byte_reg,
                    });
                } else {
                    e.emit(Instruction::LoadI {
                        dst: shift_amt,
                        value: shift_bits as i64,
                    });
                    e.emit(Instruction::Bitwise {
                        op: BitwiseOp::Shl,
                        dst: shifted_reg,
                        a: byte_reg,
                        b: shift_amt,
                    });
                    e.emit(Instruction::Bitwise {
                        op: BitwiseOp::Or,
                        dst: dest,
                        a: dest,
                        b: shifted_reg,
                    });
                }
            }
        }
        InlineSequenceId::Forget => {
            let [owned] = args else { return false };
            e.emit(Instruction::LoadUnit { dst: *owned });
            e.emit(Instruction::LoadUnit { dst: dest });
        }
        InlineSequenceId::DropInPlace => {
            if !args.is_empty() {
                e.emit(Instruction::ChkRef { ref_reg: args[0] });
            }
            e.emit(Instruction::LoadNil { dst: dest });
        }
        // A register-only fallback has no source declaration for its pointee.
        InlineSequenceId::MakeSlice { .. } => return false,
        InlineSequenceId::CbgrDealloc => {
            let mut operands = Vec::<u8>::new();
            crate::encoding::encode_reg(dest, &mut operands);
            for a in args {
                crate::encoding::encode_reg(*a, &mut operands);
            }
            e.emit(Instruction::CbgrExtended {
                sub_op: 0x62, // CbgrSubOpcode::Dealloc
                operands,
            });
        }
        _ => return false,
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::intrinsics::lookup_intrinsic;

    fn expand_by_name(name: &str) -> WrapperBody {
        let info = lookup_intrinsic(name).unwrap_or_else(|| panic!("no registry entry: {name}"));
        expand_intrinsic_wrapper(info.intrinsic)
            .unwrap_or_else(|| panic!("not synthesizable: {name}"))
    }

    /// `eq` (DirectOpcode(EqI)): CmpI Eq r2 <- r0, r1; Ret r2 — the
    /// wrapper twin of the `Opcode::EqI` arm in
    /// `emit_intrinsic_direct_opcode`.
    #[test]
    fn eq_wrapper_is_cmpi_ret() {
        let body = expand_by_name("eq");
        assert_eq!(
            body.instructions,
            vec![
                Instruction::CmpI {
                    op: CompareOp::Eq,
                    dst: Reg(2),
                    a: Reg(0),
                    b: Reg(1),
                },
                Instruction::Ret { value: Reg(2) },
            ]
        );
        assert_eq!(body.register_count, 3);
    }

    /// `wrapping_add` (DirectOpcode(AddI)) — i64 wraparound semantics
    /// come from BinaryI::Add exactly as the template body does.
    #[test]
    fn wrapping_add_wrapper_is_binaryi_ret() {
        let body = expand_by_name("wrapping_add");
        assert_eq!(
            body.instructions,
            vec![
                Instruction::BinaryI {
                    op: BinaryIntOp::Add,
                    dst: Reg(2),
                    a: Reg(0),
                    b: Reg(1),
                },
                Instruction::Ret { value: Reg(2) },
            ]
        );
    }

    /// `clz` (InlineSequence(Clz)): ArithExtended sub=Clz operands
    /// [dst=r1, src=r0]; Ret r1.
    #[test]
    fn clz_wrapper_is_arith_extended() {
        let body = expand_by_name("clz");
        assert_eq!(
            body.instructions,
            vec![
                Instruction::ArithExtended {
                    sub_op: ArithSubOpcode::Clz.to_byte(),
                    operands: vec![1, 0],
                },
                Instruction::Ret { value: Reg(1) },
            ]
        );
    }

    /// A name-only wrapper has no integer layout. Emitting the previous
    /// three-register body lost the declaration before either tier ran.
    #[test]
    fn bounded_arithmetic_requires_source_declarations() {
        for name in ["saturating_add", "saturating_sub", "saturating_mul",
                     "checked_add", "checked_sub", "checked_mul"] {
            let info = lookup_intrinsic(name).unwrap();
            assert!(matches!(info.intrinsic.strategy, CodegenStrategy::BoundedInteger(_)));
            assert!(expand_intrinsic_wrapper(info.intrinsic).is_none(), "{name}");
        }
    }

    /// Endian wrappers use the same packed carrier as inline expansion.
    #[test]
    fn to_le_bytes_wrapper_shape() {
        let body = expand_by_name("to_le_bytes");
        assert!(matches!(body.instructions.last(), Some(Instruction::Ret { value: Reg(1) })));
        let allocations = body.instructions.iter().filter(|instruction| matches!(
            instruction, Instruction::MemExtended { sub_op: 0x30, .. }
        )).count();
        let stores = body.instructions.iter().filter(|instruction| matches!(
            instruction, Instruction::MemExtended { sub_op: 0x33, .. }
        )).count();
        assert_eq!(allocations, 1);
        assert_eq!(stores, 8);
        assert!(!body.instructions.iter().any(|instruction| matches!(
            instruction, Instruction::NewList { .. } | Instruction::ListPush { .. }
        )));
    }

    /// `ptr_offset` keeps the default 8-byte Value stride (FfiExtended
    /// PtrAdd 0x63) — the call-site stride-1 byte-buffer refinement is
    /// deliberately out of wrapper scope.
    #[test]
    fn ptr_offset_wrapper_is_ptradd() {
        let body = expand_by_name("ptr_offset");
        assert_eq!(
            body.instructions,
            vec![
                Instruction::MemExtended {
                    sub_op: 0x13, // MemSubOpcode::PtrAdd
                    operands: vec![2, 0, 1],
                },
                Instruction::Ret { value: Reg(2) },
            ]
        );
    }

    /// Family-B runtime-raw declarations (`__async_read_raw` …) have no
    /// registry entry — the synthesis must refuse them so they stay
    /// loudly unresolved rather than silently nil.
    #[test]
    fn runtime_raw_names_are_not_synthesizable() {
        assert!(lookup_intrinsic("__async_read_raw").is_none());
    }
}
