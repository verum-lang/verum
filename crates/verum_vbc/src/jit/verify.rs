#![allow(missing_docs)]
//! Verified scalar region admission for the T6607 baseline JIT prototype.
//!
//! Consumes compiler-supplied [`TypedExecutionFacts`] and decodes VBC bytecode
//! through the canonical [`crate::bytecode::decode_instruction`] decoder.
//! Rejects any unverified instruction, out-of-range register, misaligned branch
//! target, mismatched bytecode digest, or ambiguous slot representation so
//! unverified code can never reach native emission.

use crate::bytecode::decode_instruction;
use crate::instruction::{
    BinaryFloatOp, BinaryIntOp, BitwiseOp, CompareOp, FloatToIntMode, Instruction, UnaryFloatOp,
    UnaryIntOp,
};
use crate::module::{Constant, FunctionId, VbcModule};
use crate::typed_facts::{TypedExecutionFacts, TypedFactsError, ValueRep};
use crate::types::{TypeId, TypeRef};
use verum_common::{List, Map, Text};

/// Maximum VBC register window admitted by the compact baseline emitter.
/// Keeps every scaled 64-bit load/store offset (`reg * 8 <= 2040`) inside
/// AArch64's single-instruction 12-bit unsigned offset range (`<= 32760`) and
/// keeps callee native stack frames inside `SUB SP, SP, #imm12` (`<= 4095`).
pub const MAX_JIT_REGISTERS: u16 = 256;

/// Maximum instructions admitted in a single baseline scalar region.
pub const MAX_JIT_INSTRUCTIONS: usize = 8192;

/// Verified direct native call target resolved through [`JitCache`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VerifiedNativeCall {
    /// Pinned RX code entry address owned by the active image's `JitCache`.
    pub entry_ptr: usize,
    /// Callee VBC register count (`<= MAX_JIT_REGISTERS`).
    pub callee_reg_count: u16,
    /// Verified scalar return slot kind of the callee.
    pub callee_return_kind: ScalarSlotKind,
}

/// One decoded instruction paired with its exact VBC byte offsets.
#[derive(Debug, Clone)]
pub struct VerifiedInstruction {
    /// Byte offset of the start of this instruction within the function body.
    pub pc: u32,
    /// Byte offset immediately following this instruction (branch offset base).
    pub next_pc: u32,
    /// Canonical decoded instruction.
    pub instr: Instruction,
    /// For branch instructions: resolved target instruction index and whether
    /// it is a backward edge (`target_pc <= pc`) requiring a fuel check.
    pub branch_target: Option<(usize, u32, bool)>,
    /// Resolved 64-bit constant bits for `LoadK` (`Constant::Int` / `Constant::Float`).
    pub const_bits: Option<i64>,
    /// When true, the emitter lowers this instruction to a cold deopt exit
    /// (`STATUS_DEOPT_TO_TIER0`) at exact `self.pc` so Tier-0 executes it
    /// losslessly (e.g. trailing `DebugPrint` after a verified scalar loop).
    pub deopt_to_tier0: bool,
    /// Verified direct pure-scalar native callee for `Instruction::Call`.
    pub native_callee: Option<VerifiedNativeCall>,
}

/// Statically verified scalar representation of a VBC register slot inside a
/// [`VerifiedScalarRegion`], enabling exact deopt-to-Tier-0 `Value` marshaling.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ScalarSlotKind {
    Unknown,
    Int,
    Float,
    Bool,
    Unit,
}

/// Verified scalar VBC region ready for native baseline emission.
#[derive(Debug, Clone)]
pub struct VerifiedScalarRegion {
    pub func_id: FunctionId,
    pub register_count: u16,
    pub param_count: usize,
    pub param_reps: List<ValueRep>,
    pub return_rep: ValueRep,
    pub returns_unit: bool,
    pub has_backedge: bool,
    pub has_deopt_ops: bool,
    pub slot_kinds: List<ScalarSlotKind>,
    pub bytecode_digest: [u8; 32],
    pub bytecode_len: usize,
    pub instructions: List<VerifiedInstruction>,
    pub pc_to_index: Map<u32, usize>,
}

impl VerifiedScalarRegion {
    /// Scalar slot kind of the function's return value (for native callers).
    pub fn return_slot_kind(&self) -> ScalarSlotKind {
        if self.returns_unit {
            ScalarSlotKind::Unit
        } else {
            rep_to_slot_kind(self.return_rep)
        }
    }
}

/// Explicit rejection reasons when a function cannot enter the baseline JIT.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum JitRejectReason {
    MissingTypedFacts(FunctionId),
    InvalidTypedFacts(TypedFactsError),
    NotPureNoAlloc(FunctionId),
    UnsupportedValueRep {
        function_id: FunctionId,
        detail: Text,
    },
    RegisterWindowTooLarge {
        register_count: u16,
        limit: u16,
    },
    EmptyOrMissingBody(FunctionId),
    RegionTooLarge {
        instruction_count: usize,
        limit: usize,
    },
    DecodeFailed {
        pc: u32,
        detail: Text,
    },
    UnsupportedInstruction {
        pc: u32,
        detail: Text,
    },
    RegisterOutOfBounds {
        pc: u32,
        reg: u16,
        register_count: u16,
    },
    InvalidBranchTarget {
        pc: u32,
        target: i64,
    },
}

impl std::fmt::Display for JitRejectReason {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::MissingTypedFacts(fid) => {
                write!(f, "FunctionId({}) has no verified TypedExecutionFacts", fid.0)
            }
            Self::InvalidTypedFacts(e) => write!(f, "TypedExecutionFacts rejected: {e}"),
            Self::NotPureNoAlloc(fid) => {
                write!(f, "FunctionId({}) is not proven pure_no_alloc", fid.0)
            }
            Self::UnsupportedValueRep {
                function_id,
                detail,
            } => write!(
                f,
                "FunctionId({}) has non-scalar ValueRep: {detail}",
                function_id.0
            ),
            Self::RegisterWindowTooLarge {
                register_count,
                limit,
            } => write!(
                f,
                "register_count {register_count} exceeds baseline JIT limit {limit}"
            ),
            Self::EmptyOrMissingBody(fid) => {
                write!(f, "FunctionId({}) has empty or missing bytecode", fid.0)
            }
            Self::RegionTooLarge {
                instruction_count,
                limit,
            } => write!(
                f,
                "region has {instruction_count} instructions (limit {limit})"
            ),
            Self::DecodeFailed { pc, detail } => {
                write!(f, "VBC decode failed at pc={pc}: {detail}")
            }
            Self::UnsupportedInstruction { pc, detail } => {
                write!(f, "unsupported instruction at pc={pc}: {detail}")
            }
            Self::RegisterOutOfBounds {
                pc,
                reg,
                register_count,
            } => write!(
                f,
                "register r{reg} out of bounds (< {register_count}) at pc={pc}"
            ),
            Self::InvalidBranchTarget { pc, target } => {
                write!(f, "branch at pc={pc} targets non-boundary offset {target}")
            }
        }
    }
}

impl std::error::Error for JitRejectReason {}

pub(crate) fn is_scalar_rep(rep: ValueRep) -> bool {
    matches!(
        rep,
        ValueRep::UnboxedI64 | ValueRep::UnboxedF64 | ValueRep::UnboxedBool
    )
}

pub(crate) fn rep_to_slot_kind(rep: ValueRep) -> ScalarSlotKind {
    match rep {
        ValueRep::UnboxedI64 => ScalarSlotKind::Int,
        ValueRep::UnboxedF64 => ScalarSlotKind::Float,
        ValueRep::UnboxedBool => ScalarSlotKind::Bool,
        _ => ScalarSlotKind::Unknown,
    }
}

fn is_trivial_scalar_type_ref(ty: &TypeRef) -> bool {
    matches!(
        ty,
        TypeRef::Concrete(id)
            if *id == TypeId::INT
                || *id == TypeId::FLOAT
                || *id == TypeId::BOOL
                || *id == TypeId::UNIT
    )
}

/// Verify that `func_id` in `module` satisfies every precondition of the
/// compact scalar baseline JIT using `facts` (standalone, strictly pure).
pub fn verify_scalar_region(
    module: &VbcModule,
    func_id: FunctionId,
    facts: &TypedExecutionFacts,
) -> Result<VerifiedScalarRegion, JitRejectReason> {
    verify_scalar_region_with_callees(module, func_id, facts, false, &mut |_| None)
}

/// Verify `func_id` in `module` against `facts`, optionally resolving direct
/// pure-scalar callees into pinned native entry points via `resolve_callee`.
/// When `allow_entry_cold_deopt` is true, a `() -> ()` entry function containing
/// a verified scalar loop may deopt cleanly to Tier-0 at trailing effectful ops
/// (such as `DebugPrint`); all other non-pure functions fail closed.
pub fn verify_scalar_region_with_callees(
    module: &VbcModule,
    func_id: FunctionId,
    facts: &TypedExecutionFacts,
    allow_entry_cold_deopt: bool,
    resolve_callee: &mut dyn FnMut(FunctionId) -> Option<VerifiedNativeCall>,
) -> Result<VerifiedScalarRegion, JitRejectReason> {
    let fact = facts
        .get(func_id)
        .ok_or(JitRejectReason::MissingTypedFacts(func_id))?;

    // Re-verify exact bytecode digest and descriptor arity against the live module.
    let desc = module
        .get_function(func_id)
        .ok_or(JitRejectReason::InvalidTypedFacts(
            TypedFactsError::FunctionNotFound(func_id),
        ))?;
    if desc.params.len() != fact.param_reps.len() {
        return Err(JitRejectReason::InvalidTypedFacts(
            TypedFactsError::ArityMismatch {
                function_id: func_id,
                expected: desc.params.len(),
                actual: fact.param_reps.len(),
            },
        ));
    }
    if fact.param_reps.len() != fact.param_ownership.len() {
        return Err(JitRejectReason::InvalidTypedFacts(
            TypedFactsError::OwnershipLengthMismatch {
                function_id: func_id,
                reps: fact.param_reps.len(),
                ownership: fact.param_ownership.len(),
            },
        ));
    }
    let actual_digest = TypedExecutionFacts::function_bytecode_digest(module, func_id)
        .map_err(JitRejectReason::InvalidTypedFacts)?;
    if actual_digest != fact.bytecode_digest {
        return Err(JitRejectReason::InvalidTypedFacts(
            TypedFactsError::BytecodeDigestMismatch(func_id),
        ));
    }

    for (idx, rep) in fact.param_reps.iter().enumerate() {
        if !is_scalar_rep(*rep) {
            return Err(JitRejectReason::UnsupportedValueRep {
                function_id: func_id,
                detail: format!("param {idx} has {rep:?}").into(),
            });
        }
    }
    let returns_unit = fact.return_rep == ValueRep::TaggedValue
        && desc.return_type == TypeRef::Concrete(TypeId::UNIT)
        && desc
            .semantic_return
            .as_ref()
            .is_none_or(|t| *t == TypeRef::Concrete(TypeId::UNIT));
    if !is_scalar_rep(fact.return_rep) && !returns_unit {
        return Err(JitRejectReason::UnsupportedValueRep {
            function_id: func_id,
            detail: format!("return has {:?}", fact.return_rep).into(),
        });
    }
    if desc.register_count > MAX_JIT_REGISTERS {
        return Err(JitRejectReason::RegisterWindowTooLarge {
            register_count: desc.register_count,
            limit: MAX_JIT_REGISTERS,
        });
    }
    let start = desc.bytecode_offset as usize;
    let len = desc.bytecode_length as usize;
    if len == 0 {
        return Err(JitRejectReason::EmptyOrMissingBody(func_id));
    }
    let end = start
        .checked_add(len)
        .ok_or(JitRejectReason::EmptyOrMissingBody(func_id))?;
    let body = module
        .bytecode
        .get(start..end)
        .ok_or(JitRejectReason::EmptyOrMissingBody(func_id))?;

    // Pure-no-alloc functions must admit 100% of instructions cleanly (no cold
    // deopt ops). Non-pure `() -> ()` entry functions (e.g. `fn main()` ending
    // with `DebugPrint`) may admit cold deopt exits ONLY when explicitly
    // enabled (`allow_entry_cold_deopt`), they contain a verified scalar
    // backedge loop and at least one explicit cold deopt op, and instruction 0
    // is not itself a deopt.
    let allow_cold_deopt =
        allow_entry_cold_deopt && !fact.pure_no_alloc && returns_unit && desc.params.is_empty();
    if !fact.pure_no_alloc && !allow_cold_deopt {
        return Err(JitRejectReason::NotPureNoAlloc(func_id));
    }

    let mut instructions: List<VerifiedInstruction> = List::new();
    let mut pc_to_index: Map<u32, usize> = Map::new();
    let mut slot_kinds: List<ScalarSlotKind> =
        List::from_elem(ScalarSlotKind::Unknown, usize::from(desc.register_count));
    for (idx, &rep) in fact.param_reps.iter().enumerate() {
        if idx < slot_kinds.len() {
            slot_kinds[idx] = rep_to_slot_kind(rep);
        }
    }
    let mut mov_edges: List<(u32, usize, usize)> = List::new();
    let mut has_deopt_ops = false;
    let mut offset = 0usize;
    let reg_limit = desc.register_count;
    let check_reg = |pc: u32, r: crate::instruction::Reg| -> Result<(), JitRejectReason> {
        if r.0 >= reg_limit {
            Err(JitRejectReason::RegisterOutOfBounds {
                pc,
                reg: r.0,
                register_count: reg_limit,
            })
        } else {
            Ok(())
        }
    };
    let unify_slot = |kinds: &mut List<ScalarSlotKind>,
                      pc: u32,
                      r: crate::instruction::Reg,
                      expected: ScalarSlotKind|
     -> Result<(), JitRejectReason> {
        let cur = kinds[usize::from(r.0)];
        if cur == ScalarSlotKind::Unknown {
            kinds[usize::from(r.0)] = expected;
            Ok(())
        } else if cur == expected {
            Ok(())
        } else {
            Err(JitRejectReason::UnsupportedInstruction {
                pc,
                detail: format!(
                    "mixed register representation on r{}: {:?} vs {:?}",
                    r.0, cur, expected
                )
                .into(),
            })
        }
    };

    while offset < body.len() {
        if instructions.len() >= MAX_JIT_INSTRUCTIONS {
            return Err(JitRejectReason::RegionTooLarge {
                instruction_count: instructions.len() + 1,
                limit: MAX_JIT_INSTRUCTIONS,
            });
        }
        let pc = offset as u32;
        let instr =
            decode_instruction(body, &mut offset).map_err(|e| JitRejectReason::DecodeFailed {
                pc,
                detail: format!("{e}").into(),
            })?;
        let next_pc = offset as u32;
        let mut const_bits: Option<i64> = None;
        let mut deopt_to_tier0 = false;
        let mut native_callee: Option<VerifiedNativeCall> = None;

        match &instr {
            Instruction::Nop => {}
            Instruction::Mov { dst, src } => {
                check_reg(pc, *dst)?;
                check_reg(pc, *src)?;
                mov_edges.push((pc, usize::from(dst.0), usize::from(src.0)));
            }
            Instruction::LoadI { dst, .. } | Instruction::LoadSmallI { dst, .. } => {
                check_reg(pc, *dst)?;
                unify_slot(&mut slot_kinds, pc, *dst, ScalarSlotKind::Int)?;
            }
            Instruction::LoadF { dst, .. } => {
                check_reg(pc, *dst)?;
                unify_slot(&mut slot_kinds, pc, *dst, ScalarSlotKind::Float)?;
            }
            Instruction::LoadK { dst, const_id } => {
                check_reg(pc, *dst)?;
                match module.constants.get(*const_id as usize) {
                    Some(Constant::Int(v)) => {
                        unify_slot(&mut slot_kinds, pc, *dst, ScalarSlotKind::Int)?;
                        const_bits = Some(*v);
                    }
                    Some(Constant::Float(v)) => {
                        unify_slot(&mut slot_kinds, pc, *dst, ScalarSlotKind::Float)?;
                        const_bits = Some(v.to_bits() as i64);
                    }
                    _ if allow_cold_deopt => {
                        deopt_to_tier0 = true;
                        has_deopt_ops = true;
                    }
                    _ => {
                        return Err(JitRejectReason::UnsupportedInstruction {
                            pc,
                            detail: format!("LoadK non-scalar constant #{const_id}").into(),
                        });
                    }
                }
            }
            Instruction::LoadTrue { dst } | Instruction::LoadFalse { dst } => {
                check_reg(pc, *dst)?;
                unify_slot(&mut slot_kinds, pc, *dst, ScalarSlotKind::Bool)?;
            }
            Instruction::LoadUnit { dst } => {
                check_reg(pc, *dst)?;
                unify_slot(&mut slot_kinds, pc, *dst, ScalarSlotKind::Unit)?;
            }
            Instruction::DropTyped { src, type_ref } => {
                check_reg(pc, *src)?;
                if !is_trivial_scalar_type_ref(type_ref) {
                    if allow_cold_deopt {
                        deopt_to_tier0 = true;
                        has_deopt_ops = true;
                    } else {
                        return Err(JitRejectReason::UnsupportedInstruction {
                            pc,
                            detail: format!("non-scalar DropTyped {type_ref:?}").into(),
                        });
                    }
                }
            }
            Instruction::CloneTyped { dst, src, type_ref } => {
                check_reg(pc, *dst)?;
                check_reg(pc, *src)?;
                if is_trivial_scalar_type_ref(type_ref) {
                    mov_edges.push((pc, usize::from(dst.0), usize::from(src.0)));
                } else if allow_cold_deopt {
                    deopt_to_tier0 = true;
                    has_deopt_ops = true;
                } else {
                    return Err(JitRejectReason::UnsupportedInstruction {
                        pc,
                        detail: format!("non-scalar CloneTyped {type_ref:?}").into(),
                    });
                }
            }
            Instruction::Not { dst, src } => {
                check_reg(pc, *dst)?;
                check_reg(pc, *src)?;
                unify_slot(&mut slot_kinds, pc, *src, ScalarSlotKind::Bool)?;
                unify_slot(&mut slot_kinds, pc, *dst, ScalarSlotKind::Bool)?;
            }
            Instruction::CvtIF { dst, src } => {
                check_reg(pc, *dst)?;
                check_reg(pc, *src)?;
                unify_slot(&mut slot_kinds, pc, *src, ScalarSlotKind::Int)?;
                unify_slot(&mut slot_kinds, pc, *dst, ScalarSlotKind::Float)?;
            }
            Instruction::CvtBI { dst, src } => {
                check_reg(pc, *dst)?;
                check_reg(pc, *src)?;
                unify_slot(&mut slot_kinds, pc, *src, ScalarSlotKind::Bool)?;
                unify_slot(&mut slot_kinds, pc, *dst, ScalarSlotKind::Int)?;
            }
            Instruction::CvtFI { mode, dst, src } => {
                match mode {
                    FloatToIntMode::Trunc
                    | FloatToIntMode::Floor
                    | FloatToIntMode::Ceil
                    | FloatToIntMode::Round => {}
                }
                check_reg(pc, *dst)?;
                check_reg(pc, *src)?;
                unify_slot(&mut slot_kinds, pc, *src, ScalarSlotKind::Float)?;
                unify_slot(&mut slot_kinds, pc, *dst, ScalarSlotKind::Int)?;
            }
            Instruction::BinaryI { op, dst, a, b } => {
                match op {
                    BinaryIntOp::Add
                    | BinaryIntOp::Sub
                    | BinaryIntOp::Mul
                    | BinaryIntOp::Div
                    | BinaryIntOp::Mod => {}
                    other => {
                        return Err(JitRejectReason::UnsupportedInstruction {
                            pc,
                            detail: format!("BinaryIntOp::{other:?}").into(),
                        });
                    }
                }
                check_reg(pc, *dst)?;
                check_reg(pc, *a)?;
                check_reg(pc, *b)?;
                unify_slot(&mut slot_kinds, pc, *dst, ScalarSlotKind::Int)?;
                unify_slot(&mut slot_kinds, pc, *a, ScalarSlotKind::Int)?;
                unify_slot(&mut slot_kinds, pc, *b, ScalarSlotKind::Int)?;
            }
            Instruction::UnaryI { op, dst, src } => {
                match op {
                    UnaryIntOp::Neg | UnaryIntOp::Abs | UnaryIntOp::Inc | UnaryIntOp::Dec => {}
                }
                check_reg(pc, *dst)?;
                check_reg(pc, *src)?;
                unify_slot(&mut slot_kinds, pc, *dst, ScalarSlotKind::Int)?;
                unify_slot(&mut slot_kinds, pc, *src, ScalarSlotKind::Int)?;
            }
            Instruction::BinaryF { op, dst, a, b } => {
                match op {
                    BinaryFloatOp::Add
                    | BinaryFloatOp::Sub
                    | BinaryFloatOp::Mul
                    | BinaryFloatOp::Div => {}
                    other => {
                        return Err(JitRejectReason::UnsupportedInstruction {
                            pc,
                            detail: format!("BinaryFloatOp::{other:?}").into(),
                        });
                    }
                }
                check_reg(pc, *dst)?;
                check_reg(pc, *a)?;
                check_reg(pc, *b)?;
                unify_slot(&mut slot_kinds, pc, *dst, ScalarSlotKind::Float)?;
                unify_slot(&mut slot_kinds, pc, *a, ScalarSlotKind::Float)?;
                unify_slot(&mut slot_kinds, pc, *b, ScalarSlotKind::Float)?;
            }
            Instruction::UnaryF { op, dst, src } => {
                match op {
                    UnaryFloatOp::Neg | UnaryFloatOp::Abs | UnaryFloatOp::Sqrt => {}
                    other => {
                        return Err(JitRejectReason::UnsupportedInstruction {
                            pc,
                            detail: format!("UnaryFloatOp::{other:?}").into(),
                        });
                    }
                }
                check_reg(pc, *dst)?;
                check_reg(pc, *src)?;
                unify_slot(&mut slot_kinds, pc, *dst, ScalarSlotKind::Float)?;
                unify_slot(&mut slot_kinds, pc, *src, ScalarSlotKind::Float)?;
            }
            Instruction::Bitwise { op, dst, a, b } => {
                match op {
                    BitwiseOp::And
                    | BitwiseOp::Or
                    | BitwiseOp::Xor
                    | BitwiseOp::Not
                    | BitwiseOp::Shl
                    | BitwiseOp::Shr
                    | BitwiseOp::Ushr => {}
                }
                check_reg(pc, *dst)?;
                check_reg(pc, *a)?;
                check_reg(pc, *b)?;
                unify_slot(&mut slot_kinds, pc, *dst, ScalarSlotKind::Int)?;
                unify_slot(&mut slot_kinds, pc, *a, ScalarSlotKind::Int)?;
                if !matches!(op, BitwiseOp::Not) {
                    unify_slot(&mut slot_kinds, pc, *b, ScalarSlotKind::Int)?;
                }
            }
            Instruction::CmpI { op, dst, a, b } => {
                match op {
                    CompareOp::Eq
                    | CompareOp::Ne
                    | CompareOp::Lt
                    | CompareOp::Le
                    | CompareOp::Gt
                    | CompareOp::Ge => {}
                }
                check_reg(pc, *dst)?;
                check_reg(pc, *a)?;
                check_reg(pc, *b)?;
                unify_slot(&mut slot_kinds, pc, *dst, ScalarSlotKind::Bool)?;
                unify_slot(&mut slot_kinds, pc, *a, ScalarSlotKind::Int)?;
                unify_slot(&mut slot_kinds, pc, *b, ScalarSlotKind::Int)?;
            }
            Instruction::CmpF { op, dst, a, b } => {
                match op {
                    CompareOp::Eq
                    | CompareOp::Ne
                    | CompareOp::Lt
                    | CompareOp::Le
                    | CompareOp::Gt
                    | CompareOp::Ge => {}
                }
                check_reg(pc, *dst)?;
                check_reg(pc, *a)?;
                check_reg(pc, *b)?;
                unify_slot(&mut slot_kinds, pc, *dst, ScalarSlotKind::Bool)?;
                unify_slot(&mut slot_kinds, pc, *a, ScalarSlotKind::Float)?;
                unify_slot(&mut slot_kinds, pc, *b, ScalarSlotKind::Float)?;
            }
            Instruction::Call {
                dst,
                func_id: callee_raw,
                args,
            } => {
                check_reg(pc, *dst)?;
                for k in 0..u16::from(args.count) {
                    let arg_reg = crate::instruction::Reg(args.start.0.saturating_add(k));
                    check_reg(pc, arg_reg)?;
                }
                let callee_id = FunctionId(*callee_raw);
                let resolved = if callee_id != func_id {
                    facts
                        .get(callee_id)
                        .filter(|cf| {
                            cf.pure_no_alloc
                                && cf.param_reps.len() == usize::from(args.count)
                                && cf.param_reps.iter().all(|&r| is_scalar_rep(r))
                                && is_scalar_rep(cf.return_rep)
                        })
                        .and_then(|cf| {
                            resolve_callee(callee_id).map(|nc| (cf, nc))
                        })
                } else {
                    None
                };
                if let Some((cf, nc)) = resolved {
                    for (k, &rep) in cf.param_reps.iter().enumerate() {
                        let arg_reg = crate::instruction::Reg(args.start.0 + k as u16);
                        unify_slot(&mut slot_kinds, pc, arg_reg, rep_to_slot_kind(rep))?;
                    }
                    unify_slot(&mut slot_kinds, pc, *dst, nc.callee_return_kind)?;
                    native_callee = Some(nc);
                } else if allow_cold_deopt {
                    deopt_to_tier0 = true;
                    has_deopt_ops = true;
                } else {
                    return Err(JitRejectReason::UnsupportedInstruction {
                        pc,
                        detail: format!("Call to unverified/non-native FunctionId({callee_raw})")
                            .into(),
                    });
                }
            }
            Instruction::Jmp { .. } => {}
            Instruction::JmpIf { cond, .. } | Instruction::JmpNot { cond, .. } => {
                check_reg(pc, *cond)?;
                if slot_kinds[usize::from(cond.0)] == ScalarSlotKind::Float {
                    return Err(JitRejectReason::UnsupportedInstruction {
                        pc,
                        detail: "branch condition cannot be Float".into(),
                    });
                }
            }
            Instruction::JmpCmp { a, b, .. } => {
                check_reg(pc, *a)?;
                check_reg(pc, *b)?;
                unify_slot(&mut slot_kinds, pc, *a, ScalarSlotKind::Int)?;
                unify_slot(&mut slot_kinds, pc, *b, ScalarSlotKind::Int)?;
            }
            Instruction::Ret { value } => {
                check_reg(pc, *value)?;
                if returns_unit {
                    unify_slot(&mut slot_kinds, pc, *value, ScalarSlotKind::Unit)?;
                } else {
                    unify_slot(&mut slot_kinds, pc, *value, rep_to_slot_kind(fact.return_rep))?;
                }
            }
            Instruction::RetV => {
                if !returns_unit {
                    return Err(JitRejectReason::UnsupportedInstruction {
                        pc,
                        detail: "RetV in non-Unit function".into(),
                    });
                }
            }
            other => {
                if allow_cold_deopt {
                    deopt_to_tier0 = true;
                    has_deopt_ops = true;
                } else {
                    return Err(JitRejectReason::UnsupportedInstruction {
                        pc,
                        detail: format!("{other:?}").into(),
                    });
                }
            }
        }

        let idx = instructions.len();
        pc_to_index.insert(pc, idx);
        instructions.push(VerifiedInstruction {
            pc,
            next_pc,
            instr,
            branch_target: None,
            const_bits,
            deopt_to_tier0,
            native_callee,
        });
    }

    // Propagate scalar kinds across Mov / CloneTyped edges to a fixed point.
    loop {
        let mut changed = false;
        for &(pc, dst, src) in mov_edges.iter() {
            match (slot_kinds[dst], slot_kinds[src]) {
                (ScalarSlotKind::Unknown, ScalarSlotKind::Unknown) => {}
                (ScalarSlotKind::Unknown, k) => {
                    slot_kinds[dst] = k;
                    changed = true;
                }
                (k, ScalarSlotKind::Unknown) => {
                    slot_kinds[src] = k;
                    changed = true;
                }
                (a, b) if a != b => {
                    return Err(JitRejectReason::UnsupportedInstruction {
                        pc,
                        detail: format!(
                            "Mov connects incompatible scalar slots: {a:?} vs {b:?}"
                        )
                        .into(),
                    });
                }
                _ => {}
            }
        }
        if !changed {
            break;
        }
    }

    // Pass 2: resolve and validate every branch target against exact instruction boundaries.
    let mut has_backedge = false;
    for item in instructions.iter_mut() {
        if item.deopt_to_tier0 {
            continue;
        }
        let offset_opt = match &item.instr {
            Instruction::Jmp { offset }
            | Instruction::JmpIf { offset, .. }
            | Instruction::JmpNot { offset, .. }
            | Instruction::JmpCmp { offset, .. } => Some(*offset),
            _ => None,
        };
        if let Some(rel) = offset_opt {
            let target = item.next_pc as i64 + rel as i64;
            if target < 0 || target > u32::MAX as i64 {
                return Err(JitRejectReason::InvalidBranchTarget {
                    pc: item.pc,
                    target,
                });
            }
            let target_pc = target as u32;
            let Some(&target_idx) = pc_to_index.get(&target_pc) else {
                return Err(JitRejectReason::InvalidBranchTarget {
                    pc: item.pc,
                    target,
                });
            };
            let is_backedge = target_pc <= item.pc;
            if is_backedge {
                has_backedge = true;
            }
            item.branch_target = Some((target_idx, target_pc, is_backedge));
        }
    }

    // Non-pure functions (with cold deopt exits) are admitted ONLY when they
    // contain at least one verified scalar loop and do not deopt immediately at
    // entry, preserving strict pure_no_alloc rejection for straight-line effectful
    // functions.
    if !fact.pure_no_alloc {
        if !allow_cold_deopt
            || !has_backedge
            || !has_deopt_ops
            || instructions.first().is_none_or(|i| i.deopt_to_tier0)
        {
            return Err(JitRejectReason::NotPureNoAlloc(func_id));
        }
    }

    Ok(VerifiedScalarRegion {
        func_id,
        register_count: desc.register_count,
        param_count: desc.params.len(),
        param_reps: fact.param_reps.clone(),
        return_rep: fact.return_rep,
        returns_unit,
        has_backedge,
        has_deopt_ops,
        slot_kinds,
        bytecode_digest: actual_digest,
        bytecode_len: body.len(),
        instructions,
        pc_to_index,
    })
}
