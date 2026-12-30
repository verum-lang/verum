#![allow(missing_docs)]
//! Verified scalar region admission for the T6607 baseline JIT prototype.
//!
//! Consumes compiler-supplied [`TypedExecutionFacts`] and decodes VBC bytecode
//! through the canonical [`crate::bytecode::decode_instruction`] decoder, then
//! runs a bounded flow-sensitive per-PC register-kind dataflow verifier (so
//! VBC's free-list register allocator can safely reuse temporary registers
//! across disjoint `Int`/`Float`/`Bool`/`Unit` lifetimes while still failing
//! closed on any mismatched operand read or untyped join).

use crate::bytecode::decode_instruction;
use crate::instruction::{
    BinaryFloatOp, BinaryIntOp, BitwiseOp, CompareOp, FloatToIntMode, Instruction, MathSubOpcode,
    Reg, UnaryFloatOp, UnaryIntOp,
};
use crate::module::{Constant, FunctionId, VbcModule};
use crate::typed_facts::{OwnershipFact, TypedExecutionFacts, TypedFactsError, ValueRep};
use crate::types::{TypeId, TypeRef};
use verum_common::{List, Map, Set, Text};

/// Decode a pure unary f64 `MathExtended` instruction (`SqrtF64` or `AbsF64`)
/// with exact `[dst, src]` register operands, failing closed on trailing bytes
/// or unsupported sub-opcodes.
pub(crate) fn decode_unary_math_f64(
    sub_op: u8,
    operands: &[u8],
) -> Option<(UnaryFloatOp, Reg, Reg)> {
    let op = match MathSubOpcode::from_byte(sub_op)? {
        MathSubOpcode::SqrtF64 => UnaryFloatOp::Sqrt,
        MathSubOpcode::AbsF64 => UnaryFloatOp::Abs,
        _ => return None,
    };
    let mut cursor = 0usize;
    let dst = crate::encoding::decode_reg(operands, &mut cursor).ok()?;
    let src = crate::encoding::decode_reg(operands, &mut cursor).ok()?;
    if cursor != operands.len() {
        return None;
    }
    Some((op, dst, src))
}

/// Maximum VBC register window admitted by the compact baseline emitter.
/// Keeps every scaled 64-bit load/store offset (`reg * 8 <= 2040`) inside
/// AArch64's single-instruction 12-bit unsigned offset range (`<= 32760`) and
/// keeps callee native stack frames inside `SUB SP, SP, #imm12` (`<= 4095`).
pub const MAX_JIT_REGISTERS: u16 = 256;

/// Maximum instructions admitted in a single baseline scalar region.
pub const MAX_JIT_INSTRUCTIONS: usize = 8192;

/// Maximum borrowed container/record views (including derived record-field
/// array views) admitted into one baseline JIT region.
pub const MAX_JIT_VIEWS: usize = 8;

/// Maximum fields in a concrete record view (fits AArch64 scaled imm12).
const MAX_RECORD_VIEW_FIELDS: usize = 256;

/// Element representation of a declaration-verified borrowed array/list view.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ArrayElemKind {
    Float,
    Int,
}

/// Concrete storage kind of a declaration-verified borrowed view passed to or
/// derived inside the baseline JIT.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ViewKind {
    /// Borrowed `&List<T>` or `&mut List<T>`.
    List { elem: ArrayElemKind },
    /// Borrowed `&[T; N]` or `&mut [T; N]`.
    FixedArray { elem: ArrayElemKind, length: u64 },
    /// Borrowed `&Record` or `&mut Record` (concrete non-generic record).
    Record { type_id: TypeId, field_count: u16 },
    /// Derived array/list view loaded via `GetF` from a validated `Record` view
    /// at `(owner_view_idx, field_idx)`. Parent `Record` always precedes child
    /// entries in `VerifiedScalarRegion::view_params`.
    RecordFieldArray {
        owner_view_idx: u8,
        field_idx: u16,
        elem: ArrayElemKind,
        fixed_len: Option<u64>,
    },
}

/// One declaration-verified borrowed view (parameter or derived record field)
/// resolved into the runtime `JitArrayView` table (`0..MAX_JIT_VIEWS`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VerifiedArrayViewParam {
    /// Owning parameter register index in `[0..param_count)`.
    pub param_idx: u16,
    /// Compact slot index in the runtime `JitArrayView` table (`0..MAX_JIT_VIEWS`).
    pub view_idx: u8,
    pub kind: ViewKind,
    pub writable: bool,
}

/// Verified direct native call target resolved through [`super::JitCache`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VerifiedNativeCall {
    /// Pinned RX code entry address (`JitEntryFn` ABI) owned by `JitCache`.
    pub entry_ptr: usize,
    /// Optional zero-frame register-only fast leaf entry (`(x0..x3) -> x0`)
    /// for verified pure, deopt-free, loop-free, call-free integer/bool leaves.
    pub fast_entry_ptr: Option<usize>,
    /// Callee VBC register count (`<= MAX_JIT_REGISTERS`).
    pub callee_reg_count: u16,
    /// Verified scalar return slot kind of the callee.
    pub callee_return_kind: ScalarSlotKind,
    /// True iff the callee (or any transitive native callee) contains a loop
    /// backedge and therefore reads/writes the caller's `*fuel` slot.
    pub callee_has_backedge: bool,
    /// Conservative upper bound on logical VBC instructions executed by one
    /// backedge-free segment of this callee (including transitive callees).
    pub callee_max_segment_steps: u64,
    /// Read-only borrowed views (direct params followed by derived
    /// `RecordFieldArray` views) expected by this callee (`0..=MAX_JIT_VIEWS`).
    pub callee_view_params: [Option<VerifiedArrayViewParam>; MAX_JIT_VIEWS],
    /// Number of valid entries in `callee_view_params`.
    pub callee_view_count: u8,
}

/// Outcome of attempting to resolve a direct scalar callee during verification.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CalleeResolution {
    /// Callee compiled and pinned in the active image's code arena.
    Native(VerifiedNativeCall),
    /// Compilation was deferred solely because `MAX_CALLEE_COMPILE_DEPTH` was
    /// reached along this caller's recursion chain (must NOT permanently mark
    /// the caller or callee rejected).
    DepthExceeded,
    /// Callee is permanently ineligible or failed compilation.
    Unavailable,
}

/// One decoded instruction paired with its exact VBC byte offsets and
/// flow-sensitive live scalar slot kinds at entry to this instruction.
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
    /// Verified direct pure-scalar or read-only-view native callee for `Instruction::Call`.
    pub native_callee: Option<VerifiedNativeCall>,
    /// For a view-forwarding `Instruction::Call`: maps each callee view index
    /// (`0..count`) to the caller's `view_params` index (`0..MAX_JIT_VIEWS`).
    pub call_view_map: Option<([u8; MAX_JIT_VIEWS], u8)>,
    /// Verified field kind for `Instruction::GetF` / `Instruction::SetF`
    /// (`Float`, `Int`, `Bool`, or derived `ArrayView`).
    pub resolved_field_kind: Option<ScalarSlotKind>,
    /// Flow-sensitive per-register scalar slot kinds verified on entry to `pc`.
    pub in_slot_kinds: List<ScalarSlotKind>,
}

/// Statically verified scalar representation of a VBC register slot inside a
/// [`VerifiedScalarRegion`], enabling exact deopt-to-Tier-0 `Value` marshaling.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ScalarSlotKind {
    /// Register has not yet been assigned on any path reaching this PC.
    Unknown,
    /// Register held conflicting scalar kinds on different incoming CFG edges
    /// (dead/reusable temporary: cannot be read until overwritten).
    Dead,
    Int,
    Float,
    Bool,
    Unit,
    /// Declaration-verified borrowed `&List<T>` / `&[T; N]` parameter, a
    /// derived record-field array/list (`source_field = Some((owner_view_idx, field_idx))`),
    /// or an exact `Mov` alias of one.
    ArrayView {
        view_idx: u8,
        param_idx: u16,
        source_field: Option<(u8, u16)>,
        elem: ArrayElemKind,
        writable: bool,
    },
    /// Declaration-verified borrowed `&Record` / `&mut Record` parameter
    /// (or an exact `Mov` alias of one).
    RecordView {
        view_idx: u8,
        param_idx: u16,
        type_id: TypeId,
        field_count: u16,
        writable: bool,
    },
}

impl ScalarSlotKind {
    /// Join two incoming CFG states for one register slot.
    #[inline]
    fn join(a: Self, b: Self) -> Self {
        match (a, b) {
            (Self::Unknown, other) | (other, Self::Unknown) => other,
            (x, y) if x == y => x,
            _ => Self::Dead,
        }
    }

    /// True iff this slot holds a concrete verified scalar value that must be
    /// materialized into Tier-0 registers upon deoptimization.
    #[inline]
    pub fn is_live_value(self) -> bool {
        matches!(self, Self::Int | Self::Float | Self::Bool | Self::Unit)
    }

    /// True iff this slot holds a scalar or verified view suitable for `Mov`.
    #[inline]
    pub fn is_movable(self) -> bool {
        self.is_live_value() || matches!(self, Self::ArrayView { .. } | Self::RecordView { .. })
    }
}

/// Verified scalar VBC region ready for native baseline emission.
#[derive(Debug, Clone)]
pub struct VerifiedScalarRegion {
    pub func_id: FunctionId,
    pub register_count: u16,
    pub param_count: usize,
    pub param_reps: List<ValueRep>,
    pub view_params: List<VerifiedArrayViewParam>,
    pub return_rep: ValueRep,
    pub returns_unit: bool,
    pub has_backedge: bool,
    pub has_calls: bool,
    pub has_deopt_ops: bool,
    /// Best-effort summary slot kinds (used by standalone helpers that do not
    /// pass a PC); live Tier-0 deopt always uses [`Self::slot_kinds_at_pc`].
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

    /// Exact flow-sensitive scalar slot kinds verified on entry to `vbc_pc`.
    pub fn slot_kinds_at_pc(&self, vbc_pc: u32) -> &[ScalarSlotKind] {
        if let Some(&idx) = self.pc_to_index.get(&vbc_pc) {
            return self.instructions[idx].in_slot_kinds.as_slice();
        }
        self.slot_kinds.as_slice()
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
    /// Compilation deferred solely because resolving a direct scalar callee
    /// exceeded `MAX_CALLEE_COMPILE_DEPTH`. Callers must treat this as a
    /// temporary non-cached rejection rather than permanent rejection.
    CalleeDepthExceeded {
        pc: u32,
        callee: FunctionId,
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
            Self::CalleeDepthExceeded { pc, callee } => {
                write!(
                    f,
                    "direct callee FunctionId({}) at pc={pc} exceeded compile depth limit",
                    callee.0
                )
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

fn classify_list_inner(module: &VbcModule, ty: &TypeRef) -> Option<ArrayElemKind> {
    use verum_common::well_known_types::WellKnownType;

    let TypeRef::Instantiated { base, args } = ty else {
        return None;
    };
    if args.len() != 1 {
        return None;
    }
    let is_canonical_list = module.declared_runtime_carrier(*base) == Some(WellKnownType::List)
        || (*base == TypeId::LIST && module.get_type(*base).is_none());
    if !is_canonical_list {
        return None;
    }
    match &args[0] {
        TypeRef::Concrete(id) if *id == TypeId::FLOAT => Some(ArrayElemKind::Float),
        TypeRef::Concrete(id) if *id == TypeId::INT => Some(ArrayElemKind::Int),
        _ => None,
    }
}

fn classify_fixed_array_inner(ty: &TypeRef) -> Option<(ArrayElemKind, u64)> {
    let TypeRef::Array { element, length } = ty else {
        return None;
    };
    let elem = match element.as_ref() {
        TypeRef::Concrete(id) if *id == TypeId::FLOAT => ArrayElemKind::Float,
        TypeRef::Concrete(id) if *id == TypeId::INT => ArrayElemKind::Int,
        _ => return None,
    };
    Some((elem, *length))
}

fn classify_record_inner(module: &VbcModule, ty: &TypeRef) -> Option<(TypeId, u16)> {
    use crate::types::TypeKind;

    let TypeRef::Concrete(type_id) = ty else {
        return None;
    };
    let td = module.get_type(*type_id)?;
    if td.kind != TypeKind::Record
        || !td.type_params.is_empty()
        || td.fields.is_empty()
        || td.fields.len() > MAX_RECORD_VIEW_FIELDS
    {
        return None;
    }
    let field_count = u16::try_from(td.fields.len()).ok()?;
    Some((*type_id, field_count))
}

fn classify_view_inner(module: &VbcModule, ty: &TypeRef) -> Option<ViewKind> {
    if let Some(elem) = classify_list_inner(module, ty) {
        return Some(ViewKind::List { elem });
    }
    if let Some((elem, length)) = classify_fixed_array_inner(ty) {
        return Some(ViewKind::FixedArray { elem, length });
    }
    if let Some((type_id, field_count)) = classify_record_inner(module, ty) {
        return Some(ViewKind::Record {
            type_id,
            field_count,
        });
    }
    None
}

/// Declaration-owned classifier for borrowed `&List<T>`, `&[T; N]`, and
/// `&Record` (shared or `&mut`) parameters. Rejects `&unsafe` raw-pointer
/// tiers and requires `OwnershipFact::Borrowed`.
fn classify_view_ref_type(module: &VbcModule, ty: &TypeRef) -> Option<(ViewKind, bool)> {
    use crate::types::{CbgrTier, Mutability};

    let TypeRef::Reference {
        inner,
        mutability,
        tier,
    } = ty
    else {
        return None;
    };
    if matches!(tier, CbgrTier::Tier2) {
        return None;
    }
    let kind = classify_view_inner(module, inner.as_ref())?;
    let writable = matches!(mutability, Mutability::Mutable);
    Some((kind, writable))
}

fn classify_view_param(
    module: &VbcModule,
    desc: &crate::module::FunctionDescriptor,
    param_idx: usize,
    fact: &crate::typed_facts::FunctionExecutionFact,
    view_idx: u8,
) -> Option<VerifiedArrayViewParam> {
    if fact.param_ownership.get(param_idx).copied()
        != Some(crate::typed_facts::OwnershipFact::Borrowed)
    {
        return None;
    }
    let abi_ty = &desc.params.get(param_idx)?.type_ref;
    let (kind, writable) = if let Some(sem_params) = &desc.semantic_params
        && let Some(Some(sem_ty)) = sem_params.get(param_idx)
    {
        // Real VBC codegen records the ref-preserving `&T` / `&mut T` in
        // `semantic_params` while stripping the outer `&` in `params[i].type_ref`
        // (`preserve_refs = false`). Require `semantic_params` to supply the
        // exact borrowed reference and verify `abi_ty` agrees on the same target.
        let (sem_kind, sem_writable) = classify_view_ref_type(module, sem_ty)?;
        let abi_agrees = match classify_view_ref_type(module, abi_ty) {
            Some((abi_kind, abi_writable)) => abi_kind == sem_kind && abi_writable == sem_writable,
            None => {
                classify_view_inner(module, abi_ty) == Some(sem_kind)
                    || (matches!(sem_kind, ViewKind::FixedArray { .. })
                        && matches!(abi_ty, TypeRef::Concrete(id) if *id == TypeId::ARRAY))
            }
        };
        if !abi_agrees {
            return None;
        }
        (sem_kind, sem_writable)
    } else {
        classify_view_ref_type(module, abi_ty)?
    };
    Some(VerifiedArrayViewParam {
        param_idx: u16::try_from(param_idx).ok()?,
        view_idx,
        kind,
        writable,
    })
}

enum RecordFieldKind {
    Scalar(ScalarSlotKind),
    FixedArray(ArrayElemKind, u64),
    List(ArrayElemKind),
}

fn classify_record_field(
    module: &VbcModule,
    type_id: TypeId,
    field_idx: u16,
) -> Option<RecordFieldKind> {
    let td = module.get_type(type_id)?;
    let field = td.fields.get(usize::from(field_idx))?;
    let declared = field.declaration_type.as_ref().unwrap_or(&field.type_ref);
    if matches!(declared, TypeRef::Reference { .. }) {
        return None;
    }
    match declared {
        TypeRef::Concrete(id) if *id == TypeId::FLOAT => {
            Some(RecordFieldKind::Scalar(ScalarSlotKind::Float))
        }
        TypeRef::Concrete(id) if *id == TypeId::INT => {
            Some(RecordFieldKind::Scalar(ScalarSlotKind::Int))
        }
        TypeRef::Concrete(id) if *id == TypeId::BOOL => {
            Some(RecordFieldKind::Scalar(ScalarSlotKind::Bool))
        }
        _ => {
            if let Some((elem, len)) = classify_fixed_array_inner(declared) {
                Some(RecordFieldKind::FixedArray(elem, len))
            } else if let Some(elem) = classify_list_inner(module, declared) {
                Some(RecordFieldKind::List(elem))
            } else {
                None
            }
        }
    }
}

/// Verify that `func_id` in `module` satisfies every precondition of the
/// compact scalar baseline JIT using `facts` (standalone, strictly pure).
pub fn verify_scalar_region(
    module: &VbcModule,
    func_id: FunctionId,
    facts: &TypedExecutionFacts,
) -> Result<VerifiedScalarRegion, JitRejectReason> {
    verify_scalar_region_with_callees(module, func_id, facts, false, &mut |_| {
        CalleeResolution::Unavailable
    })
}

fn branch_target(instr: &Instruction, next_pc: u32) -> Option<i64> {
    let offset = match instr {
        Instruction::Jmp { offset }
        | Instruction::JmpIf { offset, .. }
        | Instruction::JmpNot { offset, .. }
        | Instruction::JmpCmp { offset, .. } => *offset,
        _ => return None,
    };
    Some(i64::from(next_pc) + i64::from(offset))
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
    resolve_callee: &mut dyn FnMut(FunctionId) -> CalleeResolution,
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

    let mut view_params: List<VerifiedArrayViewParam> = List::new();
    for (idx, rep) in fact.param_reps.iter().enumerate() {
        if is_scalar_rep(*rep) {
            continue;
        }
        if view_params.len() < MAX_JIT_VIEWS
            && let Some(vp) =
                classify_view_param(module, desc, idx, fact, view_params.len() as u8)
        {
            view_params.push(vp);
            continue;
        }
        return Err(JitRejectReason::UnsupportedValueRep {
            function_id: func_id,
            detail: format!("param {idx} has {rep:?}").into(),
        });
    }
    let has_views = !view_params.is_empty();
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

    let allow_cold_deopt =
        allow_entry_cold_deopt && !fact.pure_no_alloc && returns_unit && desc.params.is_empty();
    if !fact.pure_no_alloc && !allow_cold_deopt && !has_views {
        return Err(JitRejectReason::NotPureNoAlloc(func_id));
    }

    // Pass 1: decode every instruction linearly, check opcodes, register bounds,
    // and resolve constants / verified native callees.
    let mut instructions: List<VerifiedInstruction> = List::new();
    let mut pc_to_index: Map<u32, usize> = Map::new();
    let mut has_calls = false;
    let mut has_deopt_ops = false;
    // Only an impure, parameterless Unit entry needs a loop before deopt.
    // Before its first reachable backward edge all paths run strictly forward.
    let mut forward_targets = allow_cold_deopt.then(Set::<i64>::new);
    let mut falls_through = true;
    let mut depth_cutoff = None;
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
            }
            Instruction::LoadI { dst, .. }
            | Instruction::LoadSmallI { dst, .. }
            | Instruction::LoadF { dst, .. }
            | Instruction::LoadTrue { dst }
            | Instruction::LoadFalse { dst }
            | Instruction::LoadUnit { dst } => {
                check_reg(pc, *dst)?;
            }
            Instruction::LoadK { dst, const_id } => {
                check_reg(pc, *dst)?;
                match module.constants.get(*const_id as usize) {
                    Some(Constant::Int(v)) => const_bits = Some(*v),
                    Some(Constant::Float(v)) => const_bits = Some(v.to_bits() as i64),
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
                if !is_trivial_scalar_type_ref(type_ref) {
                    if allow_cold_deopt {
                        deopt_to_tier0 = true;
                        has_deopt_ops = true;
                    } else {
                        return Err(JitRejectReason::UnsupportedInstruction {
                            pc,
                            detail: format!("non-scalar CloneTyped {type_ref:?}").into(),
                        });
                    }
                }
            }
            Instruction::Not { dst, src }
            | Instruction::CvtIF { dst, src }
            | Instruction::CvtBI { dst, src }
            | Instruction::CvtToF { dst, src }
            | Instruction::CvtToI { dst, src } => {
                check_reg(pc, *dst)?;
                check_reg(pc, *src)?;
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
            }
            Instruction::UnaryI { op, dst, src } => {
                match op {
                    UnaryIntOp::Neg | UnaryIntOp::Abs | UnaryIntOp::Inc | UnaryIntOp::Dec => {}
                }
                check_reg(pc, *dst)?;
                check_reg(pc, *src)?;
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
            }
            Instruction::MathExtended { sub_op, operands } => {
                if let Some((_, dst, src)) = decode_unary_math_f64(*sub_op, operands) {
                    check_reg(pc, dst)?;
                    check_reg(pc, src)?;
                } else if allow_cold_deopt {
                    deopt_to_tier0 = true;
                    has_deopt_ops = true;
                } else {
                    return Err(JitRejectReason::UnsupportedInstruction {
                        pc,
                        detail: format!("MathExtended sub_op=0x{sub_op:02x}").into(),
                    });
                }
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
            }
            Instruction::CmpI { op, dst, a, b } | Instruction::CmpF { op, dst, a, b } => {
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
            }
            Instruction::Len { dst, arr, .. } if has_views => {
                check_reg(pc, *dst)?;
                check_reg(pc, *arr)?;
            }
            Instruction::GetE { dst, arr, idx } if has_views => {
                check_reg(pc, *dst)?;
                check_reg(pc, *arr)?;
                check_reg(pc, *idx)?;
            }
            Instruction::SetE { arr, idx, value } if has_views => {
                check_reg(pc, *arr)?;
                check_reg(pc, *idx)?;
                check_reg(pc, *value)?;
            }
            Instruction::GetF { dst, obj, .. } if has_views => {
                check_reg(pc, *dst)?;
                check_reg(pc, *obj)?;
            }
            Instruction::SetF { obj, value, .. } if has_views => {
                check_reg(pc, *obj)?;
                check_reg(pc, *value)?;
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
                let resolution = if callee_id != func_id
                    && facts.get(callee_id).is_some_and(|cf| {
                        cf.param_reps.len() == usize::from(args.count)
                            && is_scalar_rep(cf.return_rep)
                            && ((cf.pure_no_alloc
                                && cf.param_reps.iter().all(|&r| is_scalar_rep(r)))
                                || (has_views
                                    && cf
                                        .param_ownership
                                        .iter()
                                        .any(|&o| o == OwnershipFact::Borrowed)))
                    }) {
                    resolve_callee(callee_id)
                } else {
                    CalleeResolution::Unavailable
                };
                match resolution {
                    CalleeResolution::Native(nc) => {
                        native_callee = Some(nc);
                        has_calls = true;
                    }
                    CalleeResolution::DepthExceeded => {
                        if allow_cold_deopt {
                            depth_cutoff = Some(JitRejectReason::CalleeDepthExceeded {
                                pc,
                                callee: callee_id,
                            });
                            deopt_to_tier0 = true;
                            has_deopt_ops = true;
                        } else {
                            return Err(JitRejectReason::CalleeDepthExceeded {
                                pc,
                                callee: callee_id,
                            });
                        }
                    }
                    CalleeResolution::Unavailable => {
                        if allow_cold_deopt {
                            deopt_to_tier0 = true;
                            has_deopt_ops = true;
                        } else {
                            return Err(JitRejectReason::UnsupportedInstruction {
                                pc,
                                detail: format!(
                                    "Call to unverified/non-native FunctionId({callee_raw})"
                                )
                                .into(),
                            });
                        }
                    }
                }
            }
            Instruction::Jmp { .. } => {}
            Instruction::JmpIf { cond, .. } | Instruction::JmpNot { cond, .. } => {
                check_reg(pc, *cond)?;
            }
            Instruction::JmpCmp { a, b, .. } => {
                check_reg(pc, *a)?;
                check_reg(pc, *b)?;
            }
            Instruction::Ret { value } => {
                check_reg(pc, *value)?;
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

        if let Some(targets) = &mut forward_targets {
            // Consume the incoming edge even if this PC is also a fallthrough.
            let reached = targets.remove(&i64::from(pc)) || falls_through;
            let continues = reached && !deopt_to_tier0;
            falls_through = continues
                && !matches!(instr, Instruction::Jmp { .. } | Instruction::Ret { .. } | Instruction::RetV);
            if continues && let Some(target) = branch_target(&instr, next_pc) {
                if target <= i64::from(pc) {
                    // Passes 2 and 3 still check boundaries, types and exits.
                    forward_targets = None;
                } else {
                    targets.insert(target);
                }
            } else if !falls_through && targets.is_empty() {
                // No native successor. Avoid resolving dead callees or allocating
                // the per-PC register matrix. Depth cutoffs stay retryable.
                return Err(depth_cutoff.unwrap_or(JitRejectReason::NotPureNoAlloc(func_id)));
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
            call_view_map: None,
            resolved_field_kind: None,
            in_slot_kinds: List::new(),
        });
    }

    // Pass 2: resolve and validate every branch target against exact instruction boundaries.
    let mut has_backedge = false;
    for item in instructions.iter_mut() {
        if item.deopt_to_tier0 {
            continue;
        }
        if let Some(target) = branch_target(&item.instr, item.next_pc) {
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

    if !fact.pure_no_alloc && !has_views {
        if !allow_cold_deopt
            || !has_backedge
            || forward_targets.is_some()
            || !has_deopt_ops
            || instructions.first().is_none_or(|i| i.deopt_to_tier0)
        {
            return Err(JitRejectReason::NotPureNoAlloc(func_id));
        }
    }

    // Pass 3: flow-sensitive forward abstract-interpretation dataflow over the CFG.
    // Tracks the exact `ScalarSlotKind` of each register at every reachable PC;
    // overwrites cleanly update a register's kind (handling VBC's free-list
    // temporary reuse), while any read of a mismatched or `Dead` register fails
    // closed immediately.
    let n_instr = instructions.len();
    let n_regs = usize::from(desc.register_count);
    let mut visited: Vec<bool> = vec![false; n_instr];
    let mut states: Vec<List<ScalarSlotKind>> =
        vec![List::from_elem(ScalarSlotKind::Unknown, n_regs); n_instr];

    // Seed entry PC (index 0) with verified parameter representations.
    if n_instr > 0 {
        for (idx, &rep) in fact.param_reps.iter().enumerate() {
            if idx < n_regs {
                states[0][idx] = rep_to_slot_kind(rep);
            }
        }
        for vp in view_params.iter() {
            let p = usize::from(vp.param_idx);
            if p < n_regs {
                states[0][p] = match vp.kind {
                    ViewKind::List { elem } | ViewKind::FixedArray { elem, .. } => {
                        ScalarSlotKind::ArrayView {
                            view_idx: vp.view_idx,
                            param_idx: vp.param_idx,
                            source_field: None,
                            elem,
                            writable: vp.writable,
                        }
                    }
                    ViewKind::Record {
                        type_id,
                        field_count,
                    } => ScalarSlotKind::RecordView {
                        view_idx: vp.view_idx,
                        param_idx: vp.param_idx,
                        type_id,
                        field_count,
                        writable: vp.writable,
                    },
                    ViewKind::RecordFieldArray { .. } => unreachable!("derived views added in pass 3"),
                };
            }
        }
        visited[0] = true;
    }

    let pinned_param_views: List<u16> = view_params.iter().map(|vp| vp.param_idx).collect();
    let check_not_view_param = |pc: u32, r: crate::instruction::Reg| -> Result<(), JitRejectReason> {
        if pinned_param_views.contains(&r.0) {
            Err(JitRejectReason::UnsupportedInstruction {
                pc,
                detail: format!("cannot overwrite borrowed view parameter r{}", r.0).into(),
            })
        } else {
            Ok(())
        }
    };
    let mut resolved_field_kinds: Vec<Option<ScalarSlotKind>> = vec![None; n_instr];
    let mut resolved_call_view_maps: Vec<Option<([u8; MAX_JIT_VIEWS], u8)>> = vec![None; n_instr];

    let mut worklist: Vec<usize> = if n_instr > 0 { vec![0] } else { Vec::new() };
    let mut in_worklist: Vec<bool> = vec![false; n_instr];
    if n_instr > 0 {
        in_worklist[0] = true;
    }

    let require_read = |pc: u32,
                        st: &[ScalarSlotKind],
                        r: crate::instruction::Reg,
                        expected: ScalarSlotKind|
     -> Result<(), JitRejectReason> {
        let cur = st[usize::from(r.0)];
        if cur == expected {
            Ok(())
        } else {
            Err(JitRejectReason::UnsupportedInstruction {
                pc,
                detail: format!(
                    "mixed or uninitialized register read on r{}: {:?} (expected {:?})",
                    r.0, cur, expected
                )
                .into(),
            })
        }
    };

    while let Some(idx) = worklist.pop() {
        in_worklist[idx] = false;
        let item = &instructions[idx];
        let pc = item.pc;

        // Cold deopt exits immediately return to Tier-0 — no fallthrough CFG edge.
        if item.deopt_to_tier0 {
            continue;
        }

        let mut out = states[idx].clone();
        let mut has_fallthrough = true;
        let mut branch_succ: Option<usize> = None;

        match &item.instr {
            Instruction::Nop | Instruction::DropTyped { .. } => {}
            Instruction::Mov { dst, src } => {
                check_not_view_param(pc, *dst)?;
                let src_kind = out[usize::from(src.0)];
                if !src_kind.is_movable() {
                    return Err(JitRejectReason::UnsupportedInstruction {
                        pc,
                        detail: format!("Mov from non-live slot r{}: {:?}", src.0, src_kind).into(),
                    });
                }
                out[usize::from(dst.0)] = src_kind;
            }
            Instruction::CloneTyped { dst, src, .. } => {
                check_not_view_param(pc, *dst)?;
                let src_kind = out[usize::from(src.0)];
                if !src_kind.is_live_value() {
                    return Err(JitRejectReason::UnsupportedInstruction {
                        pc,
                        detail: format!("CloneTyped from non-scalar slot r{}: {:?}", src.0, src_kind).into(),
                    });
                }
                out[usize::from(dst.0)] = src_kind;
            }
            Instruction::Len { dst, arr, .. } => {
                check_not_view_param(pc, *dst)?;
                if !matches!(out[usize::from(arr.0)], ScalarSlotKind::ArrayView { .. }) {
                    return Err(JitRejectReason::UnsupportedInstruction {
                        pc,
                        detail: format!("Len requires verified ArrayView in r{}", arr.0).into(),
                    });
                }
                out[usize::from(dst.0)] = ScalarSlotKind::Int;
            }
            Instruction::GetE { dst, arr, idx } => {
                check_not_view_param(pc, *dst)?;
                let ScalarSlotKind::ArrayView { elem, .. } = out[usize::from(arr.0)] else {
                    return Err(JitRejectReason::UnsupportedInstruction {
                        pc,
                        detail: format!("GetE requires verified ArrayView in r{}", arr.0).into(),
                    });
                };
                require_read(pc, &out, *idx, ScalarSlotKind::Int)?;
                out[usize::from(dst.0)] = match elem {
                    ArrayElemKind::Float => ScalarSlotKind::Float,
                    ArrayElemKind::Int => ScalarSlotKind::Int,
                };
            }
            Instruction::SetE { arr, idx, value } => {
                let ScalarSlotKind::ArrayView { elem, writable, .. } = out[usize::from(arr.0)] else {
                    return Err(JitRejectReason::UnsupportedInstruction {
                        pc,
                        detail: format!("SetE requires verified writable ArrayView in r{}", arr.0).into(),
                    });
                };
                if !writable {
                    return Err(JitRejectReason::UnsupportedInstruction {
                        pc,
                        detail: format!("SetE rejected on immutable ArrayView r{}", arr.0).into(),
                    });
                }
                require_read(pc, &out, *idx, ScalarSlotKind::Int)?;
                let expected_val = match elem {
                    ArrayElemKind::Float => ScalarSlotKind::Float,
                    ArrayElemKind::Int => ScalarSlotKind::Int,
                };
                require_read(pc, &out, *value, expected_val)?;
            }
            Instruction::GetF {
                dst,
                obj,
                field_idx,
            } => {
                check_not_view_param(pc, *dst)?;
                let ScalarSlotKind::RecordView {
                    view_idx: owner_view_idx,
                    param_idx: owner_param_idx,
                    type_id,
                    field_count,
                    writable,
                } = out[usize::from(obj.0)]
                else {
                    return Err(JitRejectReason::UnsupportedInstruction {
                        pc,
                        detail: format!("GetF requires verified RecordView in r{}", obj.0).into(),
                    });
                };
                if *field_idx >= u32::from(field_count) {
                    return Err(JitRejectReason::UnsupportedInstruction {
                        pc,
                        detail: format!(
                            "GetF field_idx {field_idx} out of bounds for record ({field_count} fields)"
                        )
                        .into(),
                    });
                }
                let field_slot = *field_idx as u16;
                let Some(fk) = classify_record_field(module, type_id, field_slot) else {
                    return Err(JitRejectReason::UnsupportedInstruction {
                        pc,
                        detail: format!(
                            "GetF unsupported field #{field_idx} on record TypeId({})",
                            type_id.0
                        )
                        .into(),
                    });
                };
                let dst_kind = match fk {
                    RecordFieldKind::Scalar(sk) => sk,
                    RecordFieldKind::FixedArray(elem, len) => {
                        let derived_idx = if let Some(existing) = view_params.iter().find(|vp| {
                            vp.writable == writable
                                && vp.kind
                                    == ViewKind::RecordFieldArray {
                                        owner_view_idx,
                                        field_idx: field_slot,
                                        elem,
                                        fixed_len: Some(len),
                                    }
                        }) {
                            existing.view_idx
                        } else {
                            if view_params.len() >= MAX_JIT_VIEWS {
                                return Err(JitRejectReason::UnsupportedInstruction {
                                    pc,
                                    detail: format!(
                                        "derived record-field views exceed limit {MAX_JIT_VIEWS}"
                                    )
                                    .into(),
                                });
                            }
                            let next_idx = view_params.len() as u8;
                            view_params.push(VerifiedArrayViewParam {
                                param_idx: owner_param_idx,
                                view_idx: next_idx,
                                kind: ViewKind::RecordFieldArray {
                                    owner_view_idx,
                                    field_idx: field_slot,
                                    elem,
                                    fixed_len: Some(len),
                                },
                                writable,
                            });
                            next_idx
                        };
                        ScalarSlotKind::ArrayView {
                            view_idx: derived_idx,
                            param_idx: owner_param_idx,
                            source_field: Some((owner_view_idx, field_slot)),
                            elem,
                            writable,
                        }
                    }
                    RecordFieldKind::List(elem) => {
                        let derived_idx = if let Some(existing) = view_params.iter().find(|vp| {
                            vp.writable == writable
                                && vp.kind
                                    == ViewKind::RecordFieldArray {
                                        owner_view_idx,
                                        field_idx: field_slot,
                                        elem,
                                        fixed_len: None,
                                    }
                        }) {
                            existing.view_idx
                        } else {
                            if view_params.len() >= MAX_JIT_VIEWS {
                                return Err(JitRejectReason::UnsupportedInstruction {
                                    pc,
                                    detail: format!(
                                        "derived record-field views exceed limit {MAX_JIT_VIEWS}"
                                    )
                                    .into(),
                                });
                            }
                            let next_idx = view_params.len() as u8;
                            view_params.push(VerifiedArrayViewParam {
                                param_idx: owner_param_idx,
                                view_idx: next_idx,
                                kind: ViewKind::RecordFieldArray {
                                    owner_view_idx,
                                    field_idx: field_slot,
                                    elem,
                                    fixed_len: None,
                                },
                                writable,
                            });
                            next_idx
                        };
                        ScalarSlotKind::ArrayView {
                            view_idx: derived_idx,
                            param_idx: owner_param_idx,
                            source_field: Some((owner_view_idx, field_slot)),
                            elem,
                            writable,
                        }
                    }
                };
                if let Some(prev) = resolved_field_kinds[idx]
                    && prev != dst_kind
                {
                    return Err(JitRejectReason::UnsupportedInstruction {
                        pc,
                        detail: "GetF resolved conflicting field kinds across CFG paths".into(),
                    });
                }
                resolved_field_kinds[idx] = Some(dst_kind);
                out[usize::from(dst.0)] = dst_kind;
            }
            Instruction::SetF {
                obj,
                field_idx,
                value,
            } => {
                let ScalarSlotKind::RecordView {
                    type_id,
                    field_count,
                    writable,
                    ..
                } = out[usize::from(obj.0)]
                else {
                    return Err(JitRejectReason::UnsupportedInstruction {
                        pc,
                        detail: format!("SetF requires verified writable RecordView in r{}", obj.0)
                            .into(),
                    });
                };
                if !writable {
                    return Err(JitRejectReason::UnsupportedInstruction {
                        pc,
                        detail: format!("SetF rejected on immutable RecordView r{}", obj.0).into(),
                    });
                }
                if *field_idx >= u32::from(field_count) {
                    return Err(JitRejectReason::UnsupportedInstruction {
                        pc,
                        detail: format!(
                            "SetF field_idx {field_idx} out of bounds for record ({field_count} fields)"
                        )
                        .into(),
                    });
                }
                let field_slot = *field_idx as u16;
                let Some(RecordFieldKind::Scalar(sk)) =
                    classify_record_field(module, type_id, field_slot)
                else {
                    return Err(JitRejectReason::UnsupportedInstruction {
                        pc,
                        detail: format!(
                            "SetF only supports scalar Float/Int/Bool fields (field #{field_idx})"
                        )
                        .into(),
                    });
                };
                require_read(pc, &out, *value, sk)?;
                if let Some(prev) = resolved_field_kinds[idx]
                    && prev != sk
                {
                    return Err(JitRejectReason::UnsupportedInstruction {
                        pc,
                        detail: "SetF resolved conflicting field kinds across CFG paths".into(),
                    });
                }
                resolved_field_kinds[idx] = Some(sk);
            }
            Instruction::LoadI { dst, .. } | Instruction::LoadSmallI { dst, .. } => {
                check_not_view_param(pc, *dst)?;
                out[usize::from(dst.0)] = ScalarSlotKind::Int;
            }
            Instruction::LoadF { dst, .. } => {
                check_not_view_param(pc, *dst)?;
                out[usize::from(dst.0)] = ScalarSlotKind::Float;
            }
            Instruction::LoadK { dst, const_id } => {
                check_not_view_param(pc, *dst)?;
                match module.constants.get(*const_id as usize) {
                    Some(Constant::Int(_)) => out[usize::from(dst.0)] = ScalarSlotKind::Int,
                    Some(Constant::Float(_)) => out[usize::from(dst.0)] = ScalarSlotKind::Float,
                    _ => unreachable!("non-scalar LoadK marked deopt or rejected in pass 1"),
                }
            }
            Instruction::LoadTrue { dst } | Instruction::LoadFalse { dst } => {
                check_not_view_param(pc, *dst)?;
                out[usize::from(dst.0)] = ScalarSlotKind::Bool;
            }
            Instruction::LoadUnit { dst } => {
                check_not_view_param(pc, *dst)?;
                out[usize::from(dst.0)] = ScalarSlotKind::Unit;
            }
            Instruction::Not { dst, src } => {
                check_not_view_param(pc, *dst)?;
                require_read(pc, &out, *src, ScalarSlotKind::Bool)?;
                out[usize::from(dst.0)] = ScalarSlotKind::Bool;
            }
            Instruction::CvtIF { dst, src } => {
                check_not_view_param(pc, *dst)?;
                require_read(pc, &out, *src, ScalarSlotKind::Int)?;
                out[usize::from(dst.0)] = ScalarSlotKind::Float;
            }
            Instruction::CvtBI { dst, src } => {
                check_not_view_param(pc, *dst)?;
                require_read(pc, &out, *src, ScalarSlotKind::Bool)?;
                out[usize::from(dst.0)] = ScalarSlotKind::Int;
            }
            Instruction::CvtFI { dst, src, .. } => {
                check_not_view_param(pc, *dst)?;
                require_read(pc, &out, *src, ScalarSlotKind::Float)?;
                out[usize::from(dst.0)] = ScalarSlotKind::Int;
            }
            Instruction::CvtToF { dst, src } => {
                check_not_view_param(pc, *dst)?;
                let sk = out[usize::from(src.0)];
                if !matches!(
                    sk,
                    ScalarSlotKind::Int | ScalarSlotKind::Float | ScalarSlotKind::Bool
                ) {
                    return Err(JitRejectReason::UnsupportedInstruction {
                        pc,
                        detail: format!("CvtToF from non-numeric slot r{}: {:?}", src.0, sk).into(),
                    });
                }
                out[usize::from(dst.0)] = ScalarSlotKind::Float;
            }
            Instruction::CvtToI { dst, src } => {
                check_not_view_param(pc, *dst)?;
                let sk = out[usize::from(src.0)];
                if !matches!(
                    sk,
                    ScalarSlotKind::Int | ScalarSlotKind::Float | ScalarSlotKind::Bool
                ) {
                    return Err(JitRejectReason::UnsupportedInstruction {
                        pc,
                        detail: format!("CvtToI from non-numeric slot r{}: {:?}", src.0, sk).into(),
                    });
                }
                out[usize::from(dst.0)] = ScalarSlotKind::Int;
            }
            Instruction::BinaryI { dst, a, b, .. } => {
                check_not_view_param(pc, *dst)?;
                require_read(pc, &out, *a, ScalarSlotKind::Int)?;
                require_read(pc, &out, *b, ScalarSlotKind::Int)?;
                out[usize::from(dst.0)] = ScalarSlotKind::Int;
            }
            Instruction::UnaryI { dst, src, .. } => {
                check_not_view_param(pc, *dst)?;
                require_read(pc, &out, *src, ScalarSlotKind::Int)?;
                out[usize::from(dst.0)] = ScalarSlotKind::Int;
            }
            Instruction::BinaryF { dst, a, b, .. } => {
                check_not_view_param(pc, *dst)?;
                require_read(pc, &out, *a, ScalarSlotKind::Float)?;
                require_read(pc, &out, *b, ScalarSlotKind::Float)?;
                out[usize::from(dst.0)] = ScalarSlotKind::Float;
            }
            Instruction::UnaryF { dst, src, .. } => {
                check_not_view_param(pc, *dst)?;
                require_read(pc, &out, *src, ScalarSlotKind::Float)?;
                out[usize::from(dst.0)] = ScalarSlotKind::Float;
            }
            Instruction::MathExtended { sub_op, operands } => {
                let (_, dst, src) = decode_unary_math_f64(*sub_op, operands)
                    .expect("verified MathExtended unary f64");
                check_not_view_param(pc, dst)?;
                require_read(pc, &out, src, ScalarSlotKind::Float)?;
                out[usize::from(dst.0)] = ScalarSlotKind::Float;
            }
            Instruction::Bitwise { op, dst, a, b } => {
                check_not_view_param(pc, *dst)?;
                require_read(pc, &out, *a, ScalarSlotKind::Int)?;
                if !matches!(op, BitwiseOp::Not) {
                    require_read(pc, &out, *b, ScalarSlotKind::Int)?;
                }
                out[usize::from(dst.0)] = ScalarSlotKind::Int;
            }
            Instruction::CmpI { dst, a, b, .. } => {
                check_not_view_param(pc, *dst)?;
                require_read(pc, &out, *a, ScalarSlotKind::Int)?;
                require_read(pc, &out, *b, ScalarSlotKind::Int)?;
                out[usize::from(dst.0)] = ScalarSlotKind::Bool;
            }
            Instruction::CmpF { dst, a, b, .. } => {
                check_not_view_param(pc, *dst)?;
                require_read(pc, &out, *a, ScalarSlotKind::Float)?;
                require_read(pc, &out, *b, ScalarSlotKind::Float)?;
                out[usize::from(dst.0)] = ScalarSlotKind::Bool;
            }
            Instruction::Call {
                dst,
                func_id: callee_raw,
                args,
            } => {
                check_not_view_param(pc, *dst)?;
                let nc = item.native_callee.expect("verified native callee");
                let cf = facts.get(FunctionId(*callee_raw)).expect("callee fact");
                let cv_count = usize::from(nc.callee_view_count);
                if cv_count == 0 {
                    for (k, &rep) in cf.param_reps.iter().enumerate() {
                        let arg_reg = crate::instruction::Reg(args.start.0 + k as u16);
                        require_read(pc, &out, arg_reg, rep_to_slot_kind(rep))?;
                    }
                } else {
                    let mut map = [0u8; MAX_JIT_VIEWS];
                    let mut mapped = [false; MAX_JIT_VIEWS];
                    for (k, &rep) in cf.param_reps.iter().enumerate() {
                        let arg_reg = crate::instruction::Reg(args.start.0 + k as u16);
                        let direct_cv = nc.callee_view_params[..cv_count]
                            .iter()
                            .flatten()
                            .find(|vp| {
                                !matches!(vp.kind, ViewKind::RecordFieldArray { .. })
                                    && usize::from(vp.param_idx) == k
                            })
                            .copied();
                        let Some(cvp) = direct_cv else {
                            if !is_scalar_rep(rep) {
                                return Err(JitRejectReason::UnsupportedInstruction {
                                    pc,
                                    detail: format!(
                                        "Call arg {k} to FunctionId({callee_raw}) is neither scalar nor verified view"
                                    )
                                    .into(),
                                });
                            }
                            require_read(pc, &out, arg_reg, rep_to_slot_kind(rep))?;
                            continue;
                        };
                        if cvp.writable {
                            return Err(JitRejectReason::UnsupportedInstruction {
                                pc,
                                detail: format!(
                                    "native Call rejected writable view callee FunctionId({callee_raw})"
                                )
                                .into(),
                            });
                        }
                        let cv_slot = usize::from(cvp.view_idx);
                        if cv_slot >= cv_count {
                            return Err(JitRejectReason::UnsupportedInstruction {
                                pc,
                                detail: "callee view index out of range".into(),
                            });
                        }
                        let caller_slot_kind = out[usize::from(arg_reg.0)];
                        let caller_v = match (cvp.kind, caller_slot_kind) {
                            (
                                ViewKind::Record {
                                    type_id,
                                    field_count,
                                },
                                ScalarSlotKind::RecordView {
                                    view_idx: caller_v,
                                    type_id: c_tid,
                                    field_count: c_fc,
                                    ..
                                },
                            ) if c_tid == type_id && c_fc == field_count => caller_v,
                            (
                                ViewKind::List { elem },
                                ScalarSlotKind::ArrayView {
                                    view_idx: caller_v,
                                    elem: c_elem,
                                    ..
                                },
                            ) if c_elem == elem
                                && matches!(
                                    view_params.get(usize::from(caller_v)).map(|vp| vp.kind),
                                    Some(
                                        ViewKind::List { .. }
                                            | ViewKind::RecordFieldArray { fixed_len: None, .. }
                                    )
                                ) =>
                            {
                                caller_v
                            }
                            (
                                ViewKind::FixedArray { elem, length },
                                ScalarSlotKind::ArrayView {
                                    view_idx: caller_v,
                                    elem: c_elem,
                                    ..
                                },
                            ) if c_elem == elem
                                && matches!(
                                    view_params.get(usize::from(caller_v)).map(|vp| vp.kind),
                                    Some(ViewKind::FixedArray { length: cl, .. })
                                        | Some(ViewKind::RecordFieldArray {
                                            fixed_len: Some(cl),
                                            ..
                                        }) if cl == length
                                ) =>
                            {
                                caller_v
                            }
                            _ => {
                                return Err(JitRejectReason::UnsupportedInstruction {
                                    pc,
                                    detail: format!(
                                        "Call view arg {k} r{} ({caller_slot_kind:?}) does not match callee view {:?}",
                                        arg_reg.0, cvp.kind
                                    )
                                    .into(),
                                });
                            }
                        };
                        map[cv_slot] = caller_v;
                        mapped[cv_slot] = true;
                    }
                    // Map or auto-derive every child `RecordFieldArray` view needed by callee.
                    for cv in 0..cv_count {
                        if mapped[cv] {
                            continue;
                        }
                        let Some(cvp) = nc.callee_view_params[cv] else {
                            return Err(JitRejectReason::UnsupportedInstruction {
                                pc,
                                detail: "missing callee view descriptor".into(),
                            });
                        };
                        if cvp.writable {
                            return Err(JitRejectReason::UnsupportedInstruction {
                                pc,
                                detail: "native Call rejected writable derived view callee".into(),
                            });
                        }
                        let ViewKind::RecordFieldArray {
                            owner_view_idx,
                            field_idx,
                            elem,
                            fixed_len,
                        } = cvp.kind
                        else {
                            return Err(JitRejectReason::UnsupportedInstruction {
                                pc,
                                detail: "unmapped direct callee view parameter".into(),
                            });
                        };
                        let parent_cv = usize::from(owner_view_idx);
                        if parent_cv >= cv || !mapped[parent_cv] {
                            return Err(JitRejectReason::UnsupportedInstruction {
                                pc,
                                detail: "derived callee view precedes mapped parent record".into(),
                            });
                        }
                        let caller_owner_v = map[parent_cv];
                        let Some(caller_parent) =
                            view_params.get(usize::from(caller_owner_v)).copied()
                        else {
                            return Err(JitRejectReason::UnsupportedInstruction {
                                pc,
                                detail: "caller parent view index out of range".into(),
                            });
                        };
                        if !matches!(caller_parent.kind, ViewKind::Record { .. }) {
                            return Err(JitRejectReason::UnsupportedInstruction {
                                pc,
                                detail: "derived callee view parent is not a caller Record view"
                                    .into(),
                            });
                        }
                        let desired_kind = ViewKind::RecordFieldArray {
                            owner_view_idx: caller_owner_v,
                            field_idx,
                            elem,
                            fixed_len,
                        };
                        let caller_derived_v = if let Some(existing) =
                            view_params.iter().find(|vp| vp.kind == desired_kind)
                        {
                            existing.view_idx
                        } else {
                            if view_params.len() >= MAX_JIT_VIEWS {
                                return Err(JitRejectReason::UnsupportedInstruction {
                                    pc,
                                    detail: format!(
                                        "call-derived record-field views exceed limit {MAX_JIT_VIEWS}"
                                    )
                                    .into(),
                                });
                            }
                            let next_idx = view_params.len() as u8;
                            view_params.push(VerifiedArrayViewParam {
                                param_idx: caller_parent.param_idx,
                                view_idx: next_idx,
                                kind: desired_kind,
                                writable: false,
                            });
                            next_idx
                        };
                        map[cv] = caller_derived_v;
                        mapped[cv] = true;
                    }
                    let entry_map = (map, nc.callee_view_count);
                    if let Some(prev) = resolved_call_view_maps[idx]
                        && prev != entry_map
                    {
                        return Err(JitRejectReason::UnsupportedInstruction {
                            pc,
                            detail: "Call resolved conflicting view mappings across CFG paths"
                                .into(),
                        });
                    }
                    resolved_call_view_maps[idx] = Some(entry_map);
                }
                out[usize::from(dst.0)] = nc.callee_return_kind;
            }
            Instruction::Jmp { .. } => {
                has_fallthrough = false;
                branch_succ = item.branch_target.map(|(t, _, _)| t);
            }
            Instruction::JmpIf { cond, .. } | Instruction::JmpNot { cond, .. } => {
                let ck = out[usize::from(cond.0)];
                if !matches!(ck, ScalarSlotKind::Bool | ScalarSlotKind::Int) {
                    return Err(JitRejectReason::UnsupportedInstruction {
                        pc,
                        detail: format!("branch condition r{} has non-bool/int kind {:?}", cond.0, ck)
                            .into(),
                    });
                }
                branch_succ = item.branch_target.map(|(t, _, _)| t);
            }
            Instruction::JmpCmp { a, b, .. } => {
                require_read(pc, &out, *a, ScalarSlotKind::Int)?;
                require_read(pc, &out, *b, ScalarSlotKind::Int)?;
                branch_succ = item.branch_target.map(|(t, _, _)| t);
            }
            Instruction::Ret { value } => {
                let expected = if returns_unit {
                    ScalarSlotKind::Unit
                } else {
                    rep_to_slot_kind(fact.return_rep)
                };
                require_read(pc, &out, *value, expected)?;
                has_fallthrough = false;
            }
            Instruction::RetV => {
                has_fallthrough = false;
            }
            _ => unreachable!("non-scalar instruction without deopt_to_tier0"),
        }

        let mut propagate = |succ: usize| {
            if succ >= n_instr {
                return;
            }
            if !visited[succ] {
                visited[succ] = true;
                states[succ] = out.clone();
                if !in_worklist[succ] {
                    in_worklist[succ] = true;
                    worklist.push(succ);
                }
            } else {
                let mut changed = false;
                for r in 0..n_regs {
                    let joined = ScalarSlotKind::join(states[succ][r], out[r]);
                    if joined != states[succ][r] {
                        states[succ][r] = joined;
                        changed = true;
                    }
                }
                if changed && !in_worklist[succ] {
                    in_worklist[succ] = true;
                    worklist.push(succ);
                }
            }
        };

        if has_fallthrough {
            propagate(idx + 1);
        }
        if let Some(target) = branch_succ {
            propagate(target);
        }
    }

    // Attach verified flow-sensitive slot kinds to every instruction and build
    // a merged summary for legacy PC-free helpers.
    let mut summary_kinds = List::from_elem(ScalarSlotKind::Unknown, n_regs);
    for (idx, item) in instructions.iter_mut().enumerate() {
        item.in_slot_kinds = states[idx].clone();
        item.resolved_field_kind = resolved_field_kinds[idx];
        item.call_view_map = resolved_call_view_maps[idx];
        if visited[idx] {
            for r in 0..n_regs {
                summary_kinds[r] = ScalarSlotKind::join(summary_kinds[r], states[idx][r]);
            }
        }
    }

    Ok(VerifiedScalarRegion {
        func_id,
        register_count: desc.register_count,
        param_count: desc.params.len(),
        param_reps: fact.param_reps.clone(),
        view_params,
        return_rep: fact.return_rep,
        returns_unit,
        has_backedge,
        has_calls,
        has_deopt_ops,
        slot_kinds: summary_kinds,
        bytecode_digest: actual_digest,
        bytecode_len: body.len(),
        instructions,
        pc_to_index,
    })
}
