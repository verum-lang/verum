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
use crate::interpreter::dispatch_table::handlers::permits_native_body;
use crate::module::{Constant, FunctionId, VbcModule};
use crate::typed_facts::{OwnershipFact, TypedExecutionFacts, TypedFactsError, ValueRep};
use crate::types::{TypeId, TypeRef};
use verum_common::{List, Map, Set, Shared, Text};

/// Decode a pure unary f64 `MathExtended` instruction (`SqrtF64`, `AbsF64`,
/// `ExpF64`, or `LogF64`) with exact `[dst, src]` register operands, failing
/// closed on trailing bytes or unsupported sub-opcodes.
pub(crate) fn decode_pure_unary_math_f64(
    sub_op: u8,
    operands: &[u8],
) -> Option<(MathSubOpcode, Reg, Reg)> {
    let op = match MathSubOpcode::from_byte(sub_op)? {
        op @ (MathSubOpcode::SqrtF64
        | MathSubOpcode::AbsF64
        | MathSubOpcode::ExpF64
        | MathSubOpcode::LogF64) => op,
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
pub const MAX_JIT_VIEWS: usize = 12;

/// Sentinel `VerifiedArrayViewParam::param_idx` for a local-owned array view
/// created inside a whole-function native JIT region by `NewList` (Wave 5C-3B).
/// Distinguishes local owned arrays (whose live heap `Value` pointer resides in
/// `regs[r]`) from borrowed incoming parameter views.
pub const LOCAL_OWNED_VIEW_PARAM: u16 = u16::MAX;

/// Maximum fields in a concrete record view (fits AArch64 scaled imm12).
const MAX_RECORD_VIEW_FIELDS: usize = 256;

/// Maximum fields in a locally constructed owned record (matches `Locals::records`).
const MAX_LOCAL_OWNED_RECORD_FIELDS: usize = 8;

/// Element representation of a declaration-verified borrowed array/list view.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ArrayElemKind {
    Float,
    Int,
    /// Raw 64-bit NaN-boxed `Value` elements (e.g. `List<Text>`, T6978).
    TaggedValue,
}

/// Concrete storage kind of a declaration-verified borrowed view passed to or
/// derived inside the baseline JIT.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ViewKind {
    /// Borrowed `&List<T>` or `&mut List<T>`.
    List { elem: ArrayElemKind },
    /// Borrowed `&[T; N]` or `&mut [T; N]`.
    FixedArray { elem: ArrayElemKind, length: u64 },
    /// Live-in OSR array/list register validated dynamically at loop entry as
    /// either a live `TypeId::LIST` or a live `TypeId::ARRAY` with exact CBGR
    /// capabilities (`len` read from the live object header).
    DynamicArray { elem: ArrayElemKind },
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
    /// Frame-local mutable scalar array/list allocated inside this native region
    /// by `NewList` and populated by `ListPush`/`SetE` (Wave 5C-3B).
    /// Zero-initialized at entry; populated dynamically by `jit_rt_new_list`.
    LocalOwned { elem: ArrayElemKind },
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

/// Verified atomic non-escaping `Ref + [Mov] + Call` metadata attached to a
/// bridged borrowed-owner native `Call` inside an OSR loop (Wave 5C-3C).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VerifiedRefCall {
    /// Caller register owning the borrowed `LocalOwned` array or `OwnedRecord`.
    pub owner_reg: Reg,
    /// Caller `view_idx` when `owner_reg` is a `LocalOwned` array, or `0xFF` for `OwnedRecord`.
    pub owner_view_idx: u8,
    /// Caller `view_idx` receiving a returned `LocalOwned` array, or `0xFF` otherwise.
    pub dst_view_idx: u8,
    /// Exact VBC PC of the leading `Ref` instruction (resume point on pre-effect deopt).
    pub resume_pc: u32,
    /// Number of VBC instructions from `Ref` through `Call` inclusive (`2` or `3`).
    pub step_count: u8,
}

/// Verified direct native call target resolved through [`super::JitCache`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VerifiedNativeCall {
    /// Pinned RX code entry address (`JitEntryFn` ABI) owned by `JitCache`.
    pub entry_ptr: usize,
    /// Optional zero-frame register-only fast leaf entry (`(x0..x3) -> x0`)
    /// for verified pure, deopt-free, loop-free, call-free integer/bool leaves.
    pub fast_entry_ptr: Option<usize>,
    /// Target `FunctionId` in the bound `VbcModule`.
    pub callee_func_id: FunctionId,
    /// True iff this callee is a 1-arg `TaggedValue -> TaggedValue` runtime-bridged
    /// native function invoked through `jit_rt_call_native_tagged` (T6999).
    pub callee_is_bridged_tagged: bool,
    /// True iff this callee is a 1-arg borrowed-owner native function returning
    /// an `OwnedRecord` or `LocalOwned` array invoked through
    /// `jit_rt_call_native_ref_owner` (Wave 5C-3C).
    pub callee_is_bridged_ref_owner: bool,
    /// Native register window. External nominations must match the VBC frame
    /// exactly. A pinned image entry may have verified inline temporaries.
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

/// Share the immutable call descriptor, never the result of a resolution.
/// The resolver still runs at every call site: depth, metering, ownership,
/// and even the nominated address may differ for one function ID. The
/// descriptor belongs to this verification pass, never to a global cache.
#[derive(Default)]
struct CallDescriptors {
    last: Option<(FunctionId, Shared<VerifiedNativeCall>)>,
}

impl CallDescriptors {
    fn retain(&mut self, target: FunctionId, call: VerifiedNativeCall) -> Shared<VerifiedNativeCall> {
        if let Some((last, descriptor)) = &self.last
            && *last == target
            && **descriptor == call
        {
            return descriptor.clone();
        }
        let descriptor = Shared::new(call);
        self.last = Some((target, descriptor.clone()));
        descriptor
    }
}

/// Maximum VBC instructions in a pure, total, acyclic scalar leaf eligible
/// for bytecode-level inlining into verified JIT callers (T6975).
pub const MAX_INLINE_LEAF_INSTRS: usize = 32;

/// Maximum VBC registers in an inlined scalar leaf (T6975).
pub const MAX_INLINE_LEAF_REGS: u16 = 32;

/// One pre-verified instruction inside an [`InlineLeafBody`].
#[derive(Debug, Clone)]
pub struct InlineLeafInstr {
    pub instr: Instruction,
    pub const_bits: Option<i64>,
    /// Strictly forward internal branch target index (`> idx`), if any.
    pub target_idx: Option<usize>,
    /// Exact flow-sensitive leaf-local register slot kinds on entry to this
    /// instruction (length == `InlineLeafBody::register_count`). Preserves
    /// free-list register reuse across `Bool`/`Int`/`Float` lifetimes.
    pub in_slot_kinds: List<ScalarSlotKind>,
}

impl PartialEq for InlineLeafInstr {
    fn eq(&self, other: &Self) -> bool {
        // Compare the encoded constant, including signed zero and NaN payloads.
        self.const_bits == other.const_bits
            && self.target_idx == other.target_idx
            && self.in_slot_kinds == other.in_slot_kinds
            && match (&self.instr, &other.instr) {
                (
                    Instruction::LoadF { dst: a, value: x },
                    Instruction::LoadF { dst: b, value: y },
                ) => a == b && x.to_bits() == y.to_bits(),
                (a, b) => a == b,
            }
    }
}

/// Verified pure, total, acyclic, call-free scalar leaf eligible for direct
/// inlining into whole-body and OSR JIT regions (T6975).
#[derive(Debug, Clone, PartialEq)]
pub struct InlineLeafBody {
    pub callee_id: FunctionId,
    pub register_count: u16,
    pub param_reps: List<ValueRep>,
    pub return_rep: ValueRep,
    pub slot_kinds: List<ScalarSlotKind>,
    pub instructions: List<InlineLeafInstr>,
}

/// Outcome of attempting to resolve a direct scalar callee during verification.
#[derive(Debug, Clone, PartialEq)]
pub enum CalleeResolution {
    /// Callee compiled and pinned in the active image's code arena.
    Native(VerifiedNativeCall),
    /// Callee is a verified 2-instruction zero-arg scalar constant getter
    /// folded directly into a constant load (exact +2 metered steps, no call).
    ConstGetter { bits: i64, kind: ScalarSlotKind },
    /// Callee is a verified pure, total, acyclic scalar leaf eligible for
    /// direct inlining into the caller's region (zero native call overhead,
    /// zero separate W^X allocation, T6975).
    InlineLeaf(Shared<InlineLeafBody>),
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
    pub native_callee: Option<Shared<VerifiedNativeCall>>,
    /// Verified pure total acyclic scalar leaf to expand inline before code emission (T6975).
    pub inline_leaf: Option<Shared<InlineLeafBody>>,
    /// For a view-forwarding `Instruction::Call`: maps each callee view index
    /// (`0..count`) to the caller's `view_params` index (`0..MAX_JIT_VIEWS`).
    pub call_view_map: Option<([u8; MAX_JIT_VIEWS], u8)>,
    /// Verified field kind for `Instruction::GetF` / `Instruction::SetF`
    /// (`Float`, `Int`, `Bool`, or derived `ArrayView`).
    pub resolved_field_kind: Option<ScalarSlotKind>,
    /// For a straight-line non-escaping `Ref -> ChkRef -> Deref` triple in OSR,
    /// records the local source register read directly by `Deref` (T6999).
    pub deref_local_src: Option<Reg>,
    /// For a verified `DirectMethodKind` `CallM` site in OSR, index into
    /// `VerifiedScalarRegion::direct_methods` (T6999).
    pub direct_method_idx: Option<u16>,
    /// Owning receiver register for a verified `DirectMethodKind` `CallM`
    /// (`RefLocal.src` for `MapInsert`, `CallM.receiver` for others).
    pub direct_method_recv: Option<Reg>,
    /// Number of instructions in the atomic `DirectMethodKind` sequence from
    /// `resume_idx` through `call_idx` inclusive (`2`, `3`, or up to `6` when fused).
    pub direct_method_steps: u8,
    /// True iff this instruction is an interior setup or trailing absorbed op
    /// of a fused direct-method or ref-call sequence and emits no machine code.
    pub fused_method_noop: bool,
    /// Verified atomic non-escaping `Ref + [Mov] + Call` metadata for a
    /// bridged borrowed-owner native `Call` in OSR (Wave 5C-3C).
    pub ref_call: Option<VerifiedRefCall>,
    /// Flow-sensitive per-register scalar slot kinds verified on entry to `pc`.
    pub in_slot_kinds: List<ScalarSlotKind>,
}

impl VerifiedInstruction {
    /// Guards hand Tier 0 the state before committing the instruction. A fuel
    /// stop retires the branch and resumes before the target instruction.
    pub(super) fn deopt_resume_index(&self, idx: usize) -> Option<usize> {
        if self.fused_method_noop {
            return None;
        }
        if !self.deopt_to_tier0 && self.direct_method_steps >= 2 {
            return Some(idx.saturating_sub(usize::from(self.direct_method_steps - 1)));
        }
        if !self.deopt_to_tier0
            && let Some(rc) = self.ref_call
        {
            return Some(idx.saturating_sub(usize::from(rc.step_count - 1)));
        }
        if self.deopt_to_tier0
            || self.native_callee.as_deref().is_some_and(|callee| callee.fast_entry_ptr.is_none())
            || match &self.instr {
                Instruction::GetE { .. }
                | Instruction::SetE { .. }
                | Instruction::MemExtended { .. }
                | Instruction::Concat { .. }
                | Instruction::TextExtended { .. }
                | Instruction::NewList { .. }
                | Instruction::ListPush { .. }
                | Instruction::New { .. }
                | Instruction::TryBegin { .. }
                | Instruction::TryEnd
                | Instruction::BinaryI { op: BinaryIntOp::Div | BinaryIntOp::Mod, .. } => true,
                Instruction::LoadK { .. } => self.const_bits.is_none(),
                Instruction::Len { arr, .. } => {
                    self.in_slot_kinds.get(usize::from(arr.0)).copied()
                        == Some(ScalarSlotKind::TextList)
                }
                Instruction::DropTyped { type_ref, .. } => {
                    matches!(type_ref, TypeRef::Concrete(id) if *id == TypeId::TEXT)
                        || super::backend::runtime_list_text_drop_base(type_ref).is_some()
                        || super::backend::runtime_maybe_scalar_drop_base(type_ref).is_some()
                        || super::backend::runtime_scalar_array_type(type_ref).is_some()
                        || super::backend::runtime_owned_record_drop_type_id(type_ref).is_some()
                }
                Instruction::CloneTyped { type_ref, .. } => {
                    matches!(type_ref, TypeRef::Concrete(TypeId::TEXT))
                        || super::backend::runtime_scalar_array_type(type_ref).is_some()
                }
                Instruction::GetF { .. } => {
                    !matches!(self.resolved_field_kind, Some(ScalarSlotKind::ArrayView { .. }))
                }
                Instruction::SetF { obj, .. } => {
                    self.resolved_field_kind != Some(ScalarSlotKind::Bool)
                        || matches!(
                            self.in_slot_kinds.get(usize::from(obj.0)),
                            Some(ScalarSlotKind::OwnedRecord { .. })
                        )
                }
                _ => false,
            }
        {
            return Some(idx);
        }
        self.branch_target.and_then(|(target, _, backedge)| backedge.then_some(target))
    }

    /// Visits every instruction index at which this instruction may exit to
    /// Tier 0. `MemExtended::ListFill` can exit at both `idx` (pre-effect /
    /// error) and `idx + 1` (post-effect view re-validation failure).
    pub(super) fn for_each_deopt_resume_index(
        &self,
        idx: usize,
        region_len: usize,
        mut on_resume: impl FnMut(usize),
    ) {
        if let Some(primary) = self.deopt_resume_index(idx) {
            on_resume(primary);
        }
        if !self.deopt_to_tier0 && self.direct_method_steps >= 2 {
            // Runtime errors report at the `CallM` PC itself: `idx` for single
            // methods (`steps` 2..=3) and `MapInsertDiscard` (`steps == 3`), or
            // `resume_idx + 1` for fused `MapGetUnwrapOr` (`steps >= 4`, whose
            // `Map.get` precedes `Maybe.unwrap_or`). Never include `idx` for
            // `MapGetUnwrapOr` since it never exits at `Maybe.unwrap_or` and
            // raw `fn_live[idx]` would falsely see the dead `maybe_reg`.
            if self.direct_method_steps >= 4 {
                let error_idx = idx.saturating_sub(usize::from(self.direct_method_steps - 1)) + 1;
                on_resume(error_idx);
            } else {
                on_resume(idx);
            }
        }
        if !self.deopt_to_tier0
            && let Some(rc) = self.ref_call
        {
            if rc.step_count >= 2 {
                on_resume(idx);
            }
            if idx + 1 < region_len {
                on_resume(idx + 1);
            }
        }
        if !self.deopt_to_tier0
            && matches!(&self.instr, Instruction::MemExtended { sub_op, operands }
                if super::backend::decode_list_fill(*sub_op, operands).is_some())
            && idx + 1 < region_len
        {
            on_resume(idx + 1);
        }
    }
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
    /// Opaque 64-bit NaN-boxed `Value` bits carried verbatim (e.g. `Text` / `SmallString`, T6978).
    TaggedValue,
    /// Owned `List<Text>` produced by `Split`. The carrier is a tagged Value,
    /// but joins, method inputs and returns must retain the list domain.
    TextList,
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
    /// Locally constructed concrete non-Text record allocated by `New` inside
    /// a whole-function native region (Wave 5C-3B). Carries its live heap
    /// `Value` pointer bits in `regs[r]`.
    OwnedRecord { type_id: TypeId, field_count: u16 },
}

impl ScalarSlotKind {
    /// Join two incoming CFG states for one register slot.
    ///
    /// Both `Unit` and `TaggedValue` carry canonical NaN-boxed `Value::unit()`
    /// bits (`0x7FFB_0000_0000_0000`) for unit values, so merging a moved-out
    /// `Unit` edge (`LoadUnit` / `DropTyped`) with a live `TaggedValue` edge
    /// yields `TaggedValue` losslessly.
    #[inline]
    fn join(a: Self, b: Self) -> Self {
        match (a, b) {
            (Self::Unknown, other) | (other, Self::Unknown) => other,
            (x, y) if x == y => x,
            (Self::Unit, Self::TaggedValue) | (Self::TaggedValue, Self::Unit) => Self::TaggedValue,
            _ => Self::Dead,
        }
    }

    /// True iff this slot holds a concrete verified scalar value that must be
    /// materialized into Tier-0 registers upon deoptimization.
    #[inline]
    pub fn is_live_value(self) -> bool {
        matches!(
            self,
            Self::Int
                | Self::Float
                | Self::Bool
                | Self::Unit
                | Self::TaggedValue
                | Self::TextList
                | Self::OwnedRecord { .. }
                | Self::ArrayView {
                    param_idx: LOCAL_OWNED_VIEW_PARAM,
                    ..
                }
        )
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
    /// Native `[i64]` register window size (`>= frame_reg_count`; includes any
    /// scratch registers reserved for inlined scalar leaves).
    pub register_count: u16,
    /// Real guest VM frame register count (`desc.register_count`) checked on
    /// entry and restored on deopt (excludes inlined scratch slots).
    pub frame_reg_count: u16,
    /// Peak guest frame depth elided by inlined scalar leaves (`0` or `1`).
    pub inlined_max_frames: u8,
    /// Peak guest register count of any inlined scalar leaf (`0` if none).
    pub inlined_max_registers: u32,
    pub param_count: usize,
    pub param_reps: List<ValueRep>,
    pub view_params: List<VerifiedArrayViewParam>,
    pub return_rep: ValueRep,
    pub returns_unit: bool,
    pub returns_tagged_value: bool,
    pub has_backedge: bool,
    pub has_calls: bool,
    pub has_deopt_ops: bool,
    /// True iff this region lowers at least one typed non-scalar runtime bridge
    /// operation (e.g. `MemExtended::ListFill`) via `JitRuntimeContext` (T6963).
    pub has_runtime_ops: bool,
    /// True iff this region elides a straight-line non-escaping
    /// `Ref -> ChkRef -> Deref -> CloneTyped(Text)` borrow sequence, requiring
    /// `state.cbgr_deref_source.is_none()` and unmetered execution at OSR entry.
    pub has_inline_ref_deref: bool,
    /// Best-effort summary slot kinds (used by standalone helpers that do not
    /// pass a PC); live Tier-0 deopt always uses [`Self::slot_kinds_at_pc`].
    pub slot_kinds: List<ScalarSlotKind>,
    pub bytecode_digest: [u8; 32],
    pub bytecode_len: usize,
    pub instructions: List<VerifiedInstruction>,
    pub pc_to_index: Map<u32, usize>,
    /// Verified direct stdlib method descriptors referenced by `CallM`
    /// instructions in this region (`VerifiedInstruction::direct_method_idx`).
    pub(crate) direct_methods: List<super::runtime_bridge::DirectMethodEntry>,
}

impl VerifiedScalarRegion {
    /// Scalar slot kind of the function's return value (for native callers).
    pub fn return_slot_kind(&self) -> ScalarSlotKind {
        if self.returns_unit {
            ScalarSlotKind::Unit
        } else if self.returns_tagged_value {
            ScalarSlotKind::TaggedValue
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

// Tier 0 rejects a literal whose exact NaN payload collides with VM tags.
// Even a dead destination must preserve this fault at the original load.
fn exact_float_literal(value: f64) -> bool {
    crate::value::Value::try_from_f64_bits(value.to_bits()).is_some()
}

/// A single body borrowed from the exact image being checked. Both lowering
/// choices use this proof; it cannot outlive the module or its typed facts.
struct ScalarBody<'a> {
    module: &'a VbcModule,
    id: FunctionId,
    fact: &'a crate::typed_facts::FunctionExecutionFact,
    registers: u16,
    bytes: &'a [u8],
}

impl<'a> ScalarBody<'a> {
    fn check(bound: super::BoundBody<'a>, literal_only: bool) -> Option<Self> {
        let module = bound.table.module;
        let id = bound.id;
        let (desc, fact) = bound.checked(|desc, fact| {
            (!literal_only || fact.param_reps.is_empty())
                && fact.pure_no_alloc
                && is_scalar_rep(fact.return_rep)
                && fact.param_reps.iter().all(|&r| is_scalar_rep(r))
                && desc.register_count != 0
                && desc.bytecode_length != 0
                && !desc.requires_intrinsic_implementation()
                && permits_native_body(module, desc)
        })?;
        let start = desc.bytecode_offset as usize;
        let end = start.checked_add(desc.bytecode_length as usize)?;
        let bytes = module.bytecode.get(start..end)?;
        Some(Self {
            module,
            id,
            fact,
            registers: desc.register_count,
            bytes,
        })
    }

    fn getter(&self) -> Option<(ScalarSlotKind, i64)> {
        if !self.fact.param_reps.is_empty() {
            return None;
        }
        let mut off = 0;
        let first = decode_instruction(self.bytes, &mut off).ok()?;
        let (dst, kind, bits) = scalar_literal(self.module, &first)?;
        let Instruction::Ret { value } = decode_instruction(self.bytes, &mut off).ok()? else {
            return None;
        };
        if off != self.bytes.len()
            || dst != value
            || dst.0 >= self.registers
            || rep_to_slot_kind(self.fact.return_rep) != kind
        {
            return None;
        }
        Some((kind, bits))
    }
}

/// Only immutable facts of a callee belong here. Dynamic links, depth
/// limits and unavailable native entries are re-evaluated at every call.
#[derive(Clone)]
enum Lowering {
    Literal(ScalarSlotKind, i64),
    Inline(Shared<InlineLeafBody>),
}

pub(super) struct ScalarCalls<'m> {
    bodies: super::BoundBodies<'m>,
    metered: bool,
    last: Option<(FunctionId, Option<Lowering>)>,
}

impl<'m> ScalarCalls<'m> {
    pub(super) fn new(bodies: super::BoundBodies<'m>, metered: bool) -> Self {
        Self {
            bodies,
            metered,
            last: None,
        }
    }

    fn lower(&self, id: FunctionId) -> Option<Lowering> {
        let body = ScalarBody::check(self.bodies.bind(id)?, self.metered)?;
        if let Some((kind, bits)) = body.getter() {
            return Some(Lowering::Literal(kind, bits));
        }
        if self.metered {
            return None;
        }
        inline_body(&body).map(Lowering::Inline)
    }

    /// None asks the caller to attempt its own live link. Under a budget
    /// only a two-instruction constant can avoid a separate child frame.
    pub(super) fn resolve(&mut self, id: FunctionId) -> Option<CalleeResolution> {
        let result = match &self.last {
            Some((previous, lowering)) if *previous == id => lowering.clone(),
            _ => {
                let choice = self.lower(id);
                self.last = Some((id, choice.clone()));
                choice
            }
        };
        match result {
            Some(Lowering::Literal(kind, bits)) => {
                Some(CalleeResolution::ConstGetter { kind, bits })
            }
            Some(Lowering::Inline(body)) => Some(CalleeResolution::InlineLeaf(body)),
            None if self.metered => Some(CalleeResolution::Unavailable),
            None => None,
        }
    }
}

/// Recognize a verified, pure, zero-argument 2-instruction constant getter
/// (`Load{K,I,SmallI,F,True,False} r; Ret r`) in the same module. Because it
/// performs zero branches, zero allocations, zero faults, and retires exactly
/// two bytecode instructions, callers can fold it directly into a constant
/// load even under metered instruction limits without a native call frame.
pub(crate) fn classify_const_getter(
    module: &VbcModule,
    callee_id: FunctionId,
    facts: &TypedExecutionFacts,
) -> Option<(ScalarSlotKind, i64)> {
    let bound = super::BoundBodies::standalone(module, facts).bind(callee_id)?;
    ScalarBody::check(bound, true)?.getter()
}

fn scalar_literal(module: &VbcModule, op: &Instruction) -> Option<(Reg, ScalarSlotKind, i64)> {
    Some(match *op {
        Instruction::LoadK { dst, const_id } => match module.constants.get(const_id as usize)? {
            Constant::Int(v) => (dst, ScalarSlotKind::Int, *v),
            Constant::Float(v) if exact_float_literal(*v) => {
                (dst, ScalarSlotKind::Float, v.to_bits() as i64)
            }
            _ => return None,
        },
        Instruction::LoadI { dst, value } => (dst, ScalarSlotKind::Int, value),
        Instruction::LoadSmallI { dst, value } => (dst, ScalarSlotKind::Int, i64::from(value)),
        Instruction::LoadF { dst, value } if exact_float_literal(value) => {
            (dst, ScalarSlotKind::Float, value.to_bits() as i64)
        }
        Instruction::LoadTrue { dst } => (dst, ScalarSlotKind::Bool, 1),
        Instruction::LoadFalse { dst } => (dst, ScalarSlotKind::Bool, 0),
        _ => return None,
    })
}

/// Recognize a verified, pure, total, acyclic, call-free scalar leaf function
/// (`<= MAX_INLINE_LEAF_INSTRS` instructions, `<= MAX_INLINE_LEAF_REGS` regs,
/// zero faulting/deopt/memory/call/backedge ops) eligible for direct inlining
/// into verified JIT callers on unmetered paths (T6975).
pub(crate) fn classify_inline_leaf(
    module: &VbcModule,
    callee_id: FunctionId,
    facts: &TypedExecutionFacts,
) -> Option<Shared<InlineLeafBody>> {
    let bound = super::BoundBodies::standalone(module, facts).bind(callee_id)?;
    inline_body(&ScalarBody::check(bound, false)?)
}

fn inline_body(candidate: &ScalarBody<'_>) -> Option<Shared<InlineLeafBody>> {
    let module = candidate.module;
    let body = candidate.bytes;
    let fact = candidate.fact;
    let callee_id = candidate.id;
    let reg_limit = candidate.registers;
    if reg_limit > MAX_INLINE_LEAF_REGS {
        return None;
    }
    let reg_ok = |r: Reg| r.0 < reg_limit;

    let mut raw: Vec<(u32, u32, Instruction, Option<i64>)> = Vec::new();
    let mut pc_to_idx: Map<u32, usize> = Map::new();
    let mut off = 0usize;
    while off < body.len() {
        if raw.len() >= MAX_INLINE_LEAF_INSTRS {
            return None;
        }
        let pc = off as u32;
        let mut instr = decode_instruction(body, &mut off).ok()?;
        let next_pc = off as u32;
        let mut const_bits = None;
        match &instr {
            Instruction::Nop => {}
            Instruction::Mov { dst, src } => {
                if !reg_ok(*dst) || !reg_ok(*src) {
                    return None;
                }
            }
            Instruction::LoadI { dst, .. }
            | Instruction::LoadSmallI { dst, .. }
            | Instruction::LoadTrue { dst }
            | Instruction::LoadFalse { dst }
            | Instruction::LoadUnit { dst } => {
                if !reg_ok(*dst) {
                    return None;
                }
            }
            Instruction::LoadF { dst, value } => {
                if !reg_ok(*dst) || !exact_float_literal(*value) {
                    return None;
                }
            }
            Instruction::LoadK { dst, const_id } => {
                if !reg_ok(*dst) {
                    return None;
                }
                const_bits = match module.constants.get(*const_id as usize)? {
                    Constant::Int(v) => Some(*v),
                    Constant::Float(v) if exact_float_literal(*v) => Some(v.to_bits() as i64),
                    _ => return None,
                };
            }
            Instruction::DropTyped { src, type_ref } => {
                if !reg_ok(*src) || !is_trivial_scalar_type_ref(type_ref) {
                    return None;
                }
                instr = Instruction::Nop;
            }
            Instruction::CloneTyped { dst, src, type_ref } => {
                if !reg_ok(*dst) || !reg_ok(*src) || !is_trivial_scalar_type_ref(type_ref) {
                    return None;
                }
                instr = Instruction::Mov {
                    dst: *dst,
                    src: *src,
                };
            }
            Instruction::Not { dst, src }
            | Instruction::CvtIF { dst, src }
            | Instruction::CvtBI { dst, src }
            | Instruction::CvtToF { dst, src }
            | Instruction::CvtToI { dst, src } => {
                if !reg_ok(*dst) || !reg_ok(*src) {
                    return None;
                }
            }
            Instruction::BinaryI { op, dst, a, b } => {
                // Exclude Div/Mod so an inlined leaf can never fault div-by-zero.
                if !matches!(op, BinaryIntOp::Add | BinaryIntOp::Sub | BinaryIntOp::Mul)
                    || !reg_ok(*dst)
                    || !reg_ok(*a)
                    || !reg_ok(*b)
                {
                    return None;
                }
            }
            Instruction::UnaryI { op, dst, src } => {
                let _ = op;
                if !reg_ok(*dst) || !reg_ok(*src) {
                    return None;
                }
            }
            Instruction::BinaryF { op, dst, a, b } => {
                if !matches!(
                    op,
                    BinaryFloatOp::Add
                        | BinaryFloatOp::Sub
                        | BinaryFloatOp::Mul
                        | BinaryFloatOp::Div
                ) || !reg_ok(*dst)
                    || !reg_ok(*a)
                    || !reg_ok(*b)
                {
                    return None;
                }
            }
            Instruction::UnaryF { op, dst, src } => {
                if !matches!(op, UnaryFloatOp::Neg | UnaryFloatOp::Abs | UnaryFloatOp::Sqrt)
                    || !reg_ok(*dst)
                    || !reg_ok(*src)
                {
                    return None;
                }
            }
            Instruction::MathExtended { sub_op, operands } => {
                let (_, dst, src) = decode_pure_unary_math_f64(*sub_op, operands)?;
                if !reg_ok(dst) || !reg_ok(src) {
                    return None;
                }
            }
            Instruction::Bitwise { dst, a, b, .. } => {
                if !reg_ok(*dst) || !reg_ok(*a) || !reg_ok(*b) {
                    return None;
                }
            }
            Instruction::CmpI { dst, a, b, .. } | Instruction::CmpF { dst, a, b, .. } => {
                if !reg_ok(*dst) || !reg_ok(*a) || !reg_ok(*b) {
                    return None;
                }
            }
            Instruction::Jmp { .. } => {}
            Instruction::JmpIf { cond, .. } | Instruction::JmpNot { cond, .. } => {
                if !reg_ok(*cond) {
                    return None;
                }
            }
            Instruction::JmpCmp { a, b, .. } => {
                if !reg_ok(*a) || !reg_ok(*b) {
                    return None;
                }
            }
            Instruction::Ret { value } => {
                if !reg_ok(*value) {
                    return None;
                }
            }
            _ => return None,
        }
        pc_to_idx.insert(pc, raw.len());
        raw.push((pc, next_pc, instr, const_bits));
    }

    let n = raw.len();
    if n == 0 {
        return None;
    }

    // Resolve branches and enforce strictly forward DAG (zero backedges).
    let mut targets: Vec<Option<usize>> = vec![None; n];
    for (idx, (_, next_pc, instr, _)) in raw.iter().enumerate() {
        if let Some(t) = branch_target(instr, *next_pc) {
            let t_pc = u32::try_from(t).ok()?;
            let &t_idx = pc_to_idx.get(&t_pc)?;
            if t_idx <= idx {
                return None;
            }
            targets[idx] = Some(t_idx);
        }
    }

    // Single-pass forward abstract interpretation over the DAG.
    let n_regs = usize::from(reg_limit);
    let ret_kind = rep_to_slot_kind(fact.return_rep);
    let mut visited = vec![false; n];
    let mut states: Vec<Vec<ScalarSlotKind>> = vec![vec![ScalarSlotKind::Unknown; n_regs]; n];
    for (i, &rep) in fact.param_reps.iter().enumerate() {
        if i >= n_regs {
            return None;
        }
        states[0][i] = rep_to_slot_kind(rep);
    }
    visited[0] = true;

    let mut summary = vec![ScalarSlotKind::Unknown; n_regs];
    let mut saw_ret = false;
    for idx in 0..n {
        if !visited[idx] {
            // Unreachable trailing block (e.g. codegen epilogue after an
            // if/else that returns in both arms): neutralize to Nop.
            continue;
        }
        for r in 0..n_regs {
            summary[r] = ScalarSlotKind::join(summary[r], states[idx][r]);
        }
        let mut out = states[idx].clone();
        let req = |st: &[ScalarSlotKind], r: Reg, expected: ScalarSlotKind| -> bool {
            st[usize::from(r.0)] == expected
        };
        let mut has_fallthrough = true;
        let mut branch_succ = None;
        match &raw[idx].2 {
            Instruction::Nop => {}
            Instruction::Mov { dst, src } => {
                let k = out[usize::from(src.0)];
                if !k.is_live_value() {
                    return None;
                }
                out[usize::from(dst.0)] = k;
            }
            Instruction::LoadI { dst, .. } | Instruction::LoadSmallI { dst, .. } => {
                out[usize::from(dst.0)] = ScalarSlotKind::Int;
            }
            Instruction::LoadF { dst, .. } => {
                out[usize::from(dst.0)] = ScalarSlotKind::Float;
            }
            Instruction::LoadTrue { dst } | Instruction::LoadFalse { dst } => {
                out[usize::from(dst.0)] = ScalarSlotKind::Bool;
            }
            Instruction::LoadUnit { dst } => {
                out[usize::from(dst.0)] = ScalarSlotKind::Unit;
            }
            Instruction::LoadK { dst, const_id } => match module.constants.get(*const_id as usize)? {
                Constant::Int(_) => out[usize::from(dst.0)] = ScalarSlotKind::Int,
                Constant::Float(_) => out[usize::from(dst.0)] = ScalarSlotKind::Float,
                _ => return None,
            },
            Instruction::Not { dst, src } => {
                if !matches!(
                    out[usize::from(src.0)],
                    ScalarSlotKind::Bool | ScalarSlotKind::Int
                ) {
                    return None;
                }
                out[usize::from(dst.0)] = ScalarSlotKind::Bool;
            }
            Instruction::CvtIF { dst, src } | Instruction::CvtToF { dst, src } => {
                if !req(&out, *src, ScalarSlotKind::Int) {
                    return None;
                }
                out[usize::from(dst.0)] = ScalarSlotKind::Float;
            }
            Instruction::CvtBI { dst, src } | Instruction::CvtToI { dst, src } => {
                if !matches!(
                    out[usize::from(src.0)],
                    ScalarSlotKind::Bool | ScalarSlotKind::Int
                ) {
                    return None;
                }
                out[usize::from(dst.0)] = ScalarSlotKind::Int;
            }
            Instruction::BinaryI { dst, a, b, .. } => {
                if !req(&out, *a, ScalarSlotKind::Int) || !req(&out, *b, ScalarSlotKind::Int) {
                    return None;
                }
                out[usize::from(dst.0)] = ScalarSlotKind::Int;
            }
            Instruction::UnaryI { dst, src, .. } => {
                if !req(&out, *src, ScalarSlotKind::Int) {
                    return None;
                }
                out[usize::from(dst.0)] = ScalarSlotKind::Int;
            }
            Instruction::BinaryF { dst, a, b, .. } => {
                if !req(&out, *a, ScalarSlotKind::Float) || !req(&out, *b, ScalarSlotKind::Float) {
                    return None;
                }
                out[usize::from(dst.0)] = ScalarSlotKind::Float;
            }
            Instruction::UnaryF { dst, src, .. } => {
                if !req(&out, *src, ScalarSlotKind::Float) {
                    return None;
                }
                out[usize::from(dst.0)] = ScalarSlotKind::Float;
            }
            Instruction::MathExtended { sub_op, operands } => {
                let (_, dst, src) = decode_pure_unary_math_f64(*sub_op, operands)?;
                if !req(&out, src, ScalarSlotKind::Float) {
                    return None;
                }
                out[usize::from(dst.0)] = ScalarSlotKind::Float;
            }
            Instruction::Bitwise { op, dst, a, b } => {
                if !req(&out, *a, ScalarSlotKind::Int) {
                    return None;
                }
                if !matches!(op, BitwiseOp::Not) && !req(&out, *b, ScalarSlotKind::Int) {
                    return None;
                }
                out[usize::from(dst.0)] = ScalarSlotKind::Int;
            }
            Instruction::CmpI { dst, a, b, .. } => {
                if !req(&out, *a, ScalarSlotKind::Int) || !req(&out, *b, ScalarSlotKind::Int) {
                    return None;
                }
                out[usize::from(dst.0)] = ScalarSlotKind::Bool;
            }
            Instruction::CmpF { dst, a, b, .. } => {
                if !req(&out, *a, ScalarSlotKind::Float) || !req(&out, *b, ScalarSlotKind::Float) {
                    return None;
                }
                out[usize::from(dst.0)] = ScalarSlotKind::Bool;
            }
            Instruction::Jmp { .. } => {
                has_fallthrough = false;
                branch_succ = targets[idx];
            }
            Instruction::JmpIf { cond, .. } | Instruction::JmpNot { cond, .. } => {
                if !matches!(
                    out[usize::from(cond.0)],
                    ScalarSlotKind::Bool | ScalarSlotKind::Int
                ) {
                    return None;
                }
                branch_succ = targets[idx];
            }
            Instruction::JmpCmp { a, b, .. } => {
                if !req(&out, *a, ScalarSlotKind::Int) || !req(&out, *b, ScalarSlotKind::Int) {
                    return None;
                }
                branch_succ = targets[idx];
            }
            Instruction::Ret { value } => {
                if !req(&out, *value, ret_kind) {
                    return None;
                }
                has_fallthrough = false;
                saw_ret = true;
            }
            _ => return None,
        }
        // Record post-instruction definitions into summary as well so scratch slot
        // kinds never conflict across register reuse inside the leaf.
        for r in 0..n_regs {
            if out[r].is_live_value() {
                summary[r] = ScalarSlotKind::join(summary[r], out[r]);
            }
        }
        if has_fallthrough && idx + 1 >= n {
            return None;
        }
        let mut prop = |succ: usize| {
            if !visited[succ] {
                visited[succ] = true;
                states[succ].copy_from_slice(&out);
            } else {
                for r in 0..n_regs {
                    let prior = states[succ][r];
                    states[succ][r] = if prior == out[r] {
                        prior
                    } else {
                        ScalarSlotKind::Dead
                    };
                }
            }
        };
        if has_fallthrough {
            prop(idx + 1);
        }
        if let Some(t) = branch_succ {
            prop(t);
        }
    }

    if !saw_ret {
        return None;
    }

    let mut leaf_instrs = List::with_capacity(n);
    for (idx, (_, _, instr, const_bits)) in raw.into_iter().enumerate() {
        let (final_instr, final_const, final_target) = if visited[idx] {
            (instr, const_bits, targets[idx])
        } else {
            (Instruction::Nop, None, None)
        };
        leaf_instrs.push(InlineLeafInstr {
            instr: final_instr,
            const_bits: final_const,
            target_idx: final_target,
            in_slot_kinds: List::from_iter(states[idx].iter().copied()),
        });
    }

    Some(Shared::new(InlineLeafBody {
        callee_id,
        register_count: reg_limit,
        param_reps: fact.param_reps.clone(),
        return_rep: fact.return_rep,
        slot_kinds: List::from_iter(summary),
        instructions: leaf_instrs,
    }))
}

fn remap_inline_instr(instr: &Instruction, base: u16) -> Instruction {
    let sh = |r: Reg| Reg(r.0 + base);
    match instr {
        Instruction::Nop => Instruction::Nop,
        Instruction::Mov { dst, src } => Instruction::Mov {
            dst: sh(*dst),
            src: sh(*src),
        },
        Instruction::LoadI { dst, value } => Instruction::LoadI {
            dst: sh(*dst),
            value: *value,
        },
        Instruction::LoadSmallI { dst, value } => Instruction::LoadSmallI {
            dst: sh(*dst),
            value: *value,
        },
        Instruction::LoadF { dst, value } => Instruction::LoadF {
            dst: sh(*dst),
            value: *value,
        },
        Instruction::LoadTrue { dst } => Instruction::LoadTrue { dst: sh(*dst) },
        Instruction::LoadFalse { dst } => Instruction::LoadFalse { dst: sh(*dst) },
        Instruction::LoadUnit { dst } => Instruction::LoadUnit { dst: sh(*dst) },
        Instruction::LoadK { dst, const_id } => Instruction::LoadK {
            dst: sh(*dst),
            const_id: *const_id,
        },
        Instruction::Not { dst, src } => Instruction::Not {
            dst: sh(*dst),
            src: sh(*src),
        },
        Instruction::CvtIF { dst, src } => Instruction::CvtIF {
            dst: sh(*dst),
            src: sh(*src),
        },
        Instruction::CvtBI { dst, src } => Instruction::CvtBI {
            dst: sh(*dst),
            src: sh(*src),
        },
        Instruction::CvtToF { dst, src } => Instruction::CvtToF {
            dst: sh(*dst),
            src: sh(*src),
        },
        Instruction::CvtToI { dst, src } => Instruction::CvtToI {
            dst: sh(*dst),
            src: sh(*src),
        },
        Instruction::BinaryI { op, dst, a, b } => Instruction::BinaryI {
            op: *op,
            dst: sh(*dst),
            a: sh(*a),
            b: sh(*b),
        },
        Instruction::UnaryI { op, dst, src } => Instruction::UnaryI {
            op: *op,
            dst: sh(*dst),
            src: sh(*src),
        },
        Instruction::BinaryF { op, dst, a, b } => Instruction::BinaryF {
            op: *op,
            dst: sh(*dst),
            a: sh(*a),
            b: sh(*b),
        },
        Instruction::UnaryF { op, dst, src } => Instruction::UnaryF {
            op: *op,
            dst: sh(*dst),
            src: sh(*src),
        },
        Instruction::MathExtended { sub_op, operands } => {
            let (_, dst, src) = decode_pure_unary_math_f64(*sub_op, operands)
                .expect("verified inline MathExtended");
            let mut new_ops = Vec::with_capacity(4);
            crate::encoding::encode_reg(sh(dst), &mut new_ops);
            crate::encoding::encode_reg(sh(src), &mut new_ops);
            Instruction::MathExtended {
                sub_op: *sub_op,
                operands: new_ops,
            }
        }
        Instruction::Bitwise { op, dst, a, b } => Instruction::Bitwise {
            op: *op,
            dst: sh(*dst),
            a: sh(*a),
            b: sh(*b),
        },
        Instruction::CmpI { op, dst, a, b } => Instruction::CmpI {
            op: *op,
            dst: sh(*dst),
            a: sh(*a),
            b: sh(*b),
        },
        Instruction::CmpF { op, dst, a, b } => Instruction::CmpF {
            op: *op,
            dst: sh(*dst),
            a: sh(*a),
            b: sh(*b),
        },
        Instruction::Jmp { offset } => Instruction::Jmp { offset: *offset },
        Instruction::JmpIf { cond, offset } => Instruction::JmpIf {
            cond: sh(*cond),
            offset: *offset,
        },
        Instruction::JmpNot { cond, offset } => Instruction::JmpNot {
            cond: sh(*cond),
            offset: *offset,
        },
        Instruction::JmpCmp { op, a, b, offset } => Instruction::JmpCmp {
            op: *op,
            a: sh(*a),
            b: sh(*b),
            offset: *offset,
        },
        other => other.clone(),
    }
}

/// Expand all [`VerifiedInstruction::inline_leaf`] call sites inside `region`
/// into direct remapped instructions using conflict-free scratch registers
/// above `region.frame_reg_count` (T6975). Returns `false` only if expansion
/// would exceed `MAX_JIT_REGISTERS` or `MAX_JIT_INSTRUCTIONS`.
pub(super) fn expand_inline_leaves(region: &mut VerifiedScalarRegion) -> bool {
    if !region.instructions.iter().any(|i| i.inline_leaf.is_some()) {
        return true;
    }

    let frame_regs = region.frame_reg_count;
    let mut scratch_kinds: Vec<ScalarSlotKind> = Vec::new();
    let mut max_leaf_regs: u32 = 0;

    // Pass A: compute shared scratch register count (`base = frame_regs` for
    // every inline leaf, since leaf scratch slots are dead across leaf call
    // boundaries and every expanded leaf instruction carries exact
    // flow-sensitive `in_slot_kinds`) and output instruction indices.
    let mut old_to_new_start: Vec<usize> = Vec::with_capacity(region.instructions.len() + 1);
    let mut new_len = 0usize;
    for item in region.instructions.iter() {
        old_to_new_start.push(new_len);
        let Some(leaf) = item.inline_leaf.as_deref() else {
            new_len += 1;
            continue;
        };
        let Instruction::Call { args, .. } = item.instr else {
            return false;
        };
        let leaf_regs = usize::from(leaf.register_count);
        max_leaf_regs = max_leaf_regs.max(u32::from(leaf.register_count));
        if usize::from(frame_regs) + leaf_regs > usize::from(MAX_JIT_REGISTERS) {
            return false;
        }
        if scratch_kinds.len() < leaf_regs {
            scratch_kinds.resize(leaf_regs, ScalarSlotKind::Unknown);
        }
        for r in 0..leaf_regs {
            scratch_kinds[r] = ScalarSlotKind::join(scratch_kinds[r], leaf.slot_kinds[r]);
        }

        let body_n = leaf.instructions.len();
        let mut expanded = usize::from(args.count);
        for (k, li) in leaf.instructions.iter().enumerate() {
            expanded += if matches!(li.instr, Instruction::Ret { .. }) && k + 1 < body_n {
                2
            } else {
                1
            };
        }
        new_len = new_len.saturating_add(expanded);
        if new_len > MAX_JIT_INSTRUCTIONS {
            return false;
        }
    }
    // Non-call instructions following the final leaf count toward the same
    // bound. Check before allocating the expanded verifier rows.
    if new_len > MAX_JIT_INSTRUCTIONS {
        return false;
    }
    old_to_new_start.push(new_len);

    let new_reg_count = match frame_regs.checked_add(scratch_kinds.len() as u16) {
        Some(n) if n <= MAX_JIT_REGISTERS => n,
        _ => return false,
    };
    let old_instrs = std::mem::take(&mut region.instructions);
    let mut expanded: List<VerifiedInstruction> = List::with_capacity(new_len);
    let mut synth_seq: u32 = 0;
    let mut next_synth_pc = || {
        let pc = 0x8000_0000u32 | synth_seq;
        synth_seq = synth_seq.wrapping_add(1);
        pc
    };

    // Pass B: emit expanded instructions with remapped caller and internal branches.
    for (old_idx, mut item) in old_instrs.into_iter().enumerate() {
        let Some(leaf) = item.inline_leaf.take() else {
            if let Some((old_t, t_pc, is_back)) = item.branch_target {
                let new_t = old_to_new_start[old_t];
                item.branch_target = Some((new_t, t_pc, is_back));
            }
            if !item.in_slot_kinds.is_empty() && item.in_slot_kinds.len() < usize::from(new_reg_count) {
                item.in_slot_kinds.resize(usize::from(new_reg_count), ScalarSlotKind::Unknown);
            }
            expanded.push(item);
            continue;
        };
        let Instruction::Call { dst, args, .. } = item.instr else {
            return false;
        };
        let base = frame_regs;
        let after_idx = old_to_new_start[old_idx + 1];
        let after_pc = if old_idx + 1 < old_to_new_start.len() - 1 {
            item.next_pc
        } else {
            0x8000_0000u32
        };

        let mut base_caller_kinds = std::mem::take(&mut item.in_slot_kinds);
        if base_caller_kinds.len() < usize::from(new_reg_count) {
            base_caller_kinds.resize(usize::from(new_reg_count), ScalarSlotKind::Unknown);
        }
        let ret_slot_kind = rep_to_slot_kind(leaf.return_rep);
        let mut first = true;
        let caller_pc = item.pc;

        // 1. Copy scalar arguments into scratch parameter slots, preserving
        //    exact flow-sensitive `in_slot_kinds` on every `Mov`.
        for p in 0..u16::from(args.count) {
            let pc = if first {
                first = false;
                caller_pc
            } else {
                next_synth_pc()
            };
            let mut in_kinds = base_caller_kinds.clone();
            for prev_p in 0..usize::from(p) {
                in_kinds[usize::from(base) + prev_p] = rep_to_slot_kind(leaf.param_reps[prev_p]);
            }
            expanded.push(VerifiedInstruction {
                pc,
                next_pc: pc,
                instr: Instruction::Mov {
                    dst: Reg(base + p),
                    src: Reg(args.start.0 + p),
                },
                branch_target: None,
                const_bits: None,
                deopt_to_tier0: false,
                native_callee: None,
                inline_leaf: None,
                call_view_map: None,
                resolved_field_kind: None,
                deref_local_src: None,
                direct_method_idx: None,
                direct_method_recv: None,
                direct_method_steps: 0,
                fused_method_noop: false,
                ref_call: None,
                in_slot_kinds: in_kinds,
            });
        }

        // 2. Precompute output indices & synthetic PCs for internal forward branches.
        let body_n = leaf.instructions.len();
        let mut leaf_out_idx: Vec<usize> = Vec::with_capacity(body_n);
        let mut leaf_out_pc: Vec<u32> = Vec::with_capacity(body_n);
        let mut cur_idx = expanded.len();
        for (k, li) in leaf.instructions.iter().enumerate() {
            leaf_out_idx.push(cur_idx);
            let pc = if first {
                first = false;
                caller_pc
            } else {
                next_synth_pc()
            };
            leaf_out_pc.push(pc);
            cur_idx += if matches!(li.instr, Instruction::Ret { .. }) && k + 1 < body_n {
                2
            } else {
                1
            };
        }

        // 3. Emit remapped leaf instructions with exact per-instruction
        //    `in_slot_kinds` (combining caller live kinds + leaf flow state).
        for (k, li) in leaf.instructions.iter().enumerate() {
            let pc = leaf_out_pc[k];
            let mut in_kinds = base_caller_kinds.clone();
            for (r, &lk) in li.in_slot_kinds.iter().enumerate() {
                in_kinds[usize::from(base) + r] = lk;
            }
            if let Instruction::Ret { value } = li.instr {
                expanded.push(VerifiedInstruction {
                    pc,
                    next_pc: pc,
                    instr: Instruction::Mov {
                        dst,
                        src: Reg(base + value.0),
                    },
                    branch_target: None,
                    const_bits: None,
                    deopt_to_tier0: false,
                    native_callee: None,
                    inline_leaf: None,
                    call_view_map: None,
                    resolved_field_kind: None,
                    deref_local_src: None,
                    direct_method_idx: None,
                    direct_method_recv: None,
                    direct_method_steps: 0,
                    fused_method_noop: false,
                    ref_call: None,
                    in_slot_kinds: in_kinds,
                });
                if k + 1 < body_n {
                    let jmp_pc = next_synth_pc();
                    let mut post_ret_kinds = base_caller_kinds.clone();
                    post_ret_kinds[usize::from(dst.0)] = ret_slot_kind;
                    expanded.push(VerifiedInstruction {
                        pc: jmp_pc,
                        next_pc: jmp_pc,
                        instr: Instruction::Jmp { offset: 0 },
                        branch_target: Some((after_idx, after_pc, false)),
                        const_bits: None,
                        deopt_to_tier0: false,
                        native_callee: None,
                        inline_leaf: None,
                        call_view_map: None,
                        resolved_field_kind: None,
                        deref_local_src: None,
                        direct_method_idx: None,
                        direct_method_recv: None,
                        direct_method_steps: 0,
                        fused_method_noop: false,
                        ref_call: None,
                        in_slot_kinds: post_ret_kinds,
                    });
                }
            } else {
                let bt = li.target_idx.map(|t| (leaf_out_idx[t], leaf_out_pc[t], false));
                expanded.push(VerifiedInstruction {
                    pc,
                    next_pc: pc,
                    instr: remap_inline_instr(&li.instr, base),
                    branch_target: bt,
                    const_bits: li.const_bits,
                    deopt_to_tier0: false,
                    native_callee: None,
                    inline_leaf: None,
                    call_view_map: None,
                    resolved_field_kind: None,
                    deref_local_src: None,
                    direct_method_idx: None,
                    direct_method_recv: None,
                    direct_method_steps: 0,
                    fused_method_noop: false,
                    ref_call: None,
                    in_slot_kinds: in_kinds,
                });
            }
        }
    }

    // Rebuild summary slot_kinds and pc_to_index.
    region.slot_kinds.resize(usize::from(frame_regs), ScalarSlotKind::Unknown);
    region.slot_kinds.extend(scratch_kinds);
    let mut new_pc_to_index = Map::with_capacity(expanded.len());
    for (i, item) in expanded.iter().enumerate() {
        new_pc_to_index.insert(item.pc, i);
    }
    region.register_count = new_reg_count;
    region.inlined_max_frames = region.inlined_max_frames.max(1);
    region.inlined_max_registers = region.inlined_max_registers.max(max_leaf_regs);
    region.has_calls = expanded.iter().any(|i| i.native_callee.is_some());
    region.instructions = expanded;
    region.pc_to_index = new_pc_to_index;
    true
}

pub(super) fn classify_view_param(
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

pub(crate) enum RecordFieldKind {
    Scalar(ScalarSlotKind),
    FixedArray(ArrayElemKind, u64),
    List(ArrayElemKind),
}

pub(crate) fn classify_record_field(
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
    verify_resolved_region(module, func_id, facts, false, &mut None, &mut |callee_id| {
        if let Some((kind, bits)) = classify_const_getter(module, callee_id, facts) {
            CalleeResolution::ConstGetter { bits, kind }
        } else {
            CalleeResolution::Unavailable
        }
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

// Only the image resolver can provide an expanded native window. The cache
// checks the exact width against its pinned child in segment_bounds before
// emission. Parameter registers always belong to the original guest frame.
fn native_frame_fits(
    module: &VbcModule,
    callee: FunctionId,
    nc: &VerifiedNativeCall,
    route: LoopRoute,
) -> bool {
    let Some(desc) = module.get_function(callee) else {
        return false;
    };
    desc.register_count != 0
        && desc.params.len() <= usize::from(desc.register_count)
        && nc.callee_reg_count <= MAX_JIT_REGISTERS
        && (nc.callee_reg_count == desc.register_count
            || (route == LoopRoute::Image && nc.callee_reg_count > desc.register_count))
        && usize::from(nc.callee_view_count) <= MAX_JIT_VIEWS
        && (nc.fast_entry_ptr.is_none() || (desc.params.len() <= 4 && nc.callee_view_count == 0))
        && permits_native_body(module, desc)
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
    // An external resolver nominates a target. It must not replace the
    // module's getter with a different value, kind or implementation.
    let mut region = verify_resolved_region(
        module,
        func_id,
        facts,
        allow_entry_cold_deopt,
        &mut None,
        &mut |callee| {
            let candidate = resolve_callee(callee);
            match candidate {
                CalleeResolution::ConstGetter { bits, kind }
                    if classify_const_getter(module, callee, facts) != Some((kind, bits)) =>
                {
                    CalleeResolution::Unavailable
                }
                CalleeResolution::Native(ref nc)
                    if !native_frame_fits(module, callee, nc, LoopRoute::External) =>
                {
                    CalleeResolution::Unavailable
                }
                CalleeResolution::InlineLeaf(ref leaf)
                    if classify_inline_leaf(module, callee, facts).as_deref() != Some(&**leaf) =>
                {
                    CalleeResolution::Unavailable
                }
                _ => candidate,
            }
        },
    )?;
    // External users may pass the verified graph straight to either emitter.
    // A nominated inline body has no out-of-line native address.
    if !expand_inline_leaves(&mut region) {
        return Err(JitRejectReason::UnsupportedInstruction {
            pc: region
                .instructions
                .iter()
                .find(|i| i.inline_leaf.is_some())
                .map_or(0, |i| i.pc),
            detail: "inlined body exceeds the baseline region or register limit".into(),
        });
    }
    Ok(region)
}

// Carried only in the corresponding slot of a cache pinned to one immutable
// module. This certifies the binding of the facts, not any loop or call edge.
// A partial scalar scan cannot rule out a loop in the unvisited suffix.
#[derive(Clone, Copy)]
pub(crate) struct LoopCandidate(FunctionId);

impl LoopCandidate {
    #[cfg(test)]
    pub(super) fn verify(
        self,
        module: &VbcModule,
        chains: &mut List<VerifiedOsrLoop>,
        resolve_callee: &mut dyn FnMut(FunctionId) -> CalleeResolution,
    ) -> List<VerifiedOsrLoop> {
        self.verify_scanned(
            module,
            chains,
            #[cfg(feature = "dispatch_samples")]
            None,
            resolve_callee,
        )
    }

    pub(super) fn verify_scanned(
        self,
        module: &VbcModule,
        chains: &mut List<VerifiedOsrLoop>,
        #[cfg(feature = "dispatch_samples")] scan: Option<&mut super::osr_samples::LoopScan>,
        resolve_callee: &mut dyn FnMut(FunctionId) -> CalleeResolution,
    ) -> List<VerifiedOsrLoop> {
        verify_loop_regions(
            module, self.0, &module.typed_facts, resolve_callee, LoopRoute::Image,
            Some(chains),
            #[cfg(feature = "dispatch_samples")]
            scan,
        )
    }
}

// The image cache and standalone getter resolver have already classified
// each callee against this immutable module. Do not decode it a second time.
pub(super) fn verify_resolved_region(
    module: &VbcModule,
    func_id: FunctionId,
    facts: &TypedExecutionFacts,
    allow_entry_cold_deopt: bool,
    pending: &mut Option<LoopCandidate>,
    resolve_callee: &mut dyn FnMut(FunctionId) -> CalleeResolution,
) -> Result<VerifiedScalarRegion, JitRejectReason> {
    verify_bound_region(
        super::BoundBodies::standalone(module, facts),
        func_id,
        allow_entry_cold_deopt,
        pending,
        resolve_callee,
    )
}

// Only a cache bound to the original image can supply an admitted prefix.
// Keep the descriptor owner and facts inseparable through recursive lowering.
pub(super) fn verify_bound_region(
    bodies: super::BoundBodies<'_>,
    func_id: FunctionId,
    allow_entry_cold_deopt: bool,
    pending: &mut Option<LoopCandidate>,
    resolve_callee: &mut dyn FnMut(FunctionId) -> CalleeResolution,
) -> Result<VerifiedScalarRegion, JitRejectReason> {
    *pending = None;
    let module = bodies.module;
    let facts = bodies.facts();
    let fact = facts
        .get(func_id)
        .ok_or(JitRejectReason::MissingTypedFacts(func_id))?;
    let missing = || {
        JitRejectReason::InvalidTypedFacts(TypedFactsError::FunctionNotFound(func_id))
    };
    let bound = bodies.bind(func_id).ok_or_else(missing)?;
    let desc = module.get_function(func_id).ok_or_else(missing)?;
    if !permits_native_body(module, desc) {
        return Err(JitRejectReason::UnsupportedInstruction {
            pc: 0,
            detail: "direct call route does not permit this native body".into(),
        });
    }
    if !bound.admitted() {
        fact.verify_binding(module, desc)
            .map_err(JitRejectReason::InvalidTypedFacts)?;
    }

    if (1..=MAX_JIT_REGISTERS).contains(&desc.register_count) && desc.bytecode_length != 0 {
        *pending = Some(LoopCandidate(func_id));
    }

    let mut view_params: List<VerifiedArrayViewParam> = List::new();
    let mut text_params: List<u16> = List::new();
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
        let is_concrete_text_param = *rep == ValueRep::TaggedValue
            && desc.params[idx].type_ref == TypeRef::Concrete(TypeId::TEXT)
            && desc
                .semantic_params
                .as_ref()
                .and_then(|sp| sp.get(idx))
                .and_then(|o| o.as_ref())
                .is_none_or(|t| *t == TypeRef::Concrete(TypeId::TEXT));
        if is_concrete_text_param && let Ok(p_idx) = u16::try_from(idx) {
            text_params.push(p_idx);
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
    let returns_text = fact.return_rep == ValueRep::TaggedValue
        && desc.return_type == TypeRef::Concrete(TypeId::TEXT)
        && desc
            .semantic_return
            .as_ref()
            .is_none_or(|t| *t == TypeRef::Concrete(TypeId::TEXT));
    let returns_local_array: Option<(ArrayElemKind, u64)> =
        if fact.return_rep == ValueRep::TaggedValue
            && desc
                .semantic_return
                .as_ref()
                .is_none_or(|t| *t == desc.return_type)
        {
            super::backend::runtime_scalar_array_type(&desc.return_type)
        } else {
            None
        };
    let returns_owned_record: Option<(TypeId, u16)> = if let TypeRef::Concrete(tid) =
        desc.return_type
        && matches!(
            fact.return_rep,
            ValueRep::TaggedValue | ValueRep::HeapObject(_)
        )
        && (fact.return_rep == ValueRep::TaggedValue
            || fact.return_rep == ValueRep::HeapObject(tid))
        && desc
            .semantic_return
            .as_ref()
            .is_none_or(|t| *t == desc.return_type)
        && tid != TypeId::TEXT
        && let Some(td) = module.get_type(tid)
        && td.kind == crate::types::TypeKind::Record
        && td.type_params.is_empty()
        && td.drop_fn.is_none()
        && (1..=MAX_LOCAL_OWNED_RECORD_FIELDS).contains(&td.fields.len())
    {
        Some((tid, td.fields.len() as u16))
    } else {
        None
    };
    let returns_tagged_value =
        returns_text || returns_local_array.is_some() || returns_owned_record.is_some();
    let has_text_bridge_io = !text_params.is_empty() || returns_text;
    let has_local_alloc_io = returns_local_array.is_some() || returns_owned_record.is_some();
    if !is_scalar_rep(fact.return_rep) && !returns_unit && !returns_tagged_value {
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
    if !fact.pure_no_alloc
        && !allow_cold_deopt
        && !has_views
        && !has_text_bridge_io
        && !has_local_alloc_io
    {
        return Err(JitRejectReason::NotPureNoAlloc(func_id));
    }

    // Pass 1: decode every instruction linearly, check opcodes, register bounds,
    // and resolve constants / verified native callees.
    let mut calls = CallDescriptors::default();
    let mut instructions: List<VerifiedInstruction> = List::new();
    let mut pc_to_index: Map<u32, usize> = Map::new();
    let mut has_calls = false;
    let mut has_deopt_ops = false;
    let mut has_runtime_ops = false;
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
        let mut native_callee = None;
        let mut inline_leaf = None;

        match &instr {
            Instruction::Nop => {}
            Instruction::Mov { dst, src } => {
                check_reg(pc, *dst)?;
                check_reg(pc, *src)?;
            }
            Instruction::LoadF { dst, value } if exact_float_literal(*value) => check_reg(pc, *dst)?,
            Instruction::LoadI { dst, .. }
            | Instruction::LoadSmallI { dst, .. }
            | Instruction::LoadTrue { dst }
            | Instruction::LoadFalse { dst }
            | Instruction::LoadUnit { dst } => {
                check_reg(pc, *dst)?;
            }
            Instruction::LoadK { dst, const_id } => {
                check_reg(pc, *dst)?;
                match module.constants.get(*const_id as usize) {
                    Some(Constant::Int(v)) => const_bits = Some(*v),
                    Some(Constant::Float(v)) if exact_float_literal(*v) => {
                        const_bits = Some(v.to_bits() as i64)
                    }
                    Some(Constant::String(sid)) if has_text_bridge_io => {
                        let Some(s) = module.get_string(*sid) else {
                            return Err(JitRejectReason::UnsupportedInstruction {
                                pc,
                                detail: format!("LoadK missing String constant #{const_id}").into(),
                            });
                        };
                        if let Some(small) = crate::value::Value::from_small_string(s) {
                            const_bits = Some(small.to_bits() as i64);
                        } else {
                            has_runtime_ops = true;
                        }
                    }
                    _ if allow_cold_deopt => {
                        deopt_to_tier0 = true;
                        has_deopt_ops = true;
                    }
                    _ => {
                        return Err(JitRejectReason::UnsupportedInstruction {
                            pc,
                            detail: format!("LoadK unsupported constant #{const_id}").into(),
                        });
                    }
                }
            }
            Instruction::DropTyped { src, type_ref } => {
                check_reg(pc, *src)?;
                if is_trivial_scalar_type_ref(type_ref) {
                    // Scalar retirement is a no-op in native code.
                } else if has_text_bridge_io
                    && (matches!(type_ref, TypeRef::Concrete(id) if *id == TypeId::TEXT)
                        || super::backend::is_list_text_drop_type(module, type_ref).is_some())
                {
                    has_runtime_ops = true;
                } else if has_local_alloc_io
                    && super::backend::runtime_scalar_array_type(type_ref).is_some()
                {
                    has_runtime_ops = true;
                } else if allow_cold_deopt {
                    deopt_to_tier0 = true;
                    has_deopt_ops = true;
                } else {
                    return Err(JitRejectReason::UnsupportedInstruction {
                        pc,
                        detail: format!("non-scalar DropTyped {type_ref:?}").into(),
                    });
                }
            }
            Instruction::CloneTyped { dst, src, type_ref } => {
                check_reg(pc, *dst)?;
                check_reg(pc, *src)?;
                if is_trivial_scalar_type_ref(type_ref) {
                    // Scalar clone lowers to Mov.
                } else if has_text_bridge_io
                    && matches!(type_ref, TypeRef::Concrete(TypeId::TEXT))
                    && dst != src
                {
                    has_runtime_ops = true;
                } else if has_local_alloc_io
                    && super::backend::runtime_scalar_array_type(type_ref).is_some()
                    && dst != src
                {
                    has_runtime_ops = true;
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
            Instruction::NewList { dst, .. } if has_local_alloc_io => {
                check_reg(pc, *dst)?;
                has_runtime_ops = true;
            }
            Instruction::ListPush { list, val } if has_local_alloc_io => {
                check_reg(pc, *list)?;
                check_reg(pc, *val)?;
                has_runtime_ops = true;
                has_deopt_ops = true;
            }
            Instruction::New {
                dst,
                type_id,
                field_count,
            } if has_local_alloc_io => {
                check_reg(pc, *dst)?;
                let tid = TypeId(*type_id);
                let valid = tid != TypeId::TEXT
                    && (1..=MAX_LOCAL_OWNED_RECORD_FIELDS).contains(&(*field_count as usize))
                    && module.get_type(tid).is_some_and(|td| {
                        td.kind == crate::types::TypeKind::Record
                            && td.type_params.is_empty()
                            && td.drop_fn.is_none()
                            && td.fields.len() == (*field_count as usize)
                    });
                if !valid {
                    return Err(JitRejectReason::UnsupportedInstruction {
                        pc,
                        detail: format!("New unsupported record TypeId({type_id})").into(),
                    });
                }
                has_runtime_ops = true;
            }
            Instruction::Concat { dst, a, b } if has_text_bridge_io && dst != a && dst != b => {
                check_reg(pc, *dst)?;
                check_reg(pc, *a)?;
                check_reg(pc, *b)?;
                has_runtime_ops = true;
            }
            Instruction::TextExtended { sub_op, operands } if has_text_bridge_io => {
                let ver = module.header.version_minor;
                let admitted = super::backend::decode_runtime_text_op(*sub_op, operands)
                    .and_then(|op| match op {
                        super::backend::RuntimeTextOp::Trim { dst, text, mode }
                            if ver >= crate::format::TEXT_SLICE_OPS_VERSION =>
                        {
                            Some((dst, text, Some(mode)))
                        }
                        super::backend::RuntimeTextOp::HasPrefix { dst, text, prefix }
                            if ver >= crate::format::TEXT_SLICE_OPS_VERSION =>
                        {
                            Some((dst, text, Some(prefix)))
                        }
                        super::backend::RuntimeTextOp::HasSuffix { dst, text, suffix }
                            if ver >= crate::format::TEXT_SLICE_OPS_VERSION =>
                        {
                            Some((dst, text, Some(suffix)))
                        }
                        super::backend::RuntimeTextOp::Eq { dst, lhs, rhs }
                            if ver >= crate::format::TEXT_EQ_CMP_OPS_VERSION =>
                        {
                            Some((dst, lhs, Some(rhs)))
                        }
                        super::backend::RuntimeTextOp::Split { dst, text, sep }
                            if ver >= crate::format::TEXT_SPLIT_HASH_OPS_VERSION =>
                        {
                            Some((dst, text, Some(sep)))
                        }
                        super::backend::RuntimeTextOp::IntToText { dst, src } => {
                            Some((dst, src, None))
                        }
                        super::backend::RuntimeTextOp::ByteLen { dst, text } => {
                            Some((dst, text, None))
                        }
                        _ => None,
                    });
                if let Some((dst, a, b_opt)) = admitted {
                    check_reg(pc, dst)?;
                    check_reg(pc, a)?;
                    if let Some(b) = b_opt {
                        check_reg(pc, b)?;
                    }
                    has_runtime_ops = true;
                } else {
                    return Err(JitRejectReason::UnsupportedInstruction {
                        pc,
                        detail: format!("TextExtended sub_op=0x{sub_op:02x}").into(),
                    });
                }
            }
            Instruction::TryBegin { .. } | Instruction::TryEnd
                if has_text_bridge_io || has_local_alloc_io =>
            {
                has_runtime_ops = true;
            }
            Instruction::RethrowException if has_text_bridge_io || has_local_alloc_io => {
                // Only reachable via exception unwind (which executes in Tier-0).
                deopt_to_tier0 = true;
                has_deopt_ops = true;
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
                if let Some((_, dst, src)) = decode_pure_unary_math_f64(*sub_op, operands) {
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
            Instruction::MemExtended { sub_op, operands } => {
                if has_views
                    && module.header.version_minor >= crate::format::LIST_FILL_VERSION
                    && let Some((list_r, val_r, count_r)) =
                        super::backend::decode_list_fill(*sub_op, operands)
                {
                    check_reg(pc, list_r)?;
                    check_reg(pc, val_r)?;
                    check_reg(pc, count_r)?;
                    has_runtime_ops = true;
                    has_deopt_ops = true;
                } else if allow_cold_deopt {
                    deopt_to_tier0 = true;
                    has_deopt_ops = true;
                } else {
                    return Err(JitRejectReason::UnsupportedInstruction {
                        pc,
                        detail: format!("MemExtended sub_op=0x{sub_op:02x}").into(),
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
            Instruction::Len { dst, arr, .. }
                if has_views || has_text_bridge_io || has_local_alloc_io =>
            {
                check_reg(pc, *dst)?;
                check_reg(pc, *arr)?;
            }
            Instruction::GetE { dst, arr, idx }
                if has_views || has_text_bridge_io || has_local_alloc_io =>
            {
                check_reg(pc, *dst)?;
                check_reg(pc, *arr)?;
                check_reg(pc, *idx)?;
            }
            Instruction::SetE { arr, idx, value } if has_views || has_local_alloc_io => {
                check_reg(pc, *arr)?;
                check_reg(pc, *idx)?;
                check_reg(pc, *value)?;
            }
            Instruction::GetF { dst, obj, .. } if has_views => {
                check_reg(pc, *dst)?;
                check_reg(pc, *obj)?;
            }
            Instruction::SetF { obj, value, .. } if has_views || has_local_alloc_io => {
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
                        native_callee = Some(calls.retain(callee_id, nc));
                        has_calls = true;
                    }
                    CalleeResolution::ConstGetter { bits, .. } if args.count == 0 => {
                        const_bits = Some(bits);
                    }
                    CalleeResolution::ConstGetter { .. } => {
                        return Err(JitRejectReason::UnsupportedInstruction {
                            pc,
                            detail: format!(
                                "ConstGetter requires 0 arguments for FunctionId({callee_raw})"
                            )
                            .into(),
                        });
                    }
                    CalleeResolution::InlineLeaf(leaf)
                        if leaf.param_reps.len() == usize::from(args.count)
                            && usize::from(desc.register_count) + usize::from(leaf.register_count)
                                <= usize::from(MAX_JIT_REGISTERS) =>
                    {
                        inline_leaf = Some(leaf);
                    }
                    CalleeResolution::InlineLeaf(_) => {
                        if allow_cold_deopt {
                            deopt_to_tier0 = true;
                            has_deopt_ops = true;
                        } else {
                            return Err(JitRejectReason::UnsupportedInstruction {
                                pc,
                                detail: format!(
                                    "InlineLeaf register/arity mismatch for FunctionId({callee_raw})"
                                )
                                .into(),
                            });
                        }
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
            inline_leaf,
            call_view_map: None,
            resolved_field_kind: None,
            deref_local_src: None,
            direct_method_idx: None,
            direct_method_recv: None,
            direct_method_steps: 0,
            fused_method_noop: false,
            ref_call: None,
            in_slot_kinds: List::new(),
        });
    }

    // Pass 2: resolve and validate every branch target against exact instruction boundaries.
    let mut has_backedge = false;
    for item in instructions.iter_mut() {
        if item.deopt_to_tier0 {
            continue;
        }
        if let Instruction::TryBegin { handler_offset } = item.instr {
            let target = i64::from(item.next_pc) + i64::from(handler_offset);
            if u32::try_from(target)
                .ok()
                .is_none_or(|tpc| !pc_to_index.contains_key(&tpc))
            {
                return Err(JitRejectReason::InvalidBranchTarget {
                    pc: item.pc,
                    target,
                });
            }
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

    // Only a completed pass resolves every branch. Neither a later
    // dataflow failure nor a backend refusal can create a backward edge.
    if !has_backedge {
        *pending = None;
    }

    if !fact.pure_no_alloc && !has_views && !has_text_bridge_io && !has_local_alloc_io {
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
    //
    // For local-alloc functions with `NewList`, element kinds (`Float` vs `Int`)
    // are inferred from `ListPush` operands in at most `MAX_JIT_VIEWS + 1` bounded
    // passes so mixed Float/Int local arrays verify without heuristics.
    let n_instr = instructions.len();
    let n_regs = usize::from(desc.register_count);
    let base_view_params = view_params;
    let default_local_elem = returns_local_array.map_or(ArrayElemKind::Float, |(e, _)| e);
    let mut local_elem_guesses = [default_local_elem; MAX_JIT_VIEWS];
    let mut local_elem_pinned = [false; MAX_JIT_VIEWS];
    let mut new_list_view_slots: Vec<Option<u8>> = vec![None; n_instr];
    let mut pass3_round = 0usize;

    let (view_params, visited, states, resolved_field_kinds, resolved_call_view_maps) = loop {
        let mut view_params = base_view_params.clone();
        new_list_view_slots.fill(None);
        let mut visited: Vec<bool> = vec![false; n_instr];
        let mut states: Vec<List<ScalarSlotKind>> =
            vec![List::from_elem(ScalarSlotKind::Unknown, n_regs); n_instr];
        let mut restart_for_local_elem = false;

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
                    ViewKind::List { elem }
                    | ViewKind::FixedArray { elem, .. }
                    | ViewKind::DynamicArray { elem } => {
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
                    ViewKind::RecordFieldArray { .. } | ViewKind::LocalOwned { .. } => {
                        unreachable!("derived/local views added in pass 3")
                    }
                };
            }
        }
        for &p_idx in text_params.iter() {
            let p = usize::from(p_idx);
            if p < n_regs {
                states[0][p] = ScalarSlotKind::TaggedValue;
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
        // An unmapped representation and an unassigned argument are both
        // Unknown. Their equality cannot justify a native read.
        if cur == expected && expected.is_live_value() {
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
            Instruction::Nop | Instruction::TryBegin { .. } | Instruction::TryEnd => {}
            Instruction::NewList { dst, .. } => {
                check_not_view_param(pc, *dst)?;
                let view_idx = if let Some(existing) = new_list_view_slots[idx] {
                    existing
                } else {
                    if view_params.len() >= MAX_JIT_VIEWS {
                        return Err(JitRejectReason::UnsupportedInstruction {
                            pc,
                            detail: format!("local array views exceed limit {MAX_JIT_VIEWS}")
                                .into(),
                        });
                    }
                    let next_idx = view_params.len() as u8;
                    let elem = local_elem_guesses[usize::from(next_idx)];
                    view_params.push(VerifiedArrayViewParam {
                        param_idx: LOCAL_OWNED_VIEW_PARAM,
                        view_idx: next_idx,
                        kind: ViewKind::LocalOwned { elem },
                        writable: true,
                    });
                    new_list_view_slots[idx] = Some(next_idx);
                    next_idx
                };
                let elem = match view_params[usize::from(view_idx)].kind {
                    ViewKind::LocalOwned { elem } => elem,
                    _ => unreachable!("NewList view slot must be LocalOwned"),
                };
                // Invalidate any other register aliasing this view_idx so a
                // re-executed `NewList` can never leave two live owners sharing
                // one descriptor slot.
                for (r, sk) in out.iter_mut().enumerate() {
                    if r != usize::from(dst.0)
                        && matches!(sk, ScalarSlotKind::ArrayView { view_idx: v, .. } if *v == view_idx)
                    {
                        *sk = ScalarSlotKind::Dead;
                    }
                }
                let kind = ScalarSlotKind::ArrayView {
                    view_idx,
                    param_idx: LOCAL_OWNED_VIEW_PARAM,
                    source_field: None,
                    elem,
                    writable: true,
                };
                resolved_field_kinds[idx] = Some(kind);
                out[usize::from(dst.0)] = kind;
            }
            Instruction::ListPush { list, val } => {
                let ScalarSlotKind::ArrayView {
                    view_idx,
                    param_idx: LOCAL_OWNED_VIEW_PARAM,
                    elem,
                    writable: true,
                    ..
                } = out[usize::from(list.0)]
                else {
                    return Err(JitRejectReason::UnsupportedInstruction {
                        pc,
                        detail: format!(
                            "ListPush requires local-owned ArrayView in r{}",
                            list.0
                        )
                        .into(),
                    });
                };
                let val_elem = match out[usize::from(val.0)] {
                    ScalarSlotKind::Float => ArrayElemKind::Float,
                    ScalarSlotKind::Int => ArrayElemKind::Int,
                    other => {
                        return Err(JitRejectReason::UnsupportedInstruction {
                            pc,
                            detail: format!(
                                "ListPush expects Float or Int in r{}, got {other:?}",
                                val.0
                            )
                            .into(),
                        });
                    }
                };
                let slot = usize::from(view_idx);
                if val_elem != elem {
                    if !local_elem_pinned[slot] && pass3_round < MAX_JIT_VIEWS {
                        local_elem_guesses[slot] = val_elem;
                        local_elem_pinned[slot] = true;
                        restart_for_local_elem = true;
                        break;
                    }
                    return Err(JitRejectReason::UnsupportedInstruction {
                        pc,
                        detail: format!(
                            "ListPush element mismatch on local view #{view_idx}: expected {elem:?}, got {val_elem:?}"
                        )
                        .into(),
                    });
                }
                local_elem_pinned[slot] = true;
            }
            Instruction::New {
                dst,
                type_id,
                field_count,
            } => {
                check_not_view_param(pc, *dst)?;
                out[usize::from(dst.0)] = ScalarSlotKind::OwnedRecord {
                    type_id: TypeId(*type_id),
                    field_count: *field_count as u16,
                };
            }
            Instruction::DropTyped { src, type_ref } => {
                if matches!(type_ref, TypeRef::Concrete(id) if *id == TypeId::TEXT)
                    || super::backend::runtime_list_text_drop_base(type_ref).is_some()
                {
                    check_not_view_param(pc, *src)?;
                    let sk = out[usize::from(src.0)];
                    let expected = if matches!(type_ref, TypeRef::Concrete(TypeId::TEXT)) {
                        ScalarSlotKind::TaggedValue
                    } else {
                        ScalarSlotKind::TextList
                    };
                    if sk != expected && sk != ScalarSlotKind::Unit {
                        return Err(JitRejectReason::UnsupportedInstruction {
                            pc,
                            detail: format!(
                                "DropTyped expects {expected:?} or Unit in r{}, got {:?}",
                                src.0, sk
                            )
                            .into(),
                        });
                    }
                    // Both backends publish Unit when the owner is retired.
                    out[usize::from(src.0)] = ScalarSlotKind::Unit;
                } else if let Some((expected_elem, _)) =
                    super::backend::runtime_scalar_array_type(type_ref)
                {
                    check_not_view_param(pc, *src)?;
                    let sk = out[usize::from(src.0)];
                    if let ScalarSlotKind::ArrayView {
                        view_idx,
                        param_idx: LOCAL_OWNED_VIEW_PARAM,
                        elem,
                        ..
                    } = sk
                        && elem != expected_elem
                        && !local_elem_pinned[usize::from(view_idx)]
                        && pass3_round < MAX_JIT_VIEWS
                    {
                        local_elem_guesses[usize::from(view_idx)] = expected_elem;
                        local_elem_pinned[usize::from(view_idx)] = true;
                        restart_for_local_elem = true;
                        break;
                    }
                    let ok = sk == ScalarSlotKind::Unit
                        || matches!(
                            sk,
                            ScalarSlotKind::ArrayView {
                                param_idx: LOCAL_OWNED_VIEW_PARAM,
                                elem,
                                ..
                            } if elem == expected_elem
                        );
                    if !ok {
                        return Err(JitRejectReason::UnsupportedInstruction {
                            pc,
                            detail: format!(
                                "DropTyped([Scalar; N]) expects local owned ArrayView({expected_elem:?}) or Unit in r{}, got {sk:?}",
                                src.0
                            )
                            .into(),
                        });
                    }
                    // Invalidate any alias sharing the dropped view_idx so no
                    // later instruction can dereference freed backing storage.
                    if let ScalarSlotKind::ArrayView { view_idx, .. } = sk {
                        for (r, slot_k) in out.iter_mut().enumerate() {
                            if r != usize::from(src.0)
                                && matches!(slot_k, ScalarSlotKind::ArrayView { view_idx: v, .. } if *v == view_idx)
                            {
                                *slot_k = ScalarSlotKind::Dead;
                            }
                        }
                    }
                    out[usize::from(src.0)] = ScalarSlotKind::Unit;
                } else if matches!(
                    out[usize::from(src.0)],
                    ScalarSlotKind::TaggedValue
                        | ScalarSlotKind::TextList
                        | ScalarSlotKind::OwnedRecord { .. }
                        | ScalarSlotKind::ArrayView {
                            param_idx: LOCAL_OWNED_VIEW_PARAM,
                            ..
                        }
                ) {
                    return Err(JitRejectReason::UnsupportedInstruction {
                        pc,
                        detail: "scalar DropTyped cannot retire an owned heap value".into(),
                    });
                }
            }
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
            Instruction::CloneTyped { dst, src, type_ref } => {
                check_not_view_param(pc, *dst)?;
                let src_kind = out[usize::from(src.0)];
                if let Some((expected_elem, _)) =
                    super::backend::runtime_scalar_array_type(type_ref)
                {
                    if let ScalarSlotKind::ArrayView {
                        view_idx,
                        param_idx: LOCAL_OWNED_VIEW_PARAM,
                        elem,
                        ..
                    } = src_kind
                        && elem != expected_elem
                        && !local_elem_pinned[usize::from(view_idx)]
                        && pass3_round < MAX_JIT_VIEWS
                    {
                        local_elem_guesses[usize::from(view_idx)] = expected_elem;
                        local_elem_pinned[usize::from(view_idx)] = true;
                        restart_for_local_elem = true;
                        break;
                    }
                    let ok = matches!(
                        src_kind,
                        ScalarSlotKind::ArrayView {
                            param_idx: LOCAL_OWNED_VIEW_PARAM,
                            elem,
                            ..
                        } if elem == expected_elem
                    );
                    if !ok {
                        return Err(JitRejectReason::UnsupportedInstruction {
                            pc,
                            detail: format!(
                                "CloneTyped([Scalar; N]) expects local ArrayView({expected_elem:?}) in r{}, got {src_kind:?}",
                                src.0
                            )
                            .into(),
                        });
                    }
                    out[usize::from(dst.0)] = ScalarSlotKind::TaggedValue;
                } else {
                    let is_text = matches!(type_ref, TypeRef::Concrete(TypeId::TEXT));
                    if !src_kind.is_live_value()
                        || matches!(
                            src_kind,
                            ScalarSlotKind::TextList
                                | ScalarSlotKind::OwnedRecord { .. }
                                | ScalarSlotKind::ArrayView { .. }
                        )
                        || is_text != (src_kind == ScalarSlotKind::TaggedValue)
                    {
                        return Err(JitRejectReason::UnsupportedInstruction {
                            pc,
                            detail: format!(
                                "CloneTyped kind mismatch on r{}: {:?} ({type_ref:?})",
                                src.0, src_kind
                            )
                            .into(),
                        });
                    }
                    out[usize::from(dst.0)] = src_kind;
                }
            }
            Instruction::Concat { dst, a, b } => {
                check_not_view_param(pc, *dst)?;
                require_read(pc, &out, *a, ScalarSlotKind::TaggedValue)?;
                require_read(pc, &out, *b, ScalarSlotKind::TaggedValue)?;
                out[usize::from(dst.0)] = ScalarSlotKind::TaggedValue;
            }
            Instruction::TextExtended { sub_op, operands } => {
                let Some(op) = super::backend::decode_runtime_text_op(*sub_op, operands) else {
                    return Err(JitRejectReason::UnsupportedInstruction {
                        pc,
                        detail: format!("TextExtended sub_op=0x{sub_op:02x}").into(),
                    });
                };
                match op {
                    super::backend::RuntimeTextOp::Trim { dst, text, mode } => {
                        check_not_view_param(pc, dst)?;
                        require_read(pc, &out, text, ScalarSlotKind::TaggedValue)?;
                        require_read(pc, &out, mode, ScalarSlotKind::Int)?;
                        out[usize::from(dst.0)] = ScalarSlotKind::TaggedValue;
                    }
                    super::backend::RuntimeTextOp::HasPrefix { dst, text, prefix } => {
                        check_not_view_param(pc, dst)?;
                        require_read(pc, &out, text, ScalarSlotKind::TaggedValue)?;
                        require_read(pc, &out, prefix, ScalarSlotKind::TaggedValue)?;
                        out[usize::from(dst.0)] = ScalarSlotKind::Bool;
                    }
                    super::backend::RuntimeTextOp::HasSuffix { dst, text, suffix } => {
                        check_not_view_param(pc, dst)?;
                        require_read(pc, &out, text, ScalarSlotKind::TaggedValue)?;
                        require_read(pc, &out, suffix, ScalarSlotKind::TaggedValue)?;
                        out[usize::from(dst.0)] = ScalarSlotKind::Bool;
                    }
                    super::backend::RuntimeTextOp::Eq { dst, lhs, rhs } => {
                        check_not_view_param(pc, dst)?;
                        require_read(pc, &out, lhs, ScalarSlotKind::TaggedValue)?;
                        require_read(pc, &out, rhs, ScalarSlotKind::TaggedValue)?;
                        out[usize::from(dst.0)] = ScalarSlotKind::Bool;
                    }
                    super::backend::RuntimeTextOp::Split { dst, text, sep } => {
                        check_not_view_param(pc, dst)?;
                        require_read(pc, &out, text, ScalarSlotKind::TaggedValue)?;
                        require_read(pc, &out, sep, ScalarSlotKind::TaggedValue)?;
                        out[usize::from(dst.0)] = ScalarSlotKind::TextList;
                    }
                    super::backend::RuntimeTextOp::IntToText { dst, src } => {
                        check_not_view_param(pc, dst)?;
                        require_read(pc, &out, src, ScalarSlotKind::Int)?;
                        out[usize::from(dst.0)] = ScalarSlotKind::TaggedValue;
                    }
                    super::backend::RuntimeTextOp::ByteLen { dst, text } => {
                        check_not_view_param(pc, dst)?;
                        require_read(pc, &out, text, ScalarSlotKind::TaggedValue)?;
                        out[usize::from(dst.0)] = ScalarSlotKind::Int;
                    }
                }
            }
            Instruction::Len { dst, arr, .. } => {
                check_not_view_param(pc, *dst)?;
                match out[usize::from(arr.0)] {
                    ScalarSlotKind::ArrayView { .. } => {}
                    ScalarSlotKind::TextList if has_text_bridge_io => {
                        has_runtime_ops = true;
                    }
                    _ => {
                        return Err(JitRejectReason::UnsupportedInstruction {
                            pc,
                            detail: format!("Len requires verified ArrayView in r{}", arr.0).into(),
                        });
                    }
                }
                out[usize::from(dst.0)] = ScalarSlotKind::Int;
            }
            Instruction::GetE { dst, arr, idx } => {
                check_not_view_param(pc, *dst)?;
                require_read(pc, &out, *idx, ScalarSlotKind::Int)?;
                match out[usize::from(arr.0)] {
                    ScalarSlotKind::ArrayView { elem, .. } => {
                        out[usize::from(dst.0)] = match elem {
                            ArrayElemKind::Float => ScalarSlotKind::Float,
                            ArrayElemKind::Int => ScalarSlotKind::Int,
                            ArrayElemKind::TaggedValue => ScalarSlotKind::TaggedValue,
                        };
                    }
                    ScalarSlotKind::TextList if has_text_bridge_io => {
                        has_runtime_ops = true;
                        out[usize::from(dst.0)] = ScalarSlotKind::TaggedValue;
                    }
                    _ => {
                        return Err(JitRejectReason::UnsupportedInstruction {
                            pc,
                            detail: format!("GetE requires verified ArrayView in r{}", arr.0)
                                .into(),
                        });
                    }
                }
            }
            Instruction::SetE { arr, idx, value } => {
                let ScalarSlotKind::ArrayView {
                    view_idx,
                    param_idx,
                    elem,
                    writable,
                    ..
                } = out[usize::from(arr.0)]
                else {
                    return Err(JitRejectReason::UnsupportedInstruction {
                        pc,
                        detail: format!("SetE requires verified writable ArrayView in r{}", arr.0)
                            .into(),
                    });
                };
                if !writable {
                    return Err(JitRejectReason::UnsupportedInstruction {
                        pc,
                        detail: format!("SetE rejected on immutable ArrayView r{}", arr.0).into(),
                    });
                }
                require_read(pc, &out, *idx, ScalarSlotKind::Int)?;
                if param_idx == LOCAL_OWNED_VIEW_PARAM
                    && !local_elem_pinned[usize::from(view_idx)]
                    && pass3_round < MAX_JIT_VIEWS
                {
                    let val_elem = match out[usize::from(value.0)] {
                        ScalarSlotKind::Float => Some(ArrayElemKind::Float),
                        ScalarSlotKind::Int => Some(ArrayElemKind::Int),
                        _ => None,
                    };
                    if let Some(ve) = val_elem
                        && ve != elem
                    {
                        local_elem_guesses[usize::from(view_idx)] = ve;
                        local_elem_pinned[usize::from(view_idx)] = true;
                        restart_for_local_elem = true;
                        break;
                    }
                }
                let expected_val = match elem {
                    ArrayElemKind::Float => ScalarSlotKind::Float,
                    ArrayElemKind::Int => ScalarSlotKind::Int,
                    ArrayElemKind::TaggedValue => {
                        return Err(JitRejectReason::UnsupportedInstruction {
                            pc,
                            detail: "SetE rejected on TaggedValue ArrayView".into(),
                        });
                    }
                };
                require_read(pc, &out, *value, expected_val)?;
            }
            Instruction::MemExtended { sub_op, operands } => {
                let Some((list_r, val_r, count_r)) =
                    super::backend::decode_list_fill(*sub_op, operands)
                else {
                    return Err(JitRejectReason::UnsupportedInstruction {
                        pc,
                        detail: format!("MemExtended sub_op=0x{sub_op:02x}").into(),
                    });
                };
                if idx + 1 >= instructions.len() || instructions[idx + 1].pc != instructions[idx].next_pc {
                    return Err(JitRejectReason::UnsupportedInstruction {
                        pc,
                        detail: "ListFill requires an in-region successor PC".into(),
                    });
                }
                let ScalarSlotKind::ArrayView {
                    view_idx,
                    source_field: None,
                    elem,
                    writable: true,
                    ..
                } = out[usize::from(list_r.0)]
                else {
                    return Err(JitRejectReason::UnsupportedInstruction {
                        pc,
                        detail: format!(
                            "ListFill requires verified writable List ArrayView in r{}",
                            list_r.0
                        )
                        .into(),
                    });
                };
                if !matches!(
                    view_params.get(usize::from(view_idx)).map(|vp| vp.kind),
                    Some(ViewKind::List { .. } | ViewKind::DynamicArray { .. })
                ) {
                    return Err(JitRejectReason::UnsupportedInstruction {
                        pc,
                        detail: format!("ListFill requires List storage for view #{view_idx}")
                            .into(),
                    });
                }
                require_read(pc, &out, count_r, ScalarSlotKind::Int)?;
                let expected_val = match elem {
                    ArrayElemKind::Float => ScalarSlotKind::Float,
                    ArrayElemKind::Int => ScalarSlotKind::Int,
                    ArrayElemKind::TaggedValue => {
                        return Err(JitRejectReason::UnsupportedInstruction {
                            pc,
                            detail: "ListFill rejected on TaggedValue ArrayView".into(),
                        });
                    }
                };
                require_read(pc, &out, val_r, expected_val)?;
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
            } => match out[usize::from(obj.0)] {
                ScalarSlotKind::RecordView {
                    type_id,
                    field_count,
                    writable,
                    ..
                } => {
                    if !writable {
                        return Err(JitRejectReason::UnsupportedInstruction {
                            pc,
                            detail: format!("SetF rejected on immutable RecordView r{}", obj.0)
                                .into(),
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
                ScalarSlotKind::OwnedRecord {
                    type_id,
                    field_count,
                } => {
                    if *field_idx >= u32::from(field_count) {
                        return Err(JitRejectReason::UnsupportedInstruction {
                            pc,
                            detail: format!(
                                "SetF field_idx {field_idx} out of bounds for OwnedRecord ({field_count} fields)"
                            )
                            .into(),
                        });
                    }
                    let field_slot = *field_idx as u16;
                    let Some(fk) = classify_record_field(module, type_id, field_slot) else {
                        return Err(JitRejectReason::UnsupportedInstruction {
                            pc,
                            detail: format!(
                                "SetF unsupported field #{field_idx} on OwnedRecord TypeId({})",
                                type_id.0
                            )
                            .into(),
                        });
                    };
                    let store_kind = match fk {
                        RecordFieldKind::Scalar(sk) => {
                            require_read(pc, &out, *value, sk)?;
                            sk
                        }
                        RecordFieldKind::FixedArray(elem, _) | RecordFieldKind::List(elem) => {
                            let vk = out[usize::from(value.0)];
                            let ok = vk == ScalarSlotKind::TaggedValue
                                || matches!(
                                    vk,
                                    ScalarSlotKind::ArrayView {
                                        param_idx: LOCAL_OWNED_VIEW_PARAM,
                                        elem: e,
                                        ..
                                    } if e == elem
                                );
                            if !ok {
                                return Err(JitRejectReason::UnsupportedInstruction {
                                    pc,
                                    detail: format!(
                                        "SetF on OwnedRecord array field #{field_idx} requires TaggedValue or local ArrayView({elem:?}) in r{}, got {vk:?}",
                                        value.0
                                    )
                                    .into(),
                                });
                            }
                            ScalarSlotKind::TaggedValue
                        }
                    };
                    if let Some(prev) = resolved_field_kinds[idx]
                        && prev != store_kind
                    {
                        return Err(JitRejectReason::UnsupportedInstruction {
                            pc,
                            detail: "SetF resolved conflicting field kinds across CFG paths".into(),
                        });
                    }
                    resolved_field_kinds[idx] = Some(store_kind);
                }
                _ => {
                    return Err(JitRejectReason::UnsupportedInstruction {
                        pc,
                        detail: format!(
                            "SetF requires verified writable RecordView or OwnedRecord in r{}",
                            obj.0
                        )
                        .into(),
                    });
                }
            },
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
                    Some(Constant::String(_)) if has_text_bridge_io => {
                        out[usize::from(dst.0)] = ScalarSlotKind::TaggedValue
                    }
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
                let (_, dst, src) = decode_pure_unary_math_f64(*sub_op, operands)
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
                if let Some(leaf) = item.inline_leaf.as_deref() {
                    for (k, &rep) in leaf.param_reps.iter().enumerate() {
                        let arg_reg = crate::instruction::Reg(args.start.0 + k as u16);
                        require_read(pc, &out, arg_reg, rep_to_slot_kind(rep))?;
                    }
                    out[usize::from(dst.0)] = rep_to_slot_kind(leaf.return_rep);
                } else if item.native_callee.is_none() && item.const_bits.is_some() {
                    let cf = facts.get(FunctionId(*callee_raw)).expect("const getter fact");
                    out[usize::from(dst.0)] = rep_to_slot_kind(cf.return_rep);
                } else {
                let nc = item.native_callee.as_deref().expect("verified native callee");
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
                if let Some((expected_elem, _)) = returns_local_array {
                    let cur = out[usize::from(value.0)];
                    if let ScalarSlotKind::ArrayView {
                        view_idx,
                        param_idx: LOCAL_OWNED_VIEW_PARAM,
                        elem,
                        ..
                    } = cur
                        && elem != expected_elem
                        && !local_elem_pinned[usize::from(view_idx)]
                        && pass3_round < MAX_JIT_VIEWS
                    {
                        local_elem_guesses[usize::from(view_idx)] = expected_elem;
                        local_elem_pinned[usize::from(view_idx)] = true;
                        restart_for_local_elem = true;
                        break;
                    }
                    let ok = matches!(
                        cur,
                        ScalarSlotKind::ArrayView {
                            param_idx: LOCAL_OWNED_VIEW_PARAM,
                            elem,
                            ..
                        } if elem == expected_elem
                    );
                    if !ok {
                        return Err(JitRejectReason::UnsupportedInstruction {
                            pc,
                            detail: format!(
                                "Ret requires local owned ArrayView({expected_elem:?}) in r{}, got {cur:?}",
                                value.0
                            )
                            .into(),
                        });
                    }
                } else if let Some((tid, fc)) = returns_owned_record {
                    require_read(
                        pc,
                        &out,
                        *value,
                        ScalarSlotKind::OwnedRecord {
                            type_id: tid,
                            field_count: fc,
                        },
                    )?;
                } else {
                    let expected = if returns_unit {
                        ScalarSlotKind::Unit
                    } else if returns_tagged_value {
                        ScalarSlotKind::TaggedValue
                    } else {
                        rep_to_slot_kind(fact.return_rep)
                    };
                    require_read(pc, &out, *value, expected)?;
                }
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
                    // Both predecessors are reachable. An unassigned slot on
                    // either edge cannot be restored as a scalar at the join.
                    // A loop temporary first written in the body is not an
                    // initialized input of its own header.
                    let prior = states[succ][r];
                    let joined = match (prior, out[r]) {
                        (a, b) if a == b => a,
                        (ScalarSlotKind::Unit, ScalarSlotKind::TaggedValue)
                        | (ScalarSlotKind::TaggedValue, ScalarSlotKind::Unit) => {
                            ScalarSlotKind::TaggedValue
                        }
                        _ => ScalarSlotKind::Dead,
                    };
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
        if restart_for_local_elem {
            pass3_round += 1;
            continue;
        }
        break (
            view_params,
            visited,
            states,
            resolved_field_kinds,
            resolved_call_view_maps,
        );
    };

    // Attach verified flow-sensitive slot kinds to every instruction and build
    // a merged summary for legacy PC-free helpers.
    let mut summary_kinds = List::from_elem(ScalarSlotKind::Unknown, n_regs);
    let mut visited_ret = false;
    for (idx, item) in instructions.iter_mut().enumerate() {
        item.in_slot_kinds = states[idx].clone();
        item.resolved_field_kind = resolved_field_kinds[idx];
        item.call_view_map = resolved_call_view_maps[idx];
        if visited[idx] {
            if matches!(item.instr, Instruction::Ret { .. } | Instruction::RetV) {
                visited_ret = true;
            }
            for r in 0..n_regs {
                summary_kinds[r] = ScalarSlotKind::join(summary_kinds[r], states[idx][r]);
            }
        } else if has_text_bridge_io || has_local_alloc_io {
            // Unreachable blocks (e.g. exception-unwind handlers and dead
            // epilogues after early returns) never execute along normal native
            // control flow; route them to cold deopt barriers so backends never
            // lower instructions against `Unknown` slot kinds.
            item.deopt_to_tier0 = true;
            has_deopt_ops = true;
        }
    }
    if (has_text_bridge_io || has_local_alloc_io) && !visited_ret {
        return Err(JitRejectReason::UnsupportedInstruction {
            pc: 0,
            detail: "runtime-bridge function has no reachable native return".into(),
        });
    }

    Ok(VerifiedScalarRegion {
        func_id,
        register_count: desc.register_count,
        frame_reg_count: desc.register_count,
        inlined_max_frames: 0,
        inlined_max_registers: 0,
        param_count: desc.params.len(),
        param_reps: fact.param_reps.clone(),
        view_params,
        return_rep: fact.return_rep,
        returns_unit,
        returns_tagged_value,
        has_backedge,
        has_calls,
        has_deopt_ops,
        has_runtime_ops,
        has_inline_ref_deref: false,
        slot_kinds: summary_kinds,
        bytecode_digest: fact.bytecode_digest,
        bytecode_len: body.len(),
        instructions,
        pc_to_index,
        direct_methods: List::new(),
    })
}

/// Verified pure-numeric / array-view outermost loop subgraph for mid-function
/// on-stack replacement (OSR) inside allocating functions (T6607).
#[derive(Debug, Clone)]
pub struct VerifiedOsrLoop {
    /// Exact bytecode PC of the loop header (`CmpI` / `CmpF` / `JmpCmp`).
    pub entry_pc: u32,
    /// Distinct out-of-loop exit PCs emitted as synthetic `deopt_to_tier0` stubs.
    pub exit_pcs: List<u32>,
    /// Live-in scalar registers `(reg, kind)` validated & unboxed at loop entry.
    pub live_in_scalars: List<(u16, ScalarSlotKind)>,
    /// Registers that may be written inside the loop; exit materialization
    /// updates ONLY these registers so outer-frame objects are never clobbered.
    pub written_regs: List<u16>,
    /// Complete verified region ready for `aarch64::emit_region`.
    pub region: VerifiedScalarRegion,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum OsrEntryKind {
    Int,
    Float,
    Bool,
    Unit,
    TaggedValue,
    Array {
        elem: Option<ArrayElemKind>,
        writable: bool,
    },
    Record {
        type_id: TypeId,
        field_count: u16,
        writable: bool,
    },
}

// Stage 2 overwrites a complete input row on first visit. Pack only
// reached, non-deopt rows, in discovery order, and reuse both allocations
// between passes. A stored end is positive because the frame is nonempty.
struct ForwardKinds {
    ends: List<Option<std::num::NonZeroU32>>,
    cells: List<Option<OsrEntryKind>>,
    width: usize,
}

impl ForwardKinds {
    fn new(len: usize, active: usize, width: usize) -> Self {
        const { assert!(MAX_JIT_INSTRUCTIONS * MAX_JIT_REGISTERS as usize <= u32::MAX as usize) };
        debug_assert!(active <= len && len <= MAX_JIT_INSTRUCTIONS);
        debug_assert!((1..=usize::from(MAX_JIT_REGISTERS)).contains(&width));
        Self {
            ends: List::from_elem(None, len),
            cells: List::with_capacity(active * width),
            width,
        }
    }

    fn start(&mut self, entry: &[Option<OsrEntryKind>]) {
        if !self.cells.is_empty() {
            self.ends.as_mut_slice().fill(None);
            self.cells.clear();
        }
        self.merge(0, entry);
    }

    fn row(&self, pc: usize) -> &[Option<OsrEntryKind>] {
        let end = self.ends[pc]
            .expect("only visited rows enter the worklist")
            .get() as usize;
        &self.cells.as_slice()[end - self.width..end]
    }

    // Stage 2 only fills missing constraints. Stage 3 still checks the
    // complete kind lattice, including incompatible incoming kinds.
    fn merge(&mut self, pc: usize, incoming: &[Option<OsrEntryKind>]) -> bool {
        debug_assert_eq!(incoming.len(), self.width);
        let Some(end) = self.ends[pc] else {
            self.cells.extend(incoming.iter().copied());
            self.ends[pc] = std::num::NonZeroU32::new(self.cells.len() as u32);
            return true;
        };
        let end = end.get() as usize;
        let mut changed = false;
        let row = &mut self.cells.as_mut_slice()[end - self.width..end];
        for (old, &new) in row.iter_mut().zip(incoming) {
            if old.is_none() && new.is_some() {
                *old = new;
                changed = true;
            }
        }
        changed
    }
}

fn rep_to_osr_entry_kind(rep: ValueRep) -> Option<OsrEntryKind> {
    match rep {
        ValueRep::UnboxedI64 => Some(OsrEntryKind::Int),
        ValueRep::UnboxedF64 => Some(OsrEntryKind::Float),
        ValueRep::UnboxedBool => Some(OsrEntryKind::Bool),
        _ => None,
    }
}

/// A move into a cold call has no typed consumer inside the native loop.
/// For an unmodified value parameter its declared scalar representation is
/// a candidate entry guard. A register can have been reused before the
/// header, so the live frame still has to pass unbox_slot_kind at entry.
fn forwarded_scalar(
    desc: &crate::module::FunctionDescriptor,
    fact: &crate::typed_facts::FunctionExecutionFact,
    reg: usize,
) -> Option<OsrEntryKind> {
    use crate::typed_facts::OwnershipFact;
    let ty = &desc.params.get(reg)?.type_ref;
    if fact.param_ownership.get(reg) != Some(&OwnershipFact::UniqueOwned)
        || desc.semantic_params.as_ref()
            .and_then(|params| params.get(reg))
            .and_then(Option::as_ref)
            .is_some_and(|sem| sem != ty)
    {
        return None;
    }
    let rep = *fact.param_reps.get(reg)?;
    match (ty, rep) {
        (TypeRef::Concrete(TypeId::INT), ValueRep::UnboxedI64)
        | (TypeRef::Concrete(TypeId::FLOAT), ValueRep::UnboxedF64)
        | (TypeRef::Concrete(TypeId::BOOL), ValueRep::UnboxedBool) => rep_to_osr_entry_kind(rep),
        _ => None,
    }
}

/// One (definition, next CFG target) per register. A header is itself a
/// target, so a literal reaches it in the same preheader iff it is the
/// next target. (0, 0) is impossible for a strictly preceding definition.
struct LocalOrigins(List<(u16, u16)>);

impl LocalOrigins {
    fn index(
        decoded: &[(u32, u32, Instruction)],
        targets: &[bool],
        n_regs: usize,
        mut seen: RegisterSet,
        allowed: impl Fn(&Instruction) -> bool,
    ) -> Option<Self> {
        if decoded.len() != targets.len()
            || decoded.len() > MAX_JIT_INSTRUCTIONS
            || n_regs > usize::from(MAX_JIT_REGISTERS)
        {
            return None;
        }
        let mut slots = List::from_elem((0, 0), n_regs);
        let mut next = u16::try_from(decoded.len()).ok()?;
        for (i, (_, _, op)) in decoded.iter().enumerate().rev() {
            // Scan cold operations too. A second definition or drop kills
            // the candidate regardless of which path reaches this header.
            let definition = match op {
                Instruction::TryBegin { .. } | Instruction::TryEnd => return None,
                Instruction::Ret { .. } | Instruction::RetV => None,
                Instruction::Call { dst, args, .. } => {
                    if args.count != 0 && usize::from(args.start.0) + usize::from(args.count) > n_regs {
                        return None;
                    }
                    Some(*dst)
                }
                Instruction::DropTyped { src, .. } if allowed(op) => Some(*src),
                _ if allowed(op) => osr_instr_def(op),
                _ => return None,
            };
            let index = u16::try_from(i).ok()?;
            if let Some(Reg(dst)) = definition {
                let reg = usize::from(dst);
                let pair = slots.get_mut(reg)?;
                if !seen.contains(reg) {
                    *pair = (index, next);
                    seen.insert(reg);
                } else {
                    *pair = (0, 0);
                }
            }
            // A branch may enter at the definition itself.
            if targets[i] {
                next = index;
            }
        }
        Some(Self(slots))
    }

    fn guard(
        &self,
        module: &VbcModule,
        decoded: &[(u32, u32, Instruction)],
        reg: usize,
        header: usize,
    ) -> Option<OsrEntryKind> {
        let &(source, next) = self.0.get(reg)?;
        if source >= next || usize::from(next) != header {
            return None;
        }
        // Never substitute literal bits. OSR unboxes the live value on entry.
        let (_, kind, _) = scalar_literal(module, &decoded.get(usize::from(source))?.2)?;
        match kind {
            ScalarSlotKind::Int => Some(OsrEntryKind::Int),
            ScalarSlotKind::Float => Some(OsrEntryKind::Float),
            ScalarSlotKind::Bool => Some(OsrEntryKind::Bool),
            _ => None,
        }
    }
}

/// A verifier row for a checked register window. Liveness and inherited
/// entry values use separate tables with the same bounded representation.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct RegisterSet([u64; (MAX_JIT_REGISTERS as usize).div_ceil(64)]);

impl RegisterSet {
    fn all(n_regs: usize) -> Self {
        let mut set = Self::default();
        let words = n_regs / 64;
        set.0[..words].fill(u64::MAX);
        let tail = n_regs % 64;
        if tail != 0 {
            set.0[words] = (1u64 << tail) - 1;
        }
        set
    }

    fn insert(&mut self, r: usize) {
        self.0[r / 64] |= 1 << (r % 64);
    }

    fn contains(&self, r: usize) -> bool {
        self.0[r / 64] & (1 << (r % 64)) != 0
    }

    fn remove(&mut self, r: usize) {
        self.0[r / 64] &= !(1 << (r % 64));
    }

    fn merge(&mut self, incoming: Self) -> bool {
        let mut changed = false;
        for (word, other) in self.0.iter_mut().zip(incoming.0) {
            changed |= other & !*word != 0;
            *word |= other;
        }
        changed
    }
}

/// Index into the bounded decoded body, never a byte PC or a region index.
/// The optional normal successor fits in two bytes even for a jump to zero.
#[repr(transparent)]
#[derive(Clone, Copy)]
struct FullIndex(std::num::NonZeroU16);

impl FullIndex {
    fn new(index: usize) -> Option<Self> {
        if index >= MAX_JIT_INSTRUCTIONS {
            return None;
        }
        std::num::NonZeroU16::new(u16::try_from(index + 1).ok()?).map(Self)
    }

    // Decode advances by at least one byte. Portable trimming only removes
    // rows, so the original PCs are still strictly increasing afterwards.
    // Neither operand bytes nor the final one-past PC can name a destination.
    fn resolve(decoded: &[(u32, u32, Instruction)], target: i64) -> Option<Self> {
        let pc = u32::try_from(target).ok()?;
        Self::new(decoded.binary_search_by_key(&pc, |row| row.0).ok()?)
    }

    fn get(self) -> usize {
        usize::from(self.0.get() - 1)
    }
}

/// Conservative backward liveness across an entire function body.
/// Any unrecognized opcode conservatively marks every register live (`use_all`)
/// so a live register is NEVER misclassified as dead. Trivial-scalar `DropTyped`
/// only retires its slot without reading its payload; non-trivial `DropTyped`
/// marks its source register used so owned heap slots stay live through cleanup.
#[cfg(test)]
fn compute_function_liveness(
    decoded: &[(u32, u32, Instruction)],
    full_targets: &[Option<FullIndex>],
    n_regs: usize,
) -> List<RegisterSet> {
    compute_function_liveness_with(decoded, full_targets, n_regs, false)
}

fn compute_scoped_function_liveness(
    decoded: &[(u32, u32, Instruction)],
    full_targets: &[Option<FullIndex>],
    n_regs: usize,
) -> List<RegisterSet> {
    compute_function_liveness_with(decoded, full_targets, n_regs, true)
}

fn compute_function_liveness_with(
    decoded: &[(u32, u32, Instruction)],
    full_targets: &[Option<FullIndex>],
    n_regs: usize,
    scoped_handlers: bool,
) -> List<RegisterSet> {
    let total = decoded.len();
    let all = RegisterSet::all(n_regs);
    let mut handlers = List::new();
    let mut flow = super::liveness::Flow::new(total);
    let mut live = List::with_capacity(total);
    // A complete fixed register envelope only observes the named frame
    // slots. Keep even the old destination live, so this proof never relies
    // on a successful store. Escaped slots still have address_taken guards.
    fn fixed_reads<const N: usize>(
        bytes: &[u8], n_regs: usize, read: &mut impl FnMut(usize),
    ) -> bool {
        let Ok(regs) = crate::encoding::decode_exact_registers::<N>(bytes, "OSR liveness")
        else {
            return false;
        };
        for reg in regs {
            let r = usize::from(reg.0);
            if r >= n_regs {
                return false;
            }
            read(r);
        }
        true
    }
    for (i, (_, next_pc, instr)) in decoded.iter().enumerate() {
        if let Instruction::TryBegin { handler_offset } = instr {
            let target = i64::from(*next_pc) + i64::from(*handler_offset);
            let Some(index) = FullIndex::resolve(decoded, target) else {
                return List::from_elem(all, total);
            };
            handlers.push(index);
        }
        let falls_through = !matches!(
            instr,
            Instruction::Jmp { .. }
                | Instruction::Ret { .. }
                | Instruction::RetV
                | Instruction::TailCall { .. }
                | Instruction::Throw { .. }
                | Instruction::RethrowException
        );
        // Apply instruction def / use transfer conservatively.
        let mut def: Option<usize> = None;
        let mut use_all = false;
        // A method call can read the entire register window. Build
        // the mask directly so no transfer spills a list of operands.
        let mut uses = RegisterSet::default();
        let mut read = |r: usize| {
            if r < n_regs {
                uses.insert(r);
            }
        };

        if let Some((dst, inputs)) = osr_assignment(instr) {
            def = Some(usize::from(dst.0));
            inputs.visit(|r| read(usize::from(r.0)));
        } else {
            match instr {
                Instruction::Nop
                | Instruction::RetV
                | Instruction::Jmp { .. }
                | Instruction::TryBegin { .. }
                | Instruction::TryEnd
                | Instruction::RethrowException
                | Instruction::LocalStorage { .. }
                | Instruction::SetCallWitness { .. }
                | Instruction::BindMethodReceiver { .. }
                | Instruction::BindProtocolReceiver { .. }
                | Instruction::Spec { .. } => {}
                Instruction::DiscardException { dst }
                | Instruction::TypeLayout { dst, .. }
                | Instruction::TypeResource { dst, .. }
                | Instruction::TypeIdentity { dst, .. }
                | Instruction::TypeInspect { dst, .. }
                | Instruction::ProgramStaticGet { dst, .. }
                | Instruction::StaticSlotRef { dst, .. } => {
                    def = Some(usize::from(dst.0));
                }
                Instruction::ProgramStaticSet { value, .. } => {
                    read(usize::from(value.0));
                }
                Instruction::DerefMut { ref_reg, value } => {
                    read(usize::from(ref_reg.0));
                    read(usize::from(value.0));
                }
                Instruction::CmpG { dst, a, b, .. } => {
                    def = Some(usize::from(dst.0));
                    read(usize::from(a.0));
                    read(usize::from(b.0));
                }
                Instruction::JmpIf { cond, .. } | Instruction::JmpNot { cond, .. } => {
                    read(usize::from(cond.0));
                }
                Instruction::JmpCmp { a, b, .. } => {
                    read(usize::from(a.0));
                    read(usize::from(b.0));
                }
                Instruction::SetE { arr, idx, value } => {
                    read(usize::from(arr.0));
                    read(usize::from(idx.0));
                    read(usize::from(value.0));
                }
                Instruction::DropTyped { src, type_ref } => {
                    def = Some(usize::from(src.0));
                    if !is_trivial_scalar_type_ref(type_ref) {
                        read(usize::from(src.0));
                    }
                }
                Instruction::Ret { value } | Instruction::Throw { error: value } => {
                    read(usize::from(value.0));
                }
                Instruction::New { dst, .. }
                | Instruction::NewList { dst, .. }
                | Instruction::NewMap { dst, .. }
                | Instruction::MakeVariantTyped { dst, .. } => {
                    def = Some(usize::from(dst.0));
                }
                Instruction::ChkRef { ref_reg } => {
                    read(usize::from(ref_reg.0));
                }
                Instruction::Ref { dst, src }
                | Instruction::RefMut { dst, src }
                | Instruction::RefLocal { dst, src }
                | Instruction::RefObj { dst, src }
                | Instruction::RefChecked { dst, src, .. }
                | Instruction::RefUnsafe { dst, src, .. }
                | Instruction::Deref { dst, ref_reg: src } => {
                    def = Some(usize::from(dst.0));
                    read(usize::from(src.0));
                }
                Instruction::SetF { obj, value, .. }
                | Instruction::ListPush {
                    list: obj,
                    val: value,
                }
                | Instruction::SetVariantData {
                    variant: obj,
                    value,
                    ..
                } => {
                    read(usize::from(obj.0));
                    read(usize::from(value.0));
                }
                Instruction::CallG { dst, args, .. } => {
                    def = Some(usize::from(dst.0));
                    for k in 0..u16::from(args.count) {
                        read(usize::from(args.start.0.saturating_add(k)));
                    }
                }
                Instruction::CallM {
                    dst,
                    receiver,
                    args,
                    ..
                } => {
                    def = Some(usize::from(dst.0));
                    read(usize::from(receiver.0));
                    for k in 0..u16::from(args.count) {
                        read(usize::from(args.start.0.saturating_add(k)));
                    }
                }
                Instruction::Pack {
                    dst,
                    src_start,
                    count,
                } => {
                    def = Some(usize::from(dst.0));
                    for k in 0..u16::from(*count) {
                        read(usize::from(src_start.0.saturating_add(k)));
                    }
                }
                Instruction::DebugPrint { value } => {
                    read(usize::from(value.0));
                }
                Instruction::Assert { cond, .. } => {
                    read(usize::from(cond.0));
                }
                Instruction::Panic { .. } => {}
                Instruction::PanicValue { message } => {
                    read(usize::from(message.0));
                }
                Instruction::PanicAt {
                    message,
                    file,
                    line,
                    column,
                } => {
                    read(usize::from(message.0));
                    read(usize::from(file.0));
                    read(usize::from(line.0));
                    read(usize::from(column.0));
                }
                Instruction::TextExtended { sub_op, operands }
                    if *sub_op == crate::instruction::TextSubOpcode::AdoptOwned.to_byte() =>
                {
                    use_all = !fixed_reads::<4>(operands, n_regs, &mut read);
                }
                Instruction::MemExtended { sub_op, operands }
                    if *sub_op == crate::instruction::MemSubOpcode::Replace.to_byte() =>
                {
                    use_all = !fixed_reads::<3>(operands, n_regs, &mut read);
                }
                // Handle interpreter-only forms here. Never retry a
                // rejected native envelope with a less strict decoder.
                Instruction::TextExtended { sub_op, operands }
                    if matches!(
                        crate::instruction::TextSubOpcode::from_byte(*sub_op),
                        Some(
                            crate::instruction::TextSubOpcode::Copy
                                | crate::instruction::TextSubOpcode::ReleaseStorage
                                | crate::instruction::TextSubOpcode::ParseInt
                                | crate::instruction::TextSubOpcode::ParseFloat
                                | crate::instruction::TextSubOpcode::FloatToText
                                | crate::instruction::TextSubOpcode::UIntToText
                                | crate::instruction::TextSubOpcode::CharLen
                                | crate::instruction::TextSubOpcode::IsEmpty
                                | crate::instruction::TextSubOpcode::IsUtf8
                                | crate::instruction::TextSubOpcode::AsBytes
                                | crate::instruction::TextSubOpcode::Capacity
                                | crate::instruction::TextSubOpcode::TryZeroOwned
                        )
                    ) =>
                {
                    let mut cursor = 0usize;
                    if let (Ok(dst), Ok(src)) = (
                        crate::encoding::decode_reg(operands, &mut cursor),
                        crate::encoding::decode_reg(operands, &mut cursor),
                    ) && cursor == operands.len()
                    {
                        def = Some(usize::from(dst.0));
                        read(usize::from(src.0));
                    } else {
                        use_all = true;
                    }
                }
                Instruction::MemExtended { sub_op, operands }
                    if *sub_op == crate::instruction::MemSubOpcode::ListFill.to_byte() =>
                {
                    let mut cursor = 0usize;
                    if let (Ok(list_r), Ok(val_r), Ok(cnt_r)) = (
                        crate::encoding::decode_reg(operands, &mut cursor),
                        crate::encoding::decode_reg(operands, &mut cursor),
                        crate::encoding::decode_reg(operands, &mut cursor),
                    ) && cursor == operands.len()
                    {
                        read(usize::from(list_r.0));
                        read(usize::from(val_r.0));
                        read(usize::from(cnt_r.0));
                    } else {
                        use_all = true;
                    }
                }
                Instruction::DropRef { src } => {
                    read(usize::from(src.0));
                }
                _ => {
                    use_all = true;
                }
            }
        }

        live.push(if use_all { all } else { uses });
        flow.set(
            i,
            def.filter(|&r| r < n_regs).map(|r| r as u16),
            falls_through,
            full_targets[i].map(FullIndex::get),
        );
    }
    solve_live_rows(&mut flow, &mut live);
    // Every instruction can fail before its definition. Prefer exact
    // structured TryBegin/TryEnd handler-stack scoping when provable by a
    // bounded forward fixed-point; otherwise fail closed to unioning all
    // handlers into every row.
    if !handlers.is_empty() {
        let mut exceptional = RegisterSet::default();
        for &index in &handlers {
            exceptional.merge(live[index.get()]);
        }
        if scoped_handlers
            && let Some(stacks) = compute_handler_stacks(decoded, full_targets)
        {
            for _ in 0..=(MAX_LIVENESS_HANDLER_STACK + 1) {
                let mut changed = false;
                for (i, st_opt) in stacks.iter().enumerate() {
                    if let Some(st) = st_opt {
                        for &h in st.as_slice() {
                            let h_live = live[usize::from(h)];
                            if live[i].merge(h_live) {
                                flow.enqueue(i);
                                changed = true;
                            }
                        }
                    }
                }
                if !changed {
                    break;
                }
                solve_live_rows(&mut flow, &mut live);
            }
            for (i, st_opt) in stacks.iter().enumerate() {
                if st_opt.is_none() {
                    live[i].merge(exceptional);
                }
            }
        } else {
            for row in &mut live {
                row.merge(exceptional);
            }
        }
    }
    live
}

const MAX_LIVENESS_HANDLER_STACK: usize = 16;

#[derive(Clone, Copy, PartialEq, Eq)]
struct LivenessHandlerStack {
    len: u8,
    items: [u16; MAX_LIVENESS_HANDLER_STACK],
}

impl LivenessHandlerStack {
    const fn empty() -> Self {
        Self {
            len: 0,
            items: [0; MAX_LIVENESS_HANDLER_STACK],
        }
    }

    fn as_slice(&self) -> &[u16] {
        &self.items[..usize::from(self.len)]
    }

    fn push(mut self, handler_idx: u16) -> Option<Self> {
        let len = usize::from(self.len);
        if len >= MAX_LIVENESS_HANDLER_STACK {
            return None;
        }
        self.items[len] = handler_idx;
        self.len += 1;
        Some(self)
    }

    fn pop(mut self) -> Option<Self> {
        if self.len == 0 {
            return None;
        }
        self.len -= 1;
        self.items[usize::from(self.len)] = 0;
        Some(self)
    }
}

/// Prove exact active `TryBegin..TryEnd` handler stacks per instruction via
/// bounded forward propagation. Returns `None` on any unstructured join,
/// underflow, or nesting beyond [`MAX_LIVENESS_HANDLER_STACK`], letting the
/// caller fail closed to global handler union.
fn compute_handler_stacks(
    decoded: &[(u32, u32, Instruction)],
    full_targets: &[Option<FullIndex>],
) -> Option<List<Option<LivenessHandlerStack>>> {
    let total = decoded.len();
    if total == 0 || total > usize::from(u16::MAX) {
        return None;
    }
    let mut stacks = List::from_elem(None, total);
    let mut wl = List::with_capacity(total.min(64));
    stacks[0] = Some(LivenessHandlerStack::empty());
    wl.push(0usize);

    while let Some(i) = wl.pop() {
        let st = stacks[i]?;
        let (_, next_pc, ref instr) = decoded[i];
        let mut prop = |target: usize, next_st: LivenessHandlerStack| -> bool {
            if target >= total {
                return false;
            }
            match stacks[target] {
                None => {
                    stacks[target] = Some(next_st);
                    wl.push(target);
                    true
                }
                Some(prev) => prev == next_st,
            }
        };
        match instr {
            Instruction::TryBegin { handler_offset } => {
                let target = i64::from(next_pc) + i64::from(*handler_offset);
                let h_idx = FullIndex::resolve(decoded, target)?.get();
                let h_u16 = u16::try_from(h_idx).ok()?;
                if !prop(h_idx, st) {
                    return None;
                }
                let pushed = st.push(h_u16)?;
                if i + 1 < total && !prop(i + 1, pushed) {
                    return None;
                }
            }
            Instruction::TryEnd => {
                let popped = st.pop()?;
                if i + 1 < total && !prop(i + 1, popped) {
                    return None;
                }
            }
            _ => {
                let falls_through = !matches!(
                    instr,
                    Instruction::Jmp { .. }
                        | Instruction::Ret { .. }
                        | Instruction::RetV
                        | Instruction::TailCall { .. }
                        | Instruction::Throw { .. }
                        | Instruction::RethrowException
                );
                if falls_through && i + 1 < total && !prop(i + 1, st) {
                    return None;
                }
                if let Some(t) = full_targets[i]
                    && !prop(t.get(), st)
                {
                    return None;
                }
            }
        }
    }
    Some(stacks)
}

fn solve_live_rows(flow: &mut super::liveness::Flow, live: &mut [RegisterSet]) {
    flow.solve(|pred, at, def| {
        let mut needed = live[at];
        if let Some(reg) = def {
            needed.remove(usize::from(reg));
        }
        live[pred].merge(needed)
    });
}

// A borrowed interval over the final decoded body. Portable trimming has
// already reindexed the branch map, and all deopt barriers are now fixed.
struct LoopGraph<'a> {
    start: usize,
    body: &'a [(u32, u32, Instruction)],
    targets: &'a [Option<FullIndex>],
    deopt: &'a [bool],
}

impl LoopGraph<'_> {
    // Canonical order for both Flow and the OSR worklists: fallthrough,
    // then a distinct in-range jump. A jump to the next instruction is
    // exactly one edge, even for an unconditional jump.
    #[inline]
    fn successors(&self, at: usize) -> [Option<usize>; 2] {
        if self.deopt[at] {
            return [None; 2];
        }
        let next = at + 1;
        let jump = self.targets[at]
            .and_then(|target| target.get().checked_sub(self.start))
            .filter(|&to| to < self.body.len());
        if jump == Some(next) {
            return [Some(next), None];
        }
        let falls = next < self.body.len()
            && !matches!(
                self.body[at].2,
                Instruction::Jmp { .. } | Instruction::Ret { .. }
            );
        [falls.then_some(next), jump]
    }
}

// The two first-use searches share one LIFO worklist. A bit for each
// (register, instruction) stays set after pop to close cycles. Consecutive
// instructions on the same register usually touch just one bitmap word.
struct UseWalk<'a> {
    graph: &'a LoopGraph<'a>,
    marks: List<u64>,
    touched: List<u16>,
    pending: List<(u16, u16)>,
}

impl<'a> UseWalk<'a> {
    fn new(graph: &'a LoopGraph<'a>, width: usize) -> Self {
        const {
            assert!(MAX_JIT_INSTRUCTIONS <= u16::MAX as usize);
            assert!(
                (MAX_JIT_INSTRUCTIONS * MAX_JIT_REGISTERS as usize).div_ceil(64)
                    <= u16::MAX as usize
            );
        }
        debug_assert!(
            graph.body.len() <= MAX_JIT_INSTRUCTIONS && width <= usize::from(MAX_JIT_REGISTERS)
        );
        Self {
            graph,
            marks: List::from_elem(0, (graph.body.len() * width).div_ceil(64)),
            touched: List::new(),
            pending: List::new(),
        }
    }

    fn reset(&mut self) {
        self.pending.clear();
        while let Some(word) = self.touched.pop() {
            self.marks[usize::from(word)] = 0;
        }
    }

    fn push(&mut self, at: usize, reg: usize) {
        if self.graph.deopt[at] {
            return;
        }
        // Admission already checked every tracked destination against the
        // frame width. Cold instructions are never visited as producers.
        let key = reg * self.graph.body.len() + at;
        let word = key / 64;
        let bit = 1u64 << (key % 64);
        let bits = &mut self.marks[word];
        if *bits & bit == 0 {
            if *bits == 0 {
                self.touched.push(word as u16);
            }
            *bits |= bit;
            self.pending.push((at as u16, reg as u16));
        }
    }

    fn follow(&mut self, at: usize, reg: usize) {
        for to in self.graph.successors(at).into_iter().flatten() {
            self.push(to, reg);
        }
    }

    fn pop(&mut self) -> Option<(usize, usize)> {
        self.pending
            .pop()
            .map(|(at, reg)| (usize::from(at), usize::from(reg)))
    }
}

/// Only the header row is needed after the native subgraph converges.
/// Cold exits are handled by whole-function liveness at their resume PC.
fn loop_header_liveness(
    graph: &LoopGraph<'_>,
    reachable: &[bool],
    n_regs: usize,
) -> RegisterSet {
    let mut live = List::from_elem(RegisterSet::default(), graph.body.len());
    let mut flow = super::liveness::Flow::new(graph.body.len());
    for (i, (_, _, instr)) in graph.body.iter().enumerate() {
        if !reachable[i] || graph.deopt[i] {
            continue;
        }
        let def = osr_instr_flow(instr, |r| {
            if usize::from(r.0) < n_regs {
                live[i].insert(usize::from(r.0));
            }
        })
        .map(|r| r.0)
        .filter(|&r| usize::from(r) < n_regs);
        let [fall, jump] = graph.successors(i);
        flow.set(i, def, fall.is_some(), jump);
    }
    solve_live_rows(&mut flow, &mut live);
    live[0]
}

#[cfg(test)]
#[path = "../../tests/interpreter/jit_flow_contract.rs"]
mod flow_contract;

/// The inputs of one successful assignment. Keep calls as a range and
/// retain aliased operands in evaluation order, including a read of dst.
#[derive(Clone, Copy)]
enum OsrInputs {
    Empty,
    One(Reg),
    Pair(Reg, Reg),
    Arguments(crate::instruction::RegRange),
}

impl OsrInputs {
    #[inline]
    fn visit(self, mut read: impl FnMut(Reg)) {
        match self {
            Self::Empty => {}
            Self::One(src) => read(src),
            Self::Pair(a, b) => {
                read(a);
                read(b);
            }
            Self::Arguments(args) => {
                for k in 0..u16::from(args.count) {
                    read(Reg(args.start.0.saturating_add(k)));
                }
            }
        }
    }
}

/// Decode each extended envelope once for both sides of the transfer.
/// None supplies no definition. Whole-function analysis must then apply
/// its interpreter transfer or keep the entire frame live.
#[inline]
fn osr_assignment(instr: &Instruction) -> Option<(Reg, OsrInputs)> {
    use Instruction as I;
    use OsrInputs::{Arguments, Empty, One, Pair};

    Some(match instr {
        I::LoadI { dst, .. }
        | I::LoadSmallI { dst, .. }
        | I::LoadF { dst, .. }
        | I::LoadK { dst, .. }
        | I::LoadTrue { dst }
        | I::LoadFalse { dst }
        | I::LoadUnit { dst }
        | I::NewList { dst, .. }
        | I::New { dst, .. } => (*dst, Empty),
        I::Mov { dst, src }
        | I::CloneTyped { dst, src, .. }
        | I::Not { dst, src }
        | I::CvtIF { dst, src, .. }
        | I::CvtBI { dst, src, .. }
        | I::CvtFI { dst, src, .. }
        | I::CvtToF { dst, src, .. }
        | I::CvtToI { dst, src, .. }
        | I::UnaryI { dst, src, .. }
        | I::UnaryF { dst, src, .. }
        | I::Len { dst, arr: src, .. }
        | I::GetF { dst, obj: src, .. }
        | I::Bitwise { op: BitwiseOp::Not, dst, a: src, .. } => (*dst, One(*src)),
        I::Concat { dst, a, b }
        | I::BinaryI { dst, a, b, .. }
        | I::BinaryF { dst, a, b, .. }
        | I::CmpI { dst, a, b, .. }
        | I::CmpF { dst, a, b, .. }
        | I::Bitwise { dst, a, b, .. }
        | I::GetE { dst, arr: a, idx: b, .. } => (*dst, Pair(*a, *b)),
        I::Call { dst, args, .. } => (*dst, Arguments(*args)),
        I::MathExtended { sub_op, operands } => {
            let (_, dst, src) = decode_pure_unary_math_f64(*sub_op, operands)?;
            (dst, One(src))
        }
        I::TextExtended { .. } => {
            let (_, dst, a, b) = super::backend::runtime_text_args(instr)?;
            (dst, b.map_or(One(a), |other| Pair(a, other)))
        }
        I::DropTyped { src, type_ref: TypeRef::Concrete(TypeId::TEXT) } => (*src, One(*src)),
        I::DropTyped { src, type_ref }
            if super::backend::runtime_maybe_scalar_drop_base(type_ref).is_some()
                || super::backend::runtime_scalar_array_type(type_ref).is_some()
                || super::backend::runtime_owned_record_drop_type_id(type_ref).is_some() =>
        {
            (*src, One(*src))
        }
        I::Ref { dst, src } | I::RefLocal { dst, src } => (*dst, One(*src)),
        I::Deref { dst, ref_reg } => (*dst, One(*ref_reg)),
        _ => return None,
    })
}

#[inline]
fn osr_instr_def(instr: &Instruction) -> Option<Reg> {
    if let Instruction::CallM { dst, .. } = instr {
        return Some(*dst);
    }
    osr_assignment(instr).map(|(dst, _)| dst)
}

/// Native transfers also include reads without a destination. These
/// apply to the admitted subgraph only, after deopt edges were cut.
fn osr_instr_flow(instr: &Instruction, mut read: impl FnMut(Reg)) -> Option<Reg> {
    if let Some((dst, inputs)) = osr_assignment(instr) {
        inputs.visit(read);
        return Some(dst);
    }
    match instr {
        Instruction::CallM {
            dst,
            receiver,
            args,
            ..
        } => {
            read(*receiver);
            for k in 0..u16::from(args.count) {
                read(Reg(args.start.0.saturating_add(k)));
            }
            return Some(*dst);
        }
        Instruction::ChkRef { ref_reg } => read(*ref_reg),
        Instruction::Ret { value } => read(*value),
        Instruction::DropTyped { src, type_ref }
            if super::backend::runtime_list_text_drop_base(type_ref).is_some() =>
        {
            read(*src);
        }
        Instruction::MemExtended { sub_op, operands } => {
            if let Some((list, value, count)) = super::backend::decode_list_fill(*sub_op, operands) {
                read(list);
                read(value);
                read(count);
            }
        }
        Instruction::JmpCmp { a, b, .. } => {
            read(*a);
            read(*b);
        }
        Instruction::SetE { arr, idx, value } => {
            read(*arr);
            read(*idx);
            read(*value);
        }
        Instruction::ListPush { list, val } => {
            read(*list);
            read(*val);
        }
        Instruction::JmpIf { cond, .. } | Instruction::JmpNot { cond, .. } => read(*cond),
        _ => {}
    }
    None
}

fn osr_merge_entry_kind(slot: &mut Option<OsrEntryKind>, req: OsrEntryKind) -> bool {
    match (*slot, req) {
        (None, r) => {
            *slot = Some(r);
            true
        }
        (Some(a), b) if a == b => true,
        (
            Some(OsrEntryKind::Array {
                elem: e1,
                writable: w1,
            }),
            OsrEntryKind::Array {
                elem: e2,
                writable: w2,
            },
        ) => {
            let elem = match (e1, e2) {
                (None, x) | (x, None) => x,
                (Some(a), Some(b)) if a == b => Some(a),
                _ => return false,
            };
            *slot = Some(OsrEntryKind::Array {
                elem,
                writable: w1 || w2,
            });
            true
        }
        (
            Some(OsrEntryKind::Record {
                type_id: t1,
                field_count: f1,
                writable: w1,
            }),
            OsrEntryKind::Record {
                type_id: t2,
                field_count: f2,
                writable: w2,
            },
        ) if t1 == t2 && f1 == f2 => {
            *slot = Some(OsrEntryKind::Record {
                type_id: t1,
                field_count: f1,
                writable: w1 || w2,
            });
            true
        }
        _ => false,
    }
}

/// Query inclusive backedge spans in nondecreasing end order. After scanning
/// through `end`, `first` is one past the last forbidden opcode, or zero.
/// Hence every opcode in `start..=end` is allowed exactly when `start >= first`.
pub(crate) fn osr_span_filter(
    mut allowed: impl FnMut(usize) -> bool,
) -> impl FnMut(usize, usize) -> bool {
    let mut next = 0;
    let mut first = 0;
    move |start, end| {
        debug_assert!(start <= end && next <= end + 1);
        while next <= end {
            if !allowed(next) {
                first = next + 1;
            }
            next += 1;
        }
        start >= first
    }
}

/// Discover and strictly verify outermost pure-numeric / array-view loop
/// subgraphs inside `func_id` for mid-function OSR execution (T6607).
///
/// Fails closed (returns an empty list or skips individual loops) on any
/// unverified opcode, multi-entry loop, ambiguous live-in kind, register
/// window overflow, or CFG dataflow conflict.
pub fn verify_osr_loop_regions(
    module: &VbcModule,
    func_id: FunctionId,
    facts: &TypedExecutionFacts,
) -> List<VerifiedOsrLoop> {
    verify_osr_loop_regions_with_callees(module, func_id, facts, &mut |_| {
        CalleeResolution::Unavailable
    })
}

/// Discover and strictly verify outermost OSR loop subgraphs inside `func_id`,
/// optionally resolving pure-scalar direct callees (`ConstGetter` or viewless
/// native callees) via `resolve_callee` and permitting `GetF` on verified
/// parameter `RecordView`s (T6607).
pub fn verify_osr_loop_regions_with_callees(
    module: &VbcModule,
    func_id: FunctionId,
    facts: &TypedExecutionFacts,
    resolve_callee: &mut dyn FnMut(FunctionId) -> CalleeResolution,
) -> List<VerifiedOsrLoop> {
    let mut loops = verify_loop_regions(
        module,
        func_id,
        facts,
        resolve_callee,
        LoopRoute::External,
        None,
        #[cfg(feature = "dispatch_samples")]
        None,
    );
    loops.retain_mut(|osr| expand_inline_leaves(&mut osr.region));
    loops
}

/// The portable executor can stop before an interior return. Do not pass
/// such a graph to the native emitter, whose exit layout is different.
#[cfg(feature = "portable_loops")]
pub(crate) fn verify_portable_loop_regions(
    module: &VbcModule,
    func_id: FunctionId,
    facts: &TypedExecutionFacts,
) -> List<VerifiedOsrLoop> {
    verify_loop_regions(
        module,
        func_id,
        facts,
        &mut |_| CalleeResolution::Unavailable,
        LoopRoute::Portable,
        None,
        #[cfg(feature = "dispatch_samples")]
        None,
    )
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum LoopRoute {
    External,
    Image,
    Portable,
}

pub(super) mod guarded_join;
mod returned;

// Propose disjoint chains only after verifying their constituent loops.
// A clean loop must leave through its lexical successor. The intervening
// code has no control transfers, calls, storage operations or ownership
// changes. The ordinary verifier still checks the entire proposed graph.
fn osr_chain_spans(
    loops: &[VerifiedOsrLoop],
    decoded: &[(u32, u32, Instruction)],
    allowed: impl Fn(&Instruction) -> bool,
    address_taken: &RegisterSet,
    guarded: &mut Map<usize, guarded_join::Span>,
) -> List<(usize, usize)> {
    use Instruction as I;

    // Suppressing an intermediate resume must preserve any externally
    // observable slot. Check the participating loops AND their bridges.
    // A reference elsewhere in the function need not split every chain.
    let has_addresses = *address_taken != RegisterSet::default();
    let independent = |op: &Instruction| {
        if !has_addresses {
            return true;
        }
        let exposed = |r: Reg| r.0 >= MAX_JIT_REGISTERS || address_taken.contains(usize::from(r.0));
        let mut borrowed = false;
        let dst = osr_instr_flow(op, |src| borrowed |= exposed(src));
        !borrowed && !dst.is_some_and(exposed)
    };
    let mut spans = List::new();
    let mut run: Option<(usize, usize, usize)> = None;
    for osr in loops {
        let Some(start) = FullIndex::resolve(decoded, osr.entry_pc.into()).map(FullIndex::get) else {
            return List::new();
        };
        let count = osr.region.instructions.len() - osr.exit_pcs.len();
        let end = start + count - 1;
        // A relocation can invalidate the cross-loop alias check even in
        // the first loop. Rebuild all views on a separate OSR entry.
        let clean = !osr.region.has_runtime_ops
            && osr.exit_pcs.as_slice() == [decoded[end].1]
            && osr
                .region
                .view_params
                .iter()
                .all(|v| matches!(v.kind, ViewKind::DynamicArray { .. }))
            && osr.region.instructions.as_slice()[..count]
                .iter()
                .all(|i| {
                    // Every constituent may call a pure scalar child. The
                    // combined graph rechecks the link at its original PC.
                    !i.deopt_to_tier0
                        && independent(&i.instr)
                        && (!matches!(i.instr, I::Call { .. })
                            // A verified inline leaf has scalar parameters, no
                            // backedge and no nested call. The combined graph
                            // takes it from this exact original site below.
                            || i.inline_leaf.is_some()
                            || i.native_callee.as_deref().is_some_and(|nc| {
                                nc.callee_view_count == 0 && !nc.callee_has_backedge
                            }))
                });
        if let Some((first, last, tail)) = run {
            if clean
                && tail < start
                && decoded[tail + 1..start].iter().all(|(_, _, op)| {
                    matches!(
                        op,
                        I::Nop
                            | I::Mov { .. }
                            | I::LoadI { .. }
                            | I::LoadSmallI { .. }
                            | I::LoadF { .. }
                            | I::LoadK { .. }
                            | I::LoadTrue { .. }
                            | I::LoadFalse { .. }
                            | I::LoadUnit { .. }
                            | I::UnaryI { .. }
                            | I::UnaryF { .. }
                            | I::BinaryF { .. }
                            | I::BinaryI { .. }
                    ) && allowed(op) && independent(op)
                })
            {
                run = Some((first, start, end));
                continue;
            }
            if first != last {
                spans.push((first, tail));
            }
        }
        run = clean.then_some((start, start, end));
    }
    if let Some((first, last, tail)) = run
        && first != last
    {
        spans.push((first, tail));
    }
    guarded_join::propose(
        loops,
        decoded,
        allowed,
        independent,
        &mut spans,
        guarded,
    );
    if spans.is_empty() {
        return spans;
    }
    // The full verifier checks ordinary incoming branches. Switch arms,
    // exception handlers and other transfers outside that table cannot
    // originate in a chain. Reject any such entry into its interior.
    let mut extra_targets = List::from_elem(false, decoded.len());
    for (_, next_pc, op) in decoded {
        if !matches!(
            op,
            Instruction::TryBegin { .. }
                | Instruction::Switch { .. }
                | Instruction::Guard { .. }
                | Instruction::CtxProvide { .. }
                | Instruction::ProvideContextMethods { .. }
        ) {
            continue;
        }
        let mut valid = true;
        crate::bytecode::visit_control_offsets(op, |offset| {
            let target = i64::from(*next_pc) + i64::from(offset);
            if let Some(idx) = FullIndex::resolve(decoded, target) {
                extra_targets[idx.get()] = true;
            } else {
                valid = false;
            }
        });
        if !valid {
            return List::new();
        }
    }
    spans.retain(|&(first, tail)| {
        if let Some(span) = guarded.get(&first) {
            // The skipped arm has no executable native instructions.
            // A handler may enter that original VM-only area, never a
            // live interior block of the proposed native region.
            !extra_targets.as_slice()[first + 1..span.skip].contains(&true)
                && !extra_targets.as_slice()[span.take..=tail].contains(&true)
        } else {
            !extra_targets.as_slice()[first + 1..=tail].contains(&true)
        }
    });
    spans
}

fn scalar_type_id_to_slot_kind(tid: TypeId) -> Option<ScalarSlotKind> {
    match tid {
        TypeId::INT => Some(ScalarSlotKind::Int),
        TypeId::FLOAT => Some(ScalarSlotKind::Float),
        TypeId::BOOL => Some(ScalarSlotKind::Bool),
        TypeId::UNIT => Some(ScalarSlotKind::Unit),
        _ => None,
    }
}

fn slot_kind_to_osr_entry_kind(kind: ScalarSlotKind) -> Option<OsrEntryKind> {
    match kind {
        ScalarSlotKind::Int => Some(OsrEntryKind::Int),
        ScalarSlotKind::Float => Some(OsrEntryKind::Float),
        ScalarSlotKind::Bool => Some(OsrEntryKind::Bool),
        ScalarSlotKind::Unit => Some(OsrEntryKind::Unit),
        ScalarSlotKind::TaggedValue => Some(OsrEntryKind::TaggedValue),
        _ => None,
    }
}

mod sites;
use sites::{Sites, Step};

#[derive(Clone, Copy)]
struct OsrDirectMethodSite {
    resume_idx: usize,
    call_idx: usize,
    end_idx: usize,
    entry: super::runtime_bridge::DirectMethodEntry,
}

#[derive(Clone, Copy)]
enum FusedDefaultSource {
    Const(i64),
    Reg(u16),
}

fn eval_fused_default_setup(
    decoded: &[(u32, u32, Instruction)],
    is_cfg_target: &[bool],
    start: usize,
    end: usize,
    val_kind: ScalarSlotKind,
    map_reg: Reg,
    key_reg: Reg,
    maybe_dst: Reg,
    unwrap_arg: Reg,
    unwrap_dst: Reg,
    fn_live_after: Option<&RegisterSet>,
    reg_limit: u16,
) -> Option<FusedDefaultSource> {
    if end < start || end - start > 2 {
        return None;
    }
    let mut tracked: smallvec::SmallVec<[(u16, FusedDefaultSource); 2]> = smallvec::SmallVec::new();
    let resolve = |tracked: &[(u16, FusedDefaultSource)], r: u16| -> Option<FusedDefaultSource> {
        if let Some((_, src)) = tracked.iter().rev().find(|&&(dst, _)| dst == r) {
            return Some(*src);
        }
        if r == maybe_dst.0 || r >= reg_limit {
            return None;
        }
        Some(FusedDefaultSource::Reg(r))
    };
    for j in start..end {
        if is_cfg_target[j] {
            return None;
        }
        let (d, src) = match decoded[j].2 {
            Instruction::LoadI { dst, value } if val_kind == ScalarSlotKind::Int => {
                (dst, FusedDefaultSource::Const(value))
            }
            Instruction::LoadSmallI { dst, value } if val_kind == ScalarSlotKind::Int => {
                (dst, FusedDefaultSource::Const(i64::from(value)))
            }
            Instruction::LoadF { dst, value } if val_kind == ScalarSlotKind::Float => {
                (dst, FusedDefaultSource::Const(value.to_bits() as i64))
            }
            Instruction::LoadTrue { dst } if val_kind == ScalarSlotKind::Bool => {
                (dst, FusedDefaultSource::Const(1))
            }
            Instruction::LoadFalse { dst } if val_kind == ScalarSlotKind::Bool => {
                (dst, FusedDefaultSource::Const(0))
            }
            Instruction::LoadUnit { dst } if val_kind == ScalarSlotKind::Unit => {
                (dst, FusedDefaultSource::Const(crate::value::Value::unit().to_bits() as i64))
            }
            Instruction::Mov { dst, src } => (dst, resolve(&tracked, src.0)?),
            _ => return None,
        };
        if d == map_reg || d == key_reg || d == maybe_dst || d.0 >= reg_limit {
            return None;
        }
        if d != unwrap_dst && fn_live_after.is_none_or(|live| live.contains(usize::from(d.0))) {
            return None;
        }
        tracked.push((d.0, src));
    }
    resolve(&tracked, unwrap_arg.0)
}

fn classify_osr_direct_method(
    module: &VbcModule,
    decoded: &[(u32, u32, Instruction)],
    is_cfg_target: &[bool],
    fn_live: &[RegisterSet],
    reg_limit: u16,
    idx: usize,
) -> Option<OsrDirectMethodSite> {
    use super::runtime_bridge::DirectMethodFusion;
    use crate::interpreter::dispatch_table::conventions::Receiver;
    use crate::interpreter::dispatch_table::handlers::map_probe::{
        self, DirectMethodKind,
    };

    if module.header.version_minor < crate::format::MAP_DIRECT_OPS_VERSION
        || idx == 0
        || is_cfg_target[idx]
    {
        return None;
    }
    let (call_pc, _, Instruction::CallM { dst, receiver, method_id, args }) = &decoded[idx] else {
        return None;
    };
    if dst.0 >= reg_limit
        || receiver.0 >= reg_limit
        || !(0..u16::from(args.count))
            .all(|k| args.start.0.saturating_add(k) < reg_limit)
    {
        return None;
    }
    let method_name = module.get_string(crate::StringId(*method_id))?;
    if !matches!(
        method_name,
        "core.collections.map.Map.get"
            | "core.collections.map.Map.insert"
            | "core.base.maybe.Maybe.unwrap_or"
            | "core.base.maybe.Maybe.unwrap"
    ) {
        return None;
    }
    let Instruction::SetCallWitness { type_args } = &decoded[idx - 1].2 else {
        return None;
    };
    let (target, func) = module.direct_witnessed_method(method_name, args.count, type_args)?;
    let kind = map_probe::classify_direct_method(module, target);
    let shape = Receiver::classify(module, func);
    match (kind, shape) {
        (DirectMethodKind::MapGet { map_tid, maybe_tid }, Receiver::Shared) => {
            if args.count != 1 {
                return None;
            }
            let [TypeRef::Concrete(TypeId::TEXT), TypeRef::Concrete(val_tid)] =
                type_args.as_slice()
            else {
                return None;
            };
            let val_kind = scalar_type_id_to_slot_kind(*val_tid)?;
            // Fuse straight-line `Map.get + [0..=2 pure scalar default ops] + SetCallWitness + Maybe.unwrap_or`
            // whenever the intermediate `Maybe` dies immediately after `unwrap_or` and the
            // selected `Maybe.unwrap_or` body independently passes `T7027`/`T7032`.
            for gap in 0..=2usize {
                let witness_idx = idx + 1 + gap;
                let unwrap_idx = witness_idx + 1;
                if unwrap_idx >= decoded.len()
                    || is_cfg_target[witness_idx]
                    || is_cfg_target[unwrap_idx]
                {
                    break;
                }
                let Instruction::CallM {
                    dst: unwrap_dst,
                    receiver: unwrap_recv,
                    args: unwrap_args,
                    ..
                } = &decoded[unwrap_idx].2
                else {
                    continue;
                };
                if *unwrap_recv != *dst || unwrap_args.count != 1 {
                    continue;
                }
                let Some(unwrap_site) = classify_osr_direct_method(
                    module,
                    decoded,
                    is_cfg_target,
                    fn_live,
                    reg_limit,
                    unwrap_idx,
                ) else {
                    continue;
                };
                if unwrap_site.entry.kind
                    != (DirectMethodKind::MaybeUnwrapOr { maybe_tid })
                    || unwrap_site.entry.val_kind != val_kind
                {
                    continue;
                }
                let live_after = fn_live.get(unwrap_idx + 1);
                if *unwrap_dst != *dst
                    && live_after.is_none_or(|live| live.contains(usize::from(dst.0)))
                {
                    continue;
                }
                let Some(default_src) = eval_fused_default_setup(
                    decoded,
                    is_cfg_target,
                    idx + 1,
                    witness_idx,
                    val_kind,
                    *receiver,
                    args.start,
                    *dst,
                    unwrap_args.start,
                    *unwrap_dst,
                    live_after,
                    reg_limit,
                ) else {
                    continue;
                };
                let (default_const, default_reg) = match default_src {
                    FusedDefaultSource::Const(c) => (Some(c), 0),
                    FusedDefaultSource::Reg(r) => (None, r),
                };
                let step_count = u8::try_from(unwrap_idx - (idx - 1) + 1).ok()?;
                return Some(OsrDirectMethodSite {
                    resume_idx: idx - 1,
                    call_idx: unwrap_idx,
                    end_idx: unwrap_idx,
                    entry: super::runtime_bridge::DirectMethodEntry {
                        kind: DirectMethodKind::MapGet { map_tid, maybe_tid },
                        fusion: DirectMethodFusion::MapGetUnwrapOr {
                            default_const,
                            default_reg,
                            maybe_reg: dst.0,
                        },
                        val_kind,
                        recv_reg: receiver.0,
                        arg0_reg: args.start.0,
                        resume_pc: decoded[idx - 1].0,
                        call_pc: *call_pc,
                        step_count,
                    },
                });
            }
            Some(OsrDirectMethodSite {
                resume_idx: idx - 1,
                call_idx: idx,
                end_idx: idx,
                entry: super::runtime_bridge::DirectMethodEntry {
                    kind,
                    fusion: DirectMethodFusion::Single,
                    val_kind,
                    recv_reg: receiver.0,
                    arg0_reg: args.start.0,
                    resume_pc: decoded[idx - 1].0,
                    call_pc: *call_pc,
                    step_count: 2,
                },
            })
        }
        (DirectMethodKind::MapInsert { maybe_tid, .. }, Receiver::Mutable) => {
            if args.count != 2 || idx < 2 || is_cfg_target[idx - 1] {
                return None;
            }
            let Instruction::RefLocal {
                dst: ref_dst,
                src: map_reg,
            } = decoded[idx - 2].2
            else {
                return None;
            };
            if ref_dst != *receiver
                || ref_dst == map_reg
                || map_reg.0 >= reg_limit
                || fn_live
                    .get(idx + 1)
                    .is_some_and(|live| live.contains(usize::from(ref_dst.0)))
            {
                return None;
            }
            let [TypeRef::Concrete(TypeId::TEXT), TypeRef::Concrete(val_tid)] =
                type_args.as_slice()
            else {
                return None;
            };
            let val_kind = scalar_type_id_to_slot_kind(*val_tid)?;
            let (end_idx, fusion) = if idx + 1 < decoded.len()
                && !is_cfg_target[idx + 1]
                && let Instruction::DropTyped {
                    src: drop_src,
                    type_ref: drop_ty,
                } = &decoded[idx + 1].2
                && *drop_src == *dst
                && super::backend::is_maybe_scalar_drop_type(module, drop_ty)
                    .is_some_and(|dt| dt == maybe_tid || dt == TypeId::MAYBE)
            {
                (
                    idx + 1,
                    DirectMethodFusion::MapInsertDiscard { dst_reg: dst.0 },
                )
            } else {
                (idx, DirectMethodFusion::Single)
            };
            Some(OsrDirectMethodSite {
                resume_idx: idx - 2,
                call_idx: idx,
                end_idx,
                entry: super::runtime_bridge::DirectMethodEntry {
                    kind,
                    fusion,
                    val_kind,
                    recv_reg: map_reg.0,
                    arg0_reg: args.start.0,
                    resume_pc: decoded[idx - 2].0,
                    call_pc: *call_pc,
                    step_count: 3,
                },
            })
        }
        (DirectMethodKind::MaybeUnwrapOr { .. }, Receiver::Value) => {
            if args.count != 1 {
                return None;
            }
            let [TypeRef::Concrete(val_tid)] = type_args.as_slice() else {
                return None;
            };
            let val_kind = scalar_type_id_to_slot_kind(*val_tid)?;
            Some(OsrDirectMethodSite {
                resume_idx: idx - 1,
                call_idx: idx,
                end_idx: idx,
                entry: super::runtime_bridge::DirectMethodEntry {
                    kind,
                    fusion: DirectMethodFusion::Single,
                    val_kind,
                    recv_reg: receiver.0,
                    arg0_reg: args.start.0,
                    resume_pc: decoded[idx - 1].0,
                    call_pc: *call_pc,
                    step_count: 2,
                },
            })
        }
        (DirectMethodKind::MaybeUnwrap { .. }, Receiver::Value) => {
            if args.count != 0 {
                return None;
            }
            let [TypeRef::Concrete(val_tid)] = type_args.as_slice() else {
                return None;
            };
            let val_kind = scalar_type_id_to_slot_kind(*val_tid)?;
            Some(OsrDirectMethodSite {
                resume_idx: idx - 1,
                call_idx: idx,
                end_idx: idx,
                entry: super::runtime_bridge::DirectMethodEntry {
                    kind,
                    fusion: DirectMethodFusion::Single,
                    val_kind,
                    recv_reg: receiver.0,
                    arg0_reg: 0,
                    resume_pc: decoded[idx - 1].0,
                    call_pc: *call_pc,
                    step_count: 2,
                },
            })
        }
        _ => None,
    }
}

fn verify_loop_regions(
    module: &VbcModule,
    func_id: FunctionId,
    facts: &TypedExecutionFacts,
    resolve_callee: &mut dyn FnMut(FunctionId) -> CalleeResolution,
    route: LoopRoute,
    mut chains: Option<&mut List<VerifiedOsrLoop>>,
    #[cfg(feature = "dispatch_samples")] mut scan: Option<&mut super::osr_samples::LoopScan>,
) -> List<VerifiedOsrLoop> {
    // No second pass, callee lookup, or speculative evaluation for diagnostics.
    macro_rules! trace_scan {
        ($method:ident($($arg:expr),*)) => {
            #[cfg(feature = "dispatch_samples")]
            if let Some(log) = scan.as_deref_mut() {
                log.$method($($arg),*);
            }
        };
    }
    let allow_returns = route == LoopRoute::Portable;
    let mut safe_resolve = |callee: FunctionId| -> CalleeResolution {
        if callee == func_id {
            return CalleeResolution::Unavailable;
        }
        let candidate = resolve_callee(callee);
        match candidate {
            CalleeResolution::ConstGetter { bits, kind }
                if route != LoopRoute::Image
                    && classify_const_getter(module, callee, facts) != Some((kind, bits)) =>
            {
                CalleeResolution::Unavailable
            }
            CalleeResolution::InlineLeaf(ref leaf)
                if route != LoopRoute::Image
                    && classify_inline_leaf(module, callee, facts).as_deref()
                        != Some(&**leaf) =>
            {
                CalleeResolution::Unavailable
            }
            CalleeResolution::Native(ref nc)
                if !native_frame_fits(module, callee, nc, route)
                    || nc.callee_view_params[..usize::from(nc.callee_view_count)]
                        .iter()
                        .flatten()
                        .any(|vp| {
                            vp.writable
                                && (!nc.callee_is_bridged_ref_owner
                                    || vp.param_idx != LOCAL_OWNED_VIEW_PARAM)
                        }) =>
            {
                CalleeResolution::Unavailable
            }
            _ => candidate,
        }
    };
    let mut results: List<VerifiedOsrLoop> = List::new();
    let Some(fact) = facts.get(func_id) else {
        return results;
    };
    let Some(desc) = module.get_function(func_id) else {
        return results;
    };
    if !permits_native_body(module, desc)
        || desc.register_count == 0
        || desc.register_count > MAX_JIT_REGISTERS
        || desc.bytecode_length == 0
    {
        return results;
    }
    // A cache request consumed the matching LoopCandidate after checking
    // the Arc identity. External and portable requests carry no such proof.
    if route != LoopRoute::Image && fact.verify_binding(module, desc).is_err() {
        return results;
    }
    let start_off = desc.bytecode_offset as usize;
    let Some(end_off) = start_off.checked_add(desc.bytecode_length as usize) else {
        return results;
    };
    let Some(body) = module.bytecode.get(start_off..end_off) else {
        return results;
    };

    // Decode the entire function linearly to validate every jump boundary.
    let mut decoded: List<(u32, u32, Instruction)> = List::new();
    // A reference may reach a slot indirectly through a later Deref or a
    // call. Until the last alias can be proved dead, a direct-use analysis
    // alone cannot discard the value, even after copying the reference.
    let mut offset = 0usize;
    while offset < body.len() {
        if decoded.len() >= MAX_JIT_INSTRUCTIONS {
            trace_scan!(note(None, "scan_instruction_limit", Some(offset as u32)));
            return results;
        }
        let pc = offset as u32;
        let Ok(instr) = decode_instruction(body, &mut offset) else {
            trace_scan!(note(None, "scan_decode", Some(pc)));
            return results;
        };
        let next_pc = offset as u32;
        decoded.push((pc, next_pc, instr));
    }
    let total_instrs = decoded.len();
    if total_instrs == 0 {
        return results;
    }

    // A linear reference proof or a skipped gap must exclude every
    // interior entry, including switch cases and recovery edges. Use
    // the wire relocation inventory in place without cloning case lists.
    let mut is_cfg_target = vec![false; total_instrs];
    let mut complete_targets = true;
    // Normal flow has one optional branch per instruction. Switch arms,
    // handlers and recovery offsets forbid interior entry as well, but
    // must not become extra normal successors in the liveness solver.
    let mut full_targets = List::from_elem(None, total_instrs);
    for (source, (_, next_pc, instr)) in decoded.iter().enumerate() {
        let ordinary = branch_target(instr, *next_pc).is_some();
        crate::bytecode::visit_control_offsets(instr, |offset| {
            let target = i64::from(*next_pc) + i64::from(offset);
            if let Some(idx) = FullIndex::resolve(&decoded, target) {
                is_cfg_target[idx.get()] = true;
                if ordinary {
                    full_targets[source] = Some(idx);
                }
            } else {
                complete_targets = false;
            }
        });
    }
    if !complete_targets {
        is_cfg_target.fill(true);
    }
    let reg_limit = desc.register_count;
    // Pre-compute whole-function liveness once for native OSR (`!allow_returns`,
    // where `decoded` is never rewritten by portable gap trimming) so we can
    // prove non-escaping `Ref -> ChkRef -> Deref` triples and `MapInsert`
    // `RefLocal` temporaries dead before building `address_taken`.
    let mut early_fn_live: Option<List<RegisterSet>> = None;
    let mut sites = Sites::new(total_instrs);
    if !allow_returns {
        let live = compute_scoped_function_liveness(
            &decoded,
            &full_targets,
            usize::from(desc.register_count),
        );
        for idx in 0..total_instrs {
            if idx + 3 < total_instrs
                && !is_cfg_target[idx + 1]
                && !is_cfg_target[idx + 2]
                && !is_cfg_target[idx + 3]
                && let Instruction::Ref { dst: r_ref, src: r_val } = decoded[idx].2
                && let Instruction::ChkRef { ref_reg: chk_r } = decoded[idx + 1].2
                && let Instruction::Deref { dst: r_out, ref_reg: deref_r } = decoded[idx + 2].2
                && let Instruction::CloneTyped {
                    dst: c_dst,
                    src: c_src,
                    type_ref: TypeRef::Concrete(TypeId::TEXT),
                } = decoded[idx + 3].2
                && chk_r == r_ref
                && deref_r == r_ref
                && c_src == r_out
                && c_dst != r_out
                && r_ref != r_val
                && r_ref.0 < reg_limit
                && r_val.0 < reg_limit
                && r_out.0 < reg_limit
                && c_dst.0 < reg_limit
                && !live
                    .get(idx + 3)
                    .is_some_and(|l| l.contains(usize::from(r_ref.0)))
                && !live
                    .get(idx + 4)
                    .is_some_and(|l| l.contains(usize::from(r_out.0)))
            {
                sites.record_borrow(idx, r_val);
            }
            if sites.at(idx) == Step::Plain
                && let Some(site) = classify_osr_direct_method(
                    module,
                    &decoded,
                    &is_cfg_target,
                    &live,
                    reg_limit,
                    idx,
                )
            {
                sites.record_method(site);
            }
            // Non-escaping `Ref { dst: r_tmp, src: r_owner } + [Mov { dst: r_arg, src: r_tmp }] + Call { dst, func_id, args: [r_arg] }`
            // where the callee takes 1 immutable borrowed reference (`&T`) and the
            // temporary reference register(s) die immediately after `Call` (Wave 5C-3C).
            if sites.at(idx) == Step::Plain
                && let Instruction::Ref {
                    dst: r_tmp,
                    src: r_owner,
                } = decoded[idx].2
                && r_owner.0 < reg_limit
                && r_tmp.0 < reg_limit
                && r_tmp != r_owner
            {
                let candidate = if idx + 2 < total_instrs
                    && !is_cfg_target[idx + 1]
                    && !is_cfg_target[idx + 2]
                    && sites.at(idx + 1) == Step::Plain
                    && sites.at(idx + 2) == Step::Plain
                    && let Instruction::Mov {
                        dst: r_arg,
                        src: mov_src,
                    } = decoded[idx + 1].2
                    && mov_src == r_tmp
                    && r_arg.0 < reg_limit
                    && r_arg != r_owner
                    && let Instruction::Call {
                        dst: call_dst,
                        func_id: callee_raw,
                        args,
                    } = decoded[idx + 2].2
                    && args.count == 1
                    && args.start == r_arg
                    && call_dst.0 < reg_limit
                {
                    Some((idx + 2, r_arg, call_dst, FunctionId(callee_raw)))
                } else if idx + 1 < total_instrs
                    && !is_cfg_target[idx + 1]
                    && sites.at(idx + 1) == Step::Plain
                    && let Instruction::Call {
                        dst: call_dst,
                        func_id: callee_raw,
                        args,
                    } = decoded[idx + 1].2
                    && args.count == 1
                    && args.start == r_tmp
                    && call_dst.0 < reg_limit
                {
                    Some((idx + 1, r_tmp, call_dst, FunctionId(callee_raw)))
                } else {
                    None
                };
                if let Some((call_idx, r_arg, call_dst, callee_id)) = candidate
                    && callee_id != func_id
                    && let Some(callee_desc) = module.get_function(callee_id)
                    && callee_desc.params.len() == 1
                    && let Some(callee_fact) = facts.get(callee_id)
                    && classify_view_param(module, callee_desc, 0, callee_fact, 0)
                        .is_some_and(|vp| !vp.writable)
                {
                    let live_after = live.get(call_idx + 1);
                    let tmp_dead = r_tmp == call_dst
                        || live_after.is_some_and(|l| !l.contains(usize::from(r_tmp.0)));
                    let arg_dead = r_arg == call_dst
                        || live_after.is_some_and(|l| !l.contains(usize::from(r_arg.0)));
                    if tmp_dead && arg_dead {
                        sites.record_ref_call(sites::OsrRefCallSite {
                            ref_idx: idx,
                            call_idx,
                            owner_reg: r_owner,
                            ref_pc: decoded[idx].0,
                        });
                    }
                }
            }
        }
        early_fn_live = Some(live);
    }

    let mut address_taken = RegisterSet::default();
    for (idx, &(_, _, ref instr)) in decoded.iter().enumerate() {
        match instr {
            Instruction::Ref { src, .. }
                if matches!(sites.at(idx), Step::Borrow | Step::RefCallBorrow(_)) =>
            {
                if src.0 >= desc.register_count {
                    return results;
                }
                // Straight-line non-escaping `Ref -> ChkRef -> Deref` or
                // `Ref + [Mov] + Call(&T)` whose reference register dies
                // immediately after consumption.
            }
            Instruction::Ref { src, .. }
            | Instruction::RefMut { src, .. }
            | Instruction::RefLocal { src, .. }
            | Instruction::RefObj { src, .. }
            | Instruction::RefChecked { src, .. }
            | Instruction::RefUnsafe { src, .. }
            | Instruction::CallContextMethod { receiver: src, .. } => {
                if src.0 >= desc.register_count {
                    return results;
                }
                address_taken.insert(usize::from(src.0));
            }
            // Shared and mutable method receivers can borrow a caller register
            // implicitly, EXCEPT when the receiver was straight-line produced by
            // a `Ref*` instruction in the same basic block (`borrow_method_receiver`
            // passes an existing CBGR reference through without exposing this slot)
            // OR when the call is a verified by-value direct method (`Maybe.unwrap` /
            // `Maybe.unwrap_or`, `Receiver::Value`), which consumes the receiver by
            // value even on Tier-0 fallback and never creates a register reference.
            Instruction::CallM { receiver: src, .. } => {
                if src.0 >= desc.register_count {
                    return results;
                }
                let by_value_direct = sites.call(idx).is_some_and(|s| {
                    use crate::interpreter::dispatch_table::handlers::map_probe::DirectMethodKind;
                    matches!(
                        s.entry.kind,
                        DirectMethodKind::MaybeUnwrapOr { .. }
                            | DirectMethodKind::MaybeUnwrap { .. }
                    ) || matches!(
                        s.entry.fusion,
                        super::runtime_bridge::DirectMethodFusion::MapGetUnwrapOr { .. }
                    )
                });
                if by_value_direct {
                    continue;
                }
                let mut already_ref = false;
                let mut k = idx;
                while k > 0 && !is_cfg_target[k] {
                    k -= 1;
                    match &decoded[k].2 {
                        Instruction::Nop
                        | Instruction::SetCallWitness { .. }
                        | Instruction::BindMethodReceiver { .. }
                        | Instruction::BindProtocolReceiver { .. } => continue,
                        Instruction::Ref { dst, .. }
                        | Instruction::RefMut { dst, .. }
                        | Instruction::RefLocal { dst, .. }
                        | Instruction::RefChecked { dst, .. }
                        | Instruction::RefUnsafe { dst, .. }
                            if *dst == *src =>
                        {
                            already_ref = true;
                            break;
                        }
                        _ => break,
                    }
                }
                if !already_ref {
                    address_taken.insert(usize::from(src.0));
                }
            }
            _ => {}
        }
    }

    // Resolve all branch targets across the function and collect ONLY backward
    // edges whose own span [target_idx..=idx] has a pure loop header and passes
    // the OSR opcode whitelist. Filtering before merging prevents unrelated
    // backward jumps (e.g. TryBegin unwind prologues or ListPush repeat loops)
    // from swallowing genuine pure numeric loops.
    let is_osr_op_allowed = |instr: &Instruction| -> bool {
        let reg_ok = |r: Reg| r.0 < reg_limit;
        match instr {
            Instruction::Nop => true,
            Instruction::Mov { dst, src } => reg_ok(*dst) && reg_ok(*src),
            Instruction::LoadF { dst, value } => reg_ok(*dst) && exact_float_literal(*value),
            Instruction::LoadI { dst, .. }
            | Instruction::LoadSmallI { dst, .. }
            | Instruction::LoadTrue { dst }
            | Instruction::LoadFalse { dst }
            | Instruction::LoadUnit { dst } => reg_ok(*dst),
            Instruction::LoadK { dst, const_id } => {
                reg_ok(*dst)
                    && match module.constants.get(*const_id as usize) {
                        Some(Constant::Int(_)) => true,
                        Some(Constant::Float(v)) => exact_float_literal(*v),
                        Some(Constant::String(sid)) if !allow_returns => {
                            module.get_string(*sid).is_some()
                        }
                        _ => false,
                    }
            }
            Instruction::DropTyped { src, type_ref } => {
                // The native scalar drop does not revoke a CBGR slot.
                // Native Text / Maybe<Scalar> / LocalOwned array / OwnedRecord
                // drops delegate through `JitRuntimeBridge`.
                reg_ok(*src)
                    && !address_taken.contains(usize::from(src.0))
                    && (is_trivial_scalar_type_ref(type_ref)
                        || (!allow_returns
                            && (matches!(type_ref, TypeRef::Concrete(id) if *id == TypeId::TEXT)
                                || super::backend::is_maybe_scalar_drop_type(module, type_ref)
                                    .is_some()
                                || super::backend::runtime_scalar_array_type(type_ref).is_some()
                                || super::backend::is_concrete_owned_record_type(module, type_ref)
                                    .is_some())))
            }
            Instruction::NewList { dst, .. } if !allow_returns => reg_ok(*dst),
            Instruction::ListPush { list, val } if !allow_returns => {
                reg_ok(*list) && reg_ok(*val)
            }
            Instruction::CloneTyped { dst, src, type_ref } => {
                reg_ok(*dst)
                    && reg_ok(*src)
                    && (is_trivial_scalar_type_ref(type_ref)
                        || (!allow_returns
                            && matches!(type_ref, TypeRef::Concrete(TypeId::TEXT))
                            && dst != src
                            && !address_taken.contains(usize::from(dst.0))
                            && !address_taken.contains(usize::from(src.0))))
            }
            Instruction::Not { dst, src }
            | Instruction::CvtIF { dst, src }
            | Instruction::CvtBI { dst, src }
            | Instruction::CvtToF { dst, src }
            | Instruction::CvtToI { dst, src }
            | Instruction::CvtFI { dst, src, .. }
            | Instruction::UnaryI { dst, src, .. } => reg_ok(*dst) && reg_ok(*src),
            Instruction::BinaryI { op, dst, a, b } => {
                matches!(
                    op,
                    BinaryIntOp::Add
                        | BinaryIntOp::Sub
                        | BinaryIntOp::Mul
                        | BinaryIntOp::Div
                        | BinaryIntOp::Mod
                ) && reg_ok(*dst)
                    && reg_ok(*a)
                    && reg_ok(*b)
            }
            Instruction::BinaryF { op, dst, a, b } => {
                matches!(
                    op,
                    BinaryFloatOp::Add
                        | BinaryFloatOp::Sub
                        | BinaryFloatOp::Mul
                        | BinaryFloatOp::Div
                ) && reg_ok(*dst)
                    && reg_ok(*a)
                    && reg_ok(*b)
            }
            Instruction::UnaryF { op, dst, src } => {
                matches!(op, UnaryFloatOp::Neg | UnaryFloatOp::Abs | UnaryFloatOp::Sqrt)
                    && reg_ok(*dst)
                    && reg_ok(*src)
            }
            Instruction::MathExtended { sub_op, operands } => {
                decode_pure_unary_math_f64(*sub_op, operands)
                    .is_some_and(|(_, dst, src)| reg_ok(dst) && reg_ok(src))
            }
            Instruction::MemExtended { sub_op, operands } => {
                module.header.version_minor >= crate::format::LIST_FILL_VERSION
                    && super::backend::decode_list_fill(*sub_op, operands).is_some_and(
                        |(list_r, val_r, count_r)| {
                            reg_ok(list_r) && reg_ok(val_r) && reg_ok(count_r)
                        },
                    )
            }
            Instruction::TextExtended { sub_op, operands } if !allow_returns => {
                super::backend::decode_runtime_text_op(*sub_op, operands).is_some_and(|op| {
                    let ver = module.header.version_minor;
                    match op {
                        super::backend::RuntimeTextOp::Trim { dst, text, mode } => {
                            ver >= crate::format::TEXT_SLICE_OPS_VERSION
                                && reg_ok(dst)
                                && reg_ok(text)
                                && reg_ok(mode)
                        }
                        super::backend::RuntimeTextOp::HasPrefix { dst, text, prefix } => {
                            ver >= crate::format::TEXT_SLICE_OPS_VERSION
                                && reg_ok(dst)
                                && reg_ok(text)
                                && reg_ok(prefix)
                        }
                        super::backend::RuntimeTextOp::HasSuffix { dst, text, suffix } => {
                            ver >= crate::format::TEXT_SLICE_OPS_VERSION
                                && reg_ok(dst)
                                && reg_ok(text)
                                && reg_ok(suffix)
                        }
                        super::backend::RuntimeTextOp::Eq { dst, lhs, rhs } => {
                            ver >= crate::format::TEXT_EQ_CMP_OPS_VERSION
                                && reg_ok(dst)
                                && reg_ok(lhs)
                                && reg_ok(rhs)
                        }
                        super::backend::RuntimeTextOp::IntToText { dst, src } => {
                            reg_ok(dst) && reg_ok(src)
                        }
                        super::backend::RuntimeTextOp::ByteLen { dst, text } => {
                            reg_ok(dst) && reg_ok(text)
                        }
                        super::backend::RuntimeTextOp::Split { .. } => false,
                    }
                })
            }
            Instruction::TryBegin { .. } | Instruction::TryEnd if !allow_returns => true,
            Instruction::Bitwise { dst, a, b, .. } => reg_ok(*dst) && reg_ok(*a) && reg_ok(*b),
            Instruction::CmpI { dst, a, b, .. } | Instruction::CmpF { dst, a, b, .. } => {
                reg_ok(*dst) && reg_ok(*a) && reg_ok(*b)
            }
            Instruction::Len { dst, arr, .. } => reg_ok(*dst) && reg_ok(*arr),
            Instruction::GetE { dst, arr, idx } => reg_ok(*dst) && reg_ok(*arr) && reg_ok(*idx),
            Instruction::SetE { arr, idx, value } => {
                reg_ok(*arr) && reg_ok(*idx) && reg_ok(*value)
            }
            Instruction::GetF { dst, obj, .. } => reg_ok(*dst) && reg_ok(*obj),
            Instruction::Call {
                dst,
                func_id: callee_raw,
                args,
            } => {
                let callee_id = FunctionId(*callee_raw);
                reg_ok(*dst)
                    && (0..u16::from(args.count))
                        .all(|k| reg_ok(Reg(args.start.0.saturating_add(k))))
                    && callee_id != func_id
                    && facts.get(callee_id).is_some_and(|cf| {
                        cf.param_reps.len() == usize::from(args.count)
                            && ((is_scalar_rep(cf.return_rep)
                                && ((cf.pure_no_alloc
                                    && cf.param_reps.iter().all(|&r| is_scalar_rep(r)))
                                    || (!allow_returns
                                        && cf
                                            .param_ownership
                                            .iter()
                                            .any(|&o| o == OwnershipFact::Borrowed)
                                        && cf.param_reps.iter().all(|&r| {
                                            is_scalar_rep(r)
                                                || matches!(
                                                    r,
                                                    ValueRep::TaggedValue | ValueRep::HeapObject(_)
                                                )
                                        }))))
                                || (!allow_returns
                                    && cf.return_rep == ValueRep::TaggedValue
                                    && cf.param_reps.as_slice() == [ValueRep::TaggedValue])
                                || (!allow_returns
                                    && args.count == 1
                                    && cf.param_ownership.as_slice() == [OwnershipFact::Borrowed]
                                    && module.get_function(callee_id).is_some_and(|cd| {
                                        super::backend::is_concrete_owned_record_type(
                                            module,
                                            &cd.return_type,
                                        )
                                        .is_some()
                                            || super::backend::runtime_scalar_array_type(
                                                &cd.return_type,
                                            )
                                            .is_some()
                                    })))
                    })
            }
            Instruction::Jmp { .. } => true,
            Instruction::JmpIf { cond, .. } | Instruction::JmpNot { cond, .. } => reg_ok(*cond),
            Instruction::JmpCmp { a, b, .. } => reg_ok(*a) && reg_ok(*b),
            _ => false,
        }
    };

    // A return has no fallthrough. Only discard the following gap when
    // the complete function has known control flow and no explicit edge
    // can enter it. Retain the original PCs and keep the all-visited
    // requirement for the remaining graph, including every side exit.
    let scalar_return = |op: &Instruction| {
        matches!(op, Instruction::Ret { value } if value.0 < reg_limit)
    };
    let returns = allow_returns
        && is_scalar_rep(fact.return_rep)
        && decoded
            .iter()
            .take(total_instrs - 1)
            .any(|(_, _, op)| scalar_return(op))
        && decoded.iter().all(|(_, _, op)| {
            scalar_return(op) || (!matches!(op, Instruction::Call { .. }) && is_osr_op_allowed(op))
        });
    if returns {
        if !complete_targets {
            return results;
        }
        let mut gap = false;
        let mut index = 0;
        decoded.retain(|(_, _, op)| {
            let keep = !gap || is_cfg_target[index];
            index += 1;
            if keep {
                gap = scalar_return(op);
            }
            keep
        });
        // Only a trimmed portable body has new instruction indices.
        if decoded.len() != total_instrs {
            full_targets.clear();
            for (_, next, op) in &decoded {
                let edge = if let Some(target) = branch_target(op, *next) {
                    let Some(to) = FullIndex::resolve(&decoded, target) else {
                        return results;
                    };
                    Some(to)
                } else {
                    None
                };
                full_targets.push(edge);
            }
        }
    }
    let total_instrs = decoded.len();
    let mut backedges: Vec<(usize, usize)> = Vec::new();
    let mut cold_deopt_backedges: Vec<(usize, usize)> = Vec::new();
    #[cfg(feature = "dispatch_samples")]
    let mut first_back_target = None;
    let is_osr_idx_allowed = |k: usize| {
        is_osr_op_allowed(&decoded[k].2) || sites.at(k) != Step::Plain
    };
    let mut span_allowed = osr_span_filter(|k| {
        let op = &decoded[k].2;
        is_osr_idx_allowed(k) || (returns && scalar_return(op))
    });
    for (idx, &(_, next_pc, ref instr)) in decoded.iter().enumerate() {
        if let Some(target_idx) = full_targets[idx].map(FullIndex::get) {
            #[cfg(feature = "dispatch_samples")]
            if target_idx <= idx {
                first_back_target.get_or_insert(decoded[target_idx].0);
            }
            if target_idx <= idx
                && (matches!(
                    decoded[target_idx].2,
                    Instruction::CmpI { .. } | Instruction::CmpF { .. } | Instruction::JmpCmp { .. }
                ) || (!allow_returns && matches!(decoded[target_idx].2, Instruction::Len { .. })))
            {
                if span_allowed(target_idx, idx) {
                    backedges.push((target_idx, idx));
                } else if idx - target_idx < MAX_JIT_INSTRUCTIONS {
                    cold_deopt_backedges.push((target_idx, idx));
                }
            }
        } else if !complete_targets && branch_target(instr, next_pc).is_some() {
            trace_scan!(note(None, "scan_invalid_target", Some(decoded[idx].0)));
            chains = None;
        }
    }

    #[cfg(feature = "dispatch_samples")]
    if backedges.is_empty() && cold_deopt_backedges.is_empty() {
        let why = if first_back_target.is_some() {
            "scan_no_header"
        } else {
            "scan_no_backedge"
        };
        trace_scan!(note(None, why, first_back_target));
    }

    // Merge overlapping/nested pure loop intervals into disjoint outermost ranges.
    backedges.sort_unstable_by_key(|&(s, e)| (s, e));
    let mut intervals: Vec<(usize, usize)> = Vec::new();
    for (s, e) in backedges {
        if let Some(last) = intervals.last_mut()
            && s <= last.1
        {
            last.1 = last.1.max(e);
        } else {
            intervals.push((s, e));
        }
    }

    // Also admit disjoint loops whose hot path from header to backedge uses only
    // OSR-allowed ops while cold branches (e.g. assertion/print failures) exit to
    // Tier-0 via recoverable deopt barriers. Never overlap or swallow pure intervals.
    // Concat also accepts arbitrary display values. Keep every prior hot
    // interval and side exit. Only attempt a text-only bridge if no path
    // reached the backedge without crossing such an operation.
    let mut concat_spans = List::new();
    if !cold_deopt_backedges.is_empty() {
        // Prefer innermost spans first so an outer loop with cold branches cannot
        // swallow a smaller pure-hot-path inner loop.
        cold_deopt_backedges.sort_unstable_by_key(|&(s, e)| (e - s, s));
        let mut vis_buf: Vec<bool> = Vec::new();
        let mut dfs: Vec<usize> = Vec::new();
        // Cold candidates are bounded by MAX_JIT_INSTRUCTIONS. Test the
        // candidate window once instead of rescanning every prior loop for
        // every backedge. Accepted spans are disjoint and marked only once.
        let mut covered = List::from_elem(false, total_instrs);
        for &(s, e) in &intervals {
            covered.as_mut_slice()[s..=e].fill(true);
        }
        for (s, e) in cold_deopt_backedges {
            // Permit a native OSR outer loop `(s, e)` that strictly encloses
            // already-admitted inner loops (each keeps its own `entry_pc` in
            // `OsrGroup`), while rejecting duplicates, enclosed sub-loops, and
            // partial overlaps.
            let conflicts = if allow_returns {
                covered.as_slice()[s..=e].contains(&true)
            } else {
                intervals.iter().any(|&(is, ie)| {
                    is == s
                        || (is <= s && e <= ie)
                        || (is < s && ie >= s && ie < e)
                        || (is > s && is <= e && ie > e)
                })
            };
            if conflicts {
                continue;
            }
            let len = e - s + 1;
            vis_buf.clear();
            vis_buf.resize(len, false);
            dfs.clear();
            vis_buf[0] = true;
            dfs.push(0);
            let mut saw_concat = false;
            let mut reaches_backedge = false;
            #[cfg(feature = "dispatch_samples")]
            let mut barrier = None;
            while let Some(rel) = dfs.pop() {
                let full_k = s + rel;
                let op = &decoded[full_k].2;
                if !is_osr_idx_allowed(full_k) {
                    // Keep only visited exits, independent of DFS arm order.
                    #[cfg(feature = "dispatch_samples")]
                    {
                        let pc = decoded[full_k].0;
                        barrier = Some(barrier.map_or(pc, |old: u32| pc.min(old)));
                    }
                    saw_concat |= matches!(op, Instruction::Concat { .. });
                    continue;
                }
                if full_k == e {
                    reaches_backedge = true;
                    break;
                }
                if !matches!(op, Instruction::Jmp { .. } | Instruction::Ret { .. })
                    && rel + 1 < len
                    && !vis_buf[rel + 1]
                {
                    vis_buf[rel + 1] = true;
                    dfs.push(rel + 1);
                }
                if let Some(tgt) = full_targets[full_k].map(FullIndex::get)
                    && tgt >= s
                    && tgt <= e
                {
                    let tgt_rel = tgt - s;
                    if !vis_buf[tgt_rel] {
                        vis_buf[tgt_rel] = true;
                        dfs.push(tgt_rel);
                    }
                }
            }
            // A Concat barrier can still qualify on the closed-span pass.
            // Report that decision only once the retry has been resolved.
            #[cfg(feature = "dispatch_samples")]
            if !reaches_backedge && (!saw_concat || allow_returns) {
                let why = if barrier.is_some() {
                    "scan_unsupported_instruction"
                } else {
                    "scan_unreachable_backedge"
                };
                trace_scan!(note(Some(decoded[s].0), why, barrier));
            }
            if reaches_backedge {
                covered.as_mut_slice()[s..=e].fill(true);
                intervals.push((s, e));
            } else if saw_concat && !allow_returns {
                concat_spans.push((s, e));
            }
        }
        // Give all ordinary intervals priority, even an enclosing one
        // discovered later. Reject partial routes through other barriers.
        concat_spans.retain(|&(s, e)| {
            if covered.as_slice()[s..=e].contains(&true) {
                return false;
            }
            for (_pc, _, op) in &decoded.as_slice()[s..=e] {
                let allowed = match op {
                    Instruction::Concat { dst, a, b } => {
                        dst.0 < reg_limit && a.0 < reg_limit && b.0 < reg_limit
                            && dst != a && dst != b
                            && !address_taken.contains(usize::from(dst.0))
                    }
                    _ => is_osr_op_allowed(op),
                };
                if !allowed {
                    trace_scan!(note(Some(decoded[s].0), "scan_unsupported_instruction", Some(*_pc)));
                    return false;
                }
            }
            covered.as_mut_slice()[s..=e].fill(true);
            intervals.push((s, e));
            true
        });
        concat_spans.sort_unstable();
        intervals.sort_unstable_by_key(|&(s, e)| (s, e));
    }

    if intervals.is_empty() {
        return results;
    }

    // For a contiguous loop, all incoming branches to a PC originate
    // inside the loop iff the first and last sources do. Index them once
    // so each disjoint pass only visits its own instructions.
    let mut incoming = List::from_elem((total_instrs, 0usize), total_instrs);
    for (source, target) in full_targets.iter().enumerate() {
        if let Some(target) = target.map(FullIndex::get) {
            let (first, last) = &mut incoming[target];
            *first = (*first).min(source);
            *last = source;
        }
    }

    let fn_live = early_fn_live.unwrap_or_else(|| {
        compute_scoped_function_liveness(
            &decoded,
            &full_targets,
            usize::from(desc.register_count),
        )
    });

    let n_regs = usize::from(desc.register_count);

    let mut local_origins = None;
    let mut calls = CallDescriptors::default();
    let mut ranges = intervals.into_iter();
    let mut joining = false;
    let mut guarded = Map::new();
    'interval: loop {
        trace_scan!(finish(false));
        let range = ranges.next();
        let range = if range.is_none()
            && !joining
            && chains.is_some()
            && results.len() > 1
        {
            // A single second pass over disjoint spans. Never join joined graphs.
            joining = true;
            ranges = osr_chain_spans(
                &results, &decoded, &is_osr_op_allowed, &address_taken,
                &mut guarded,
            ).into_iter();
            ranges.next()
        } else {
            range
        };
        let Some((start_idx, end_idx)) = range else { break };
        #[cfg(feature = "dispatch_samples")]
        if !joining {
            trace_scan!(begin(decoded[start_idx].0));
        }
        // Header must be a comparison/loop-guard opcode (or `Len` for native OSR)
        // matching our O(1) OSR hook.
        if !(matches!(
            decoded[start_idx].2,
            Instruction::CmpI { .. } | Instruction::CmpF { .. } | Instruction::JmpCmp { .. }
        ) || (!allow_returns && matches!(decoded[start_idx].2, Instruction::Len { .. })))
        {
            continue 'interval;
        }
        // Single-entry check: no instruction outside [start_idx..=end_idx] may
        // branch into an interior instruction (start_idx + 1 ..= end_idx).
        if incoming.as_slice()[start_idx + 1..=end_idx]
            .iter()
            .any(|&(first, last)| first < start_idx || last > end_idx)
        {
            trace_scan!(stage("scan_external_entry", None));
            continue 'interval;
        }

        // One head lookup seeds the call cursor and the final prefix checks.
        let join_head = if joining {
            let Ok(head) = results.binary_search_by_key(&decoded[start_idx].0, |l| l.entry_pc)
            else {
                continue 'interval;
            };
            Some(head)
        } else {
            None
        };

        let guarded_span = guarded.get(&start_idx).copied();
        let mut call_owner = join_head;
        let body_len = end_idx - start_idx + 1;
        // Pass 1: check every instruction in [start_idx..=end_idx] against the
        // pure scalar + array/record-view + pure-callee OSR whitelist. Any
        // non-header unsupported op (e.g. cold assertion/print/format branch)
        // becomes a recoverable `deopt_to_tier0` exit barrier; loops whose
        // backedge cannot be reached without hitting a deopt are rejected.
        let closed_concat = !joining && concat_spans.as_slice().binary_search(&(start_idx, end_idx)).is_ok();
        let mut loop_consts: Vec<Option<i64>> = vec![None; body_len];
        // Sorted by the original instruction index, including calls that
        // may turn out to be unreachable behind a cold exit.
        let mut loop_native_callees: List<(usize, Shared<VerifiedNativeCall>)> = List::new();
        let mut loop_inline_leaves: List<(usize, Shared<InlineLeafBody>)> = List::new();
        let mut loop_deopt: Vec<bool> = vec![false; body_len];
        let mut has_cold_deopt = false;
        let mut has_callee_views = false;
        #[cfg(feature = "dispatch_samples")]
        let mut first_unresolved = None;
        let mut loop_has_runtime_ops = false;
        let mut written_mask: Vec<bool> = vec![false; n_regs];
        let mut exit_pcs: List<u32> = List::new();
        let mut exit_pc_to_slot: Map<u32, usize> = Map::new();

        for rel in 0..body_len {
            let full_idx = start_idx + rel;
            let (_, _, ref instr) = decoded[full_idx];
            if let (Some(span), Some(head)) = (guarded_span, join_head)
                && span.barrier(full_idx, start_idx, &results[head])
            {
                loop_deopt[rel] = true;
                has_cold_deopt = true;
                continue;
            }
            // Cold paths must use the same admission rules as span discovery.
            // A bypass around a faulting literal or an addressed DropTyped
            // makes the loop eligible, but the operation still belongs to Tier 0.
            let valid = match instr {
                Instruction::Ret { .. } => returns && scalar_return(instr),
                Instruction::Concat { .. } => closed_concat,
                Instruction::Ref { .. } if sites.at(full_idx) == Step::Borrow => {
                    full_idx + 2 <= end_idx
                }
                Instruction::ChkRef { .. }
                    if sites.at(full_idx) == Step::Check =>
                {
                    full_idx >= start_idx + 1 && full_idx + 1 <= end_idx
                }
                Instruction::Deref { .. }
                    if matches!(sites.at(full_idx), Step::Deref(_)) =>
                {
                    full_idx >= start_idx + 2
                }
                _ if !allow_returns
                    && !joining
                    && !closed_concat
                    && sites.at(full_idx).is_method() =>
                {
                    sites.method(full_idx).is_some_and(|site| {
                        site.resume_idx >= start_idx && site.end_idx <= end_idx
                    })
                }
                Instruction::Ref { .. } | Instruction::Mov { .. }
                    if !allow_returns
                        && !joining
                        && !closed_concat
                        && matches!(
                            sites.at(full_idx),
                            Step::RefCallBorrow(_) | Step::RefCallMov(_)
                        ) =>
                {
                    sites.ref_call_site(full_idx).is_some_and(|site| {
                        site.ref_idx >= start_idx && site.call_idx <= end_idx
                    })
                }
                _ if !is_osr_op_allowed(instr) => false,
                Instruction::LoadK { const_id, .. } => match module.constants.get(*const_id as usize) {
                    Some(Constant::Int(v)) => {
                        loop_consts[rel] = Some(*v);
                        true
                    }
                    Some(Constant::Float(v)) => {
                        loop_consts[rel] = Some(v.to_bits() as i64);
                        true
                    }
                    Some(Constant::String(sid)) if !allow_returns => {
                        if let Some(s) = module.get_string(*sid) {
                            loop_consts[rel] = crate::value::Value::from_small_string(s)
                                .map(|small| small.to_bits() as i64);
                            true
                        } else {
                            false
                        }
                    }
                    _ => false,
                },
                Instruction::TryBegin { handler_offset } if !allow_returns => {
                    let next_pc = decoded[full_idx].1;
                    let target = i64::from(next_pc) + i64::from(*handler_offset);
                    FullIndex::resolve(&decoded, target).is_some()
                }
                Instruction::Call { func_id: callee_raw, args, .. } => {
                    let callee_id = FunctionId(*callee_raw);
                    let Some(cf) = facts.get(callee_id) else {
                        continue 'interval;
                    };
                    if let Some(owner) = call_owner.as_mut() {
                        // The original loops are sorted and disjoint. Advance
                        // past call-free loops as the call PCs increase.
                        let pc = decoded[full_idx].0;
                        while results.get(*owner + 1).is_some_and(|l| l.entry_pc <= pc) {
                            *owner += 1;
                        }
                        let region = &results[*owner].region;
                        let Some(site) = region
                            .pc_to_index
                            .get(&pc)
                            .and_then(|&idx| region.instructions.get(idx))
                        else {
                            continue 'interval;
                        };
                        if let Some(leaf) = site.inline_leaf.as_ref() {
                            if site.pc != pc
                                || site.next_pc != decoded[full_idx].1
                                || &site.instr != instr
                                || site.deopt_to_tier0
                                || !cf.pure_no_alloc
                            {
                                continue 'interval;
                            }
                            loop_inline_leaves.push((rel, leaf.clone()));
                            continue;
                        }
                        let Some(link) = site.native_callee.as_ref() else {
                            continue 'interval;
                        };
                        if site.pc != pc
                            || site.next_pc != decoded[full_idx].1
                            || &site.instr != instr
                            || site.deopt_to_tier0
                            || link.callee_view_count != 0
                            || link.callee_has_backedge
                            || !cf.pure_no_alloc
                        {
                            continue 'interval;
                        }
                        loop_native_callees.push((rel, link.clone()));
                        continue;
                    }
                    match safe_resolve(callee_id) {
                        CalleeResolution::ConstGetter { bits, .. }
                            if args.count == 0 && cf.pure_no_alloc =>
                        {
                            loop_consts[rel] = Some(bits);
                            true
                        }
                        CalleeResolution::InlineLeaf(leaf)
                            if cf.pure_no_alloc
                                && leaf.param_reps.len() == usize::from(args.count)
                                && usize::from(desc.register_count)
                                    + usize::from(leaf.register_count)
                                    <= usize::from(MAX_JIT_REGISTERS) =>
                        {
                            loop_inline_leaves.push((rel, leaf));
                            true
                        }
                        CalleeResolution::Native(nc)
                            if (nc.callee_view_count == 0
                                && !nc.callee_is_bridged_tagged
                                && !nc.callee_is_bridged_ref_owner
                                && cf.pure_no_alloc)
                                || (!allow_returns
                                    && !joining
                                    && nc.callee_is_bridged_tagged
                                    && args.count == 1)
                                || (!allow_returns
                                    && !joining
                                    && nc.callee_is_bridged_ref_owner
                                    && args.count == 1)
                                || (!allow_returns
                                    && !nc.callee_is_bridged_tagged
                                    && !nc.callee_is_bridged_ref_owner
                                    && nc.callee_view_count > 0
                                    && usize::from(nc.callee_view_count) <= MAX_JIT_VIEWS) =>
                        {
                            has_callee_views |= nc.callee_view_count != 0;
                            loop_native_callees.push((rel, calls.retain(callee_id, nc)));
                            true
                        }
                        _ => false,
                    }
                }
                _ => true,
            };
            if !valid {
                // Only native OSR implements arbitrary cold side exits. The
                // portable graph requires closed control flow and may hand
                // off an interior return only after the whole-function
                // check above ruled out alternate entries into its gap.
                if closed_concat || joining || rel == 0 || allow_returns {
                    trace_scan!(stage("scan_unsupported_instruction", Some(decoded[full_idx].0)));
                    continue 'interval;
                }
                loop_deopt[rel] = true;
                has_cold_deopt = true;
                loop_consts[rel] = None;
            } else if returns && scalar_return(instr) {
                loop_deopt[rel] = true;
            }
        }

        let needs_runtime = |instr: &Instruction, rel: usize| {
            let full_idx = start_idx + rel;
            matches!(instr, Instruction::MemExtended { sub_op, operands }
                if super::backend::decode_list_fill(*sub_op, operands).is_some())
                || matches!(instr, Instruction::Concat { .. })
                || matches!(instr, Instruction::TextExtended { sub_op, operands }
                    if super::backend::decode_runtime_text_op(*sub_op, operands).is_some())
                || matches!(instr, Instruction::LoadK { .. } if loop_consts[rel].is_none())
                || matches!(instr,
                    Instruction::DropTyped { type_ref: TypeRef::Concrete(TypeId::TEXT), .. }
                    | Instruction::CloneTyped { type_ref: TypeRef::Concrete(TypeId::TEXT), .. })
                || matches!(instr, Instruction::DropTyped { type_ref, .. }
                    if super::backend::is_maybe_scalar_drop_type(module, type_ref).is_some()
                        || super::backend::runtime_scalar_array_type(type_ref).is_some()
                        || super::backend::is_concrete_owned_record_type(module, type_ref).is_some())
                || matches!(instr, Instruction::NewList { .. } | Instruction::ListPush { .. })
                || sites.at(full_idx).is_method()
                || sites.at(full_idx).is_ref_call()
                || (matches!(instr, Instruction::Call { .. })
                    && loop_native_callees
                        .binary_search_by_key(&rel, |&(site, _)| site)
                        .ok()
                        .is_some_and(|i| {
                            loop_native_callees[i].1.callee_is_bridged_tagged
                                || loop_native_callees[i].1.callee_is_bridged_ref_owner
                        }))
                || matches!(instr, Instruction::TryBegin { .. } | Instruction::TryEnd)
        };

        // On a straight-line path ending in a mandatory side exit, let the
        // interpreter take over before the first runtime operation. Otherwise
        // an unused diagnostic arm can require a bridge (and reject a live
        // borrow) on every iteration of an entirely numeric hot path.
        // Keep each original exit for branches into the suffix. Build live
        // sets, charges and resume rows from the revised edges below.
        #[cfg(feature = "dispatch_samples")]
        let mut deferred = List::new();
        if has_cold_deopt {
            let mut must_exit = false;
            for rel in (1..body_len).rev() {
                let (_, next_pc, ref instr) = decoded[start_idx + rel];
                if loop_deopt[rel] {
                    must_exit = true;
                } else if must_exit {
                    if branch_target(instr, next_pc).is_some()
                        || matches!(instr, Instruction::Ret { .. } | Instruction::TryBegin { .. } | Instruction::TryEnd)
                    {
                        must_exit = false;
                    } else if needs_runtime(instr, rel) {
                        loop_deopt[rel] = true;
                        #[cfg(feature = "dispatch_samples")]
                        if scan.is_some() && !joining {
                            deferred.push(rel);
                        }
                    }
                }
            }
        }
        has_cold_deopt |= sites.demote(start_idx, &mut loop_deopt);

        let graph = LoopGraph {
            start: start_idx,
            body: &decoded.as_slice()[start_idx..=end_idx],
            targets: &full_targets.as_slice()[start_idx..=end_idx],
            deopt: &loop_deopt,
        };

        // Determine instructions reachable from header 0 without crossing a deopt barrier.
        let mut reachable_from_header = vec![false; body_len];
        reachable_from_header[0] = true;
        let mut r_wl = vec![0usize];
        while let Some(rel) = r_wl.pop() {
            for &s in graph.successors(rel).iter().flatten() {
                if !reachable_from_header[s] {
                    reachable_from_header[s] = true;
                    r_wl.push(s);
                }
            }
        }

        // Collect clean exit PCs, written registers, and verify at least one live backedge
        // exists on the reachable native hot path.
        let end_falls_through = reachable_from_header[body_len - 1]
            && !loop_deopt[body_len - 1]
            && !matches!(decoded[end_idx].2, Instruction::Jmp { .. });
        if end_falls_through {
            let fall_pc = decoded[end_idx].1;
            if decoded.get(end_idx + 1).is_none_or(|row| row.0 != fall_pc) {
                continue 'interval;
            }
            exit_pc_to_slot.insert(fall_pc, 0);
            exit_pcs.push(fall_pc);
        }
        let mut active_rows = 0;
        let mut live_backedge_found = false;
        let mut has_cold_stubs = has_cold_deopt;
        for rel in 0..body_len {
            if !reachable_from_header[rel] {
                if !has_cold_deopt {
                    // A jump can skip a closed, untargeted gap even when
                    // every opcode is supported. Never lower the skipped
                    // operations or let them introduce an external exit.
                    let idx = start_idx + rel;
                    let (_, next, ref op) = decoded[idx];
                    if allow_returns || joining || closed_concat || is_cfg_target[idx]
                        || idx == end_idx
                        || (branch_target(op, next).is_some()
                            && !full_targets[idx].is_some_and(|t| (start_idx..=end_idx).contains(&t.get())))
                    {
                        continue 'interval;
                    }
                    has_cold_stubs = true;
                }
                continue;
            }
            if loop_deopt[rel] {
                // Consider only reachable call exits, in bytecode order.
                // A dead call before a reachable barrier must not win.
                #[cfg(feature = "dispatch_samples")]
                if matches!(decoded[start_idx + rel].2, Instruction::Call { .. }) {
                    first_unresolved.get_or_insert(rel);
                }
                continue;
            }
            let full_idx = start_idx + rel;
            let (pc, next_pc, ref instr) = decoded[full_idx];
            active_rows += 1;
            loop_has_runtime_ops |= needs_runtime(instr, rel);
            if !matches!(
                sites.at(full_idx),
                Step::FusedSetup(_)
                    | Step::FusedTail(_)
                    | Step::RefCallBorrow(_)
                    | Step::RefCallMov(_)
            ) {
                if let Some(d) = osr_instr_def(instr) {
                    written_mask[usize::from(d.0)] = true;
                }
                if let Some(site) = sites.call(full_idx)
                    && let super::runtime_bridge::DirectMethodFusion::MapGetUnwrapOr {
                        maybe_reg,
                        ..
                    } = site.entry.fusion
                {
                    written_mask[usize::from(maybe_reg)] = true;
                }
            }
            if branch_target(instr, next_pc).is_some() {
                let Some(target_full) = full_targets[full_idx].map(FullIndex::get) else {
                    continue 'interval;
                };
                let target_pc = decoded[target_full].0;
                if target_full < start_idx || target_full > end_idx {
                    if !exit_pc_to_slot.contains_key(&target_pc) {
                        let slot = exit_pcs.len();
                        exit_pc_to_slot.insert(target_pc, slot);
                        exit_pcs.push(target_pc);
                    }
                } else if target_pc <= pc {
                    live_backedge_found = true;
                }
            }
        }
        if exit_pcs.is_empty() || !live_backedge_found {
            #[cfg(feature = "dispatch_samples")]
            if !live_backedge_found {
                if let Some(rel) = first_unresolved {
                    trace_scan!(stage("scan_unresolved_call", Some(decoded[start_idx + rel].0)));
                } else {
                    trace_scan!(stage("scan_no_live_backedge", None));
                }
            } else {
                trace_scan!(stage("scan_no_exit", None));
            }
            continue 'interval;
        }

        trace_scan!(stage("scan_live_inputs", None));
        let header_live = loop_header_liveness(&graph, &reachable_from_header, n_regs);

        // Stage 1: infer the entry kind for each live header register by
        // tracing its first-use instructions (stopping whenever redefined).
        let mut entry_kinds: Vec<Option<OsrEntryKind>> = vec![None; n_regs];
        // Seed known borrowed array/list function parameters so loops that only
        // read/copy elements via `GetE -> CloneTyped -> SetE` (with no scalar
        // arithmetic on the element) still determine the exact `ArrayElemKind`.
        for p in 0..desc.params.len().min(n_regs) {
            if !header_live.contains(p) {
                continue;
            }
            if let Some(vp) = classify_view_param(module, desc, p, fact, 0) {
                match vp.kind {
                    ViewKind::List { elem }
                    | ViewKind::FixedArray { elem, .. }
                    | ViewKind::DynamicArray { elem } => {
                        entry_kinds[p] = Some(OsrEntryKind::Array {
                            elem: Some(elem),
                            writable: false,
                        });
                    }
                    ViewKind::Record {
                        type_id,
                        field_count,
                    } => {
                        entry_kinds[p] = Some(OsrEntryKind::Record {
                            type_id,
                            field_count,
                            writable: vp.writable,
                        });
                    }
                    ViewKind::RecordFieldArray { .. } | ViewKind::LocalOwned { .. } => {}
                }
            }
        }
        let mut uses = UseWalk::new(&graph, n_regs);
        for r in 0..n_regs {
            if !header_live.contains(r) {
                continue;
            }
            uses.reset();
            uses.push(0, r);
            while let Some((rel, reg)) = uses.pop() {
                let instr = &decoded[start_idx + rel].2;
                if matches!(
                    sites.at(start_idx + rel),
                    Step::FusedSetup(_)
                        | Step::FusedTail(_)
                        | Step::RefCallBorrow(_)
                        | Step::RefCallMov(_)
                ) {
                    uses.follow(rel, reg);
                    continue;
                }
                let mut req: Option<OsrEntryKind> = None;
                match instr {
                    Instruction::BinaryI { a, b, .. }
                    | Instruction::CmpI { a, b, .. }
                    | Instruction::JmpCmp { a, b, .. } => {
                        if usize::from(a.0) == reg || usize::from(b.0) == reg {
                            req = Some(OsrEntryKind::Int);
                        }
                    }
                    Instruction::UnaryI { src, .. } | Instruction::CvtIF { src, .. } => {
                        if usize::from(src.0) == reg {
                            req = Some(OsrEntryKind::Int);
                        }
                    }
                    Instruction::Bitwise { op, a, b, .. } => {
                        if usize::from(a.0) == reg
                            || (!matches!(op, BitwiseOp::Not) && usize::from(b.0) == reg)
                        {
                            req = Some(OsrEntryKind::Int);
                        }
                    }
                    Instruction::BinaryF { a, b, .. } | Instruction::CmpF { a, b, .. } => {
                        if usize::from(a.0) == reg || usize::from(b.0) == reg {
                            req = Some(OsrEntryKind::Float);
                        }
                    }
                    Instruction::UnaryF { src, .. } | Instruction::CvtFI { src, .. } => {
                        if usize::from(src.0) == reg {
                            req = Some(OsrEntryKind::Float);
                        }
                    }
                    Instruction::MathExtended { sub_op, operands } => {
                        if let Some((_, _, src)) = decode_pure_unary_math_f64(*sub_op, operands)
                            && usize::from(src.0) == reg
                        {
                            req = Some(OsrEntryKind::Float);
                        }
                    }
                    Instruction::Call {
                        func_id: callee_raw,
                        args,
                        ..
                    } => {
                        if let Some(cf) = facts.get(FunctionId(*callee_raw)) {
                            for k in 0..u16::from(args.count) {
                                if usize::from(args.start.0.saturating_add(k)) != reg {
                                    continue;
                                }
                                let nc_opt = if has_callee_views {
                                    loop_native_callees
                                        .binary_search_by_key(&rel, |&(site, _)| site)
                                        .ok()
                                        .map(|i| &*loop_native_callees[i].1)
                                } else {
                                    None
                                };
                                if let Some(nc) = nc_opt
                                    && nc.callee_view_count > 0
                                    && let Some(cvp) = nc.callee_view_params
                                        [..usize::from(nc.callee_view_count)]
                                        .iter()
                                        .flatten()
                                        .find(|vp| {
                                            !matches!(vp.kind, ViewKind::RecordFieldArray { .. })
                                                && vp.param_idx == k
                                        })
                                        .copied()
                                {
                                    let view_ek = match cvp.kind {
                                        ViewKind::Record {
                                            type_id,
                                            field_count,
                                        } => Some(OsrEntryKind::Record {
                                            type_id,
                                            field_count,
                                            writable: false,
                                        }),
                                        ViewKind::List { elem }
                                        | ViewKind::FixedArray { elem, .. }
                                        | ViewKind::DynamicArray { elem } => {
                                            Some(OsrEntryKind::Array {
                                                elem: Some(elem),
                                                writable: false,
                                            })
                                        }
                                        ViewKind::RecordFieldArray { .. }
                                        | ViewKind::LocalOwned { .. } => None,
                                    };
                                    if let Some(ek) = view_ek
                                        && !osr_merge_entry_kind(&mut entry_kinds[r], ek)
                                    {
                                        continue 'interval;
                                    }
                                    continue;
                                }
                                if let Some(&rep) = cf.param_reps.get(usize::from(k)) {
                                    let ek_opt = if rep == ValueRep::TaggedValue
                                        && cf.return_rep == ValueRep::TaggedValue
                                        && cf.param_reps.len() == 1
                                    {
                                        Some(OsrEntryKind::TaggedValue)
                                    } else {
                                        rep_to_osr_entry_kind(rep)
                                    };
                                    if let Some(ek) = ek_opt
                                        && !osr_merge_entry_kind(&mut entry_kinds[r], ek)
                                    {
                                        continue 'interval;
                                    }
                                }
                            }
                        }
                    }
                    Instruction::Not { src, .. } | Instruction::CvtBI { src, .. } => {
                        if usize::from(src.0) == reg {
                            req = Some(OsrEntryKind::Bool);
                        }
                    }
                    Instruction::JmpIf { cond, .. } | Instruction::JmpNot { cond, .. } => {
                        if usize::from(cond.0) == reg {
                            req = Some(OsrEntryKind::Bool);
                        }
                    }
                    Instruction::Len { arr, .. } => {
                        if usize::from(arr.0) == reg {
                            req = Some(OsrEntryKind::Array {
                                elem: None,
                                writable: false,
                            });
                        }
                    }
                    Instruction::GetE { arr, idx, .. } => {
                        if usize::from(arr.0) == reg {
                            req = Some(OsrEntryKind::Array {
                                elem: None,
                                writable: false,
                            });
                        }
                        if usize::from(idx.0) == reg
                            && !osr_merge_entry_kind(&mut entry_kinds[r], OsrEntryKind::Int)
                        {
                            continue 'interval;
                        }
                    }
                    Instruction::SetE { arr, idx, .. } => {
                        if usize::from(arr.0) == reg {
                            req = Some(OsrEntryKind::Array {
                                elem: None,
                                writable: true,
                            });
                        }
                        if usize::from(idx.0) == reg
                            && !osr_merge_entry_kind(&mut entry_kinds[r], OsrEntryKind::Int)
                        {
                            continue 'interval;
                        }
                    }
                    Instruction::MemExtended { sub_op, operands } => {
                        if let Some((list_r, _, count_r)) =
                            super::backend::decode_list_fill(*sub_op, operands)
                        {
                            if usize::from(list_r.0) == reg {
                                req = Some(OsrEntryKind::Array {
                                    elem: None,
                                    writable: true,
                                });
                            }
                            if usize::from(count_r.0) == reg
                                && !osr_merge_entry_kind(&mut entry_kinds[r], OsrEntryKind::Int)
                            {
                                continue 'interval;
                            }
                        }
                    }
                    Instruction::Concat { a, b, .. } => {
                        if usize::from(a.0) == reg || usize::from(b.0) == reg {
                            req = Some(OsrEntryKind::TaggedValue);
                        }
                    }
                    Instruction::TextExtended { sub_op, operands } => {
                        if let Some(op) = super::backend::decode_runtime_text_op(*sub_op, operands)
                        {
                            match op {
                                super::backend::RuntimeTextOp::Trim { text, mode, .. } => {
                                    if usize::from(text.0) == reg
                                        && !osr_merge_entry_kind(
                                            &mut entry_kinds[r],
                                            OsrEntryKind::TaggedValue,
                                        )
                                    {
                                        continue 'interval;
                                    }
                                    if usize::from(mode.0) == reg
                                        && !osr_merge_entry_kind(
                                            &mut entry_kinds[r],
                                            OsrEntryKind::Int,
                                        )
                                    {
                                        continue 'interval;
                                    }
                                }
                                super::backend::RuntimeTextOp::HasPrefix { text, prefix, .. } => {
                                    if (usize::from(text.0) == reg || usize::from(prefix.0) == reg)
                                        && !osr_merge_entry_kind(
                                            &mut entry_kinds[r],
                                            OsrEntryKind::TaggedValue,
                                        )
                                    {
                                        continue 'interval;
                                    }
                                }
                                super::backend::RuntimeTextOp::HasSuffix { text, suffix, .. } => {
                                    if (usize::from(text.0) == reg || usize::from(suffix.0) == reg)
                                        && !osr_merge_entry_kind(
                                            &mut entry_kinds[r],
                                            OsrEntryKind::TaggedValue,
                                        )
                                    {
                                        continue 'interval;
                                    }
                                }
                                super::backend::RuntimeTextOp::Eq { lhs, rhs, .. } => {
                                    if (usize::from(lhs.0) == reg || usize::from(rhs.0) == reg)
                                        && !osr_merge_entry_kind(
                                            &mut entry_kinds[r],
                                            OsrEntryKind::TaggedValue,
                                        )
                                    {
                                        continue 'interval;
                                    }
                                }
                                super::backend::RuntimeTextOp::Split { text, sep, .. } => {
                                    if (usize::from(text.0) == reg || usize::from(sep.0) == reg)
                                        && !osr_merge_entry_kind(
                                            &mut entry_kinds[r],
                                            OsrEntryKind::TaggedValue,
                                        )
                                    {
                                        continue 'interval;
                                    }
                                }
                                super::backend::RuntimeTextOp::IntToText { src, .. } => {
                                    if usize::from(src.0) == reg {
                                        req = Some(OsrEntryKind::Int);
                                    }
                                }
                                super::backend::RuntimeTextOp::ByteLen { text, .. } => {
                                    if usize::from(text.0) == reg
                                        && !osr_merge_entry_kind(
                                            &mut entry_kinds[r],
                                            OsrEntryKind::TaggedValue,
                                        )
                                    {
                                        continue 'interval;
                                    }
                                }
                            }
                        }
                    }
                    Instruction::DropTyped { src, type_ref: TypeRef::Concrete(TypeId::TEXT) }
                    | Instruction::CloneTyped { src, type_ref: TypeRef::Concrete(TypeId::TEXT), .. } => {
                        if usize::from(src.0) == reg {
                            req = Some(OsrEntryKind::TaggedValue);
                        }
                    }
                    Instruction::DropTyped { src, type_ref }
                        if super::backend::runtime_maybe_scalar_drop_base(type_ref).is_some() =>
                    {
                        if usize::from(src.0) == reg {
                            req = Some(OsrEntryKind::TaggedValue);
                        }
                    }
                    Instruction::Ref { dst, src }
                        if sites.at(start_idx + rel) == Step::Borrow =>
                    {
                        if usize::from(src.0) == reg {
                            uses.follow(rel, usize::from(dst.0));
                        }
                    }
                    Instruction::Deref { dst, ref_reg }
                        if matches!(sites.at(start_idx + rel), Step::Deref(_)) =>
                    {
                        if usize::from(ref_reg.0) == reg {
                            uses.follow(rel, usize::from(dst.0));
                        }
                    }
                    Instruction::RefLocal { src, .. }
                        if matches!(sites.at(start_idx + rel), Step::Receiver(_)) =>
                    {
                        if usize::from(src.0) == reg {
                            req = Some(OsrEntryKind::TaggedValue);
                        }
                    }
                    Instruction::CallM {
                        receiver, args, ..
                    } if matches!(sites.at(start_idx + rel), Step::Call(_)) => {
                        if let Some(site) = sites.call(start_idx + rel) {
                            use super::runtime_bridge::DirectMethodFusion;
                            use crate::interpreter::dispatch_table::handlers::map_probe::DirectMethodKind as DMK;
                            match site.entry.kind {
                                DMK::MapGet { .. } => {
                                    if (usize::from(site.entry.recv_reg) == reg
                                        || usize::from(site.entry.arg0_reg) == reg)
                                        && !osr_merge_entry_kind(
                                            &mut entry_kinds[r],
                                            OsrEntryKind::TaggedValue,
                                        )
                                    {
                                        continue 'interval;
                                    }
                                    if let DirectMethodFusion::MapGetUnwrapOr {
                                        default_const: None,
                                        default_reg,
                                        ..
                                    } = site.entry.fusion
                                        && usize::from(default_reg) == reg
                                        && let Some(vk) =
                                            slot_kind_to_osr_entry_kind(site.entry.val_kind)
                                        && !osr_merge_entry_kind(&mut entry_kinds[r], vk)
                                    {
                                        continue 'interval;
                                    }
                                }
                                DMK::MapInsert { .. } => {
                                    if (usize::from(site.entry.recv_reg) == reg
                                        || usize::from(args.start.0) == reg)
                                        && !osr_merge_entry_kind(
                                            &mut entry_kinds[r],
                                            OsrEntryKind::TaggedValue,
                                        )
                                    {
                                        continue 'interval;
                                    }
                                    if usize::from(args.start.0.saturating_add(1)) == reg
                                        && let Some(vk) =
                                            slot_kind_to_osr_entry_kind(site.entry.val_kind)
                                        && !osr_merge_entry_kind(&mut entry_kinds[r], vk)
                                    {
                                        continue 'interval;
                                    }
                                }
                                DMK::MaybeUnwrapOr { .. } => {
                                    if usize::from(receiver.0) == reg
                                        && !osr_merge_entry_kind(
                                            &mut entry_kinds[r],
                                            OsrEntryKind::TaggedValue,
                                        )
                                    {
                                        continue 'interval;
                                    }
                                    if usize::from(args.start.0) == reg
                                        && let Some(vk) =
                                            slot_kind_to_osr_entry_kind(site.entry.val_kind)
                                        && !osr_merge_entry_kind(&mut entry_kinds[r], vk)
                                    {
                                        continue 'interval;
                                    }
                                }
                                DMK::MaybeUnwrap { .. } => {
                                    if usize::from(receiver.0) == reg {
                                        req = Some(OsrEntryKind::TaggedValue);
                                    }
                                }
                                DMK::None | DMK::ListJoin => {}
                            }
                        }
                    }
                    Instruction::Mov { dst, src }
                    | Instruction::CloneTyped { dst, src, .. } => {
                        if usize::from(src.0) == reg {
                            uses.follow(rel, usize::from(dst.0));
                        }
                    }
                    _ => {}
                }
                if let Some(rk) = req
                    && !osr_merge_entry_kind(&mut entry_kinds[r], rk)
                {
                    continue 'interval;
                }
                let def = osr_instr_def(instr).map(|d| usize::from(d.0));
                let fused_maybe_def = sites.call(start_idx + rel).and_then(|s| match s.entry.fusion
                {
                    super::runtime_bridge::DirectMethodFusion::MapGetUnwrapOr {
                        maybe_reg, ..
                    } => Some(usize::from(maybe_reg)),
                    _ => None,
                });
                if def != Some(reg) && fused_maybe_def != Some(reg) {
                    uses.follow(rel, reg);
                }
            }
        }

        // Stage 2: resolve `elem` (`Float` or `Int`) for every live-in Array
        // register and any live-in scalar whose only use is `SetE.value`.
        // Ensure no live-in Array or Record register is overwritten inside the loop.
        for r in 0..n_regs {
            if matches!(
                entry_kinds[r],
                Some(OsrEntryKind::Array { .. } | OsrEntryKind::Record { .. })
            ) && written_mask[r]
            {
                continue 'interval;
            }
        }
        let mut forward = None;
        for _pass in 0..6 {
            // Only a live-in array can contribute a constraint in this pass.
            if !entry_kinds.iter().any(|k| matches!(k, Some(OsrEntryKind::Array { .. }))) {
                break;
            }
            let mut progress = false;
            // Forward scalar/array propagation for this pass.
            let fwd = forward.get_or_insert_with(|| ForwardKinds::new(body_len, active_rows, n_regs));
            fwd.start(&entry_kinds);
            let mut cur = List::from_elem(None, n_regs);
            let mut wl = vec![0usize];
            while let Some(rel) = wl.pop() {
                debug_assert!(!loop_deopt[rel]);
                cur.copy_from_slice(fwd.row(rel));
                let instr = &decoded[start_idx + rel].2;
                if !matches!(
                    sites.at(start_idx + rel),
                    Step::FusedSetup(_) | Step::FusedTail(_)
                ) {
                    match instr {
                    Instruction::LoadI { dst, .. }
                    | Instruction::LoadSmallI { dst, .. }
                    | Instruction::BinaryI { dst, .. }
                    | Instruction::UnaryI { dst, .. }
                    | Instruction::Bitwise { dst, .. }
                    | Instruction::CvtBI { dst, .. }
                    | Instruction::CvtFI { dst, .. }
                    | Instruction::CvtToI { dst, .. }
                    | Instruction::Len { dst, .. } => {
                        cur[usize::from(dst.0)] = Some(OsrEntryKind::Int);
                    }
                    Instruction::LoadF { dst, .. }
                    | Instruction::BinaryF { dst, .. }
                    | Instruction::UnaryF { dst, .. }
                    | Instruction::CvtIF { dst, .. }
                    | Instruction::CvtToF { dst, .. } => {
                        cur[usize::from(dst.0)] = Some(OsrEntryKind::Float);
                    }
                    Instruction::MathExtended { sub_op, operands } => {
                        if let Some((_, dst, _)) = decode_pure_unary_math_f64(*sub_op, operands) {
                            cur[usize::from(dst.0)] = Some(OsrEntryKind::Float);
                        }
                    }
                    Instruction::Call {
                        dst,
                        func_id: callee_raw,
                        ..
                    } => {
                        if let Some(cf) = facts.get(FunctionId(*callee_raw)) {
                            cur[usize::from(dst.0)] = if cf.return_rep == ValueRep::TaggedValue
                                && cf.param_reps.as_slice() == [ValueRep::TaggedValue]
                            {
                                Some(OsrEntryKind::TaggedValue)
                            } else {
                                rep_to_osr_entry_kind(cf.return_rep)
                            };
                        }
                    }
                    Instruction::Deref { dst, .. }
                        if matches!(sites.at(start_idx + rel), Step::Deref(_)) =>
                    {
                        if let Step::Deref(src) = sites.at(start_idx + rel) {
                            cur[usize::from(dst.0)] = cur[usize::from(src.0)];
                        }
                    }
                    Instruction::CallM { dst, .. }
                        if matches!(sites.at(start_idx + rel), Step::Call(_)) =>
                    {
                        if let Some(site) = sites.call(start_idx + rel) {
                            use super::runtime_bridge::DirectMethodFusion;
                            use crate::interpreter::dispatch_table::handlers::map_probe::DirectMethodKind as DMK;
                            match (site.entry.kind, site.entry.fusion) {
                                (
                                    DMK::MapGet { .. },
                                    DirectMethodFusion::MapGetUnwrapOr { maybe_reg, .. },
                                ) => {
                                    cur[usize::from(maybe_reg)] = Some(OsrEntryKind::Unit);
                                    cur[usize::from(dst.0)] =
                                        slot_kind_to_osr_entry_kind(site.entry.val_kind);
                                }
                                (
                                    DMK::MapInsert { .. },
                                    DirectMethodFusion::MapInsertDiscard { .. },
                                ) => {
                                    cur[usize::from(dst.0)] = Some(OsrEntryKind::Unit);
                                }
                                (DMK::MapGet { .. } | DMK::MapInsert { .. }, _) => {
                                    cur[usize::from(dst.0)] = Some(OsrEntryKind::TaggedValue);
                                }
                                (DMK::MaybeUnwrapOr { .. } | DMK::MaybeUnwrap { .. }, _) => {
                                    cur[usize::from(dst.0)] =
                                        slot_kind_to_osr_entry_kind(site.entry.val_kind);
                                }
                                (DMK::None | DMK::ListJoin, _) => {
                                    cur[usize::from(dst.0)] = None;
                                }
                            }
                        }
                    }
                    Instruction::GetF {
                        dst,
                        obj,
                        field_idx,
                    } => {
                        cur[usize::from(dst.0)] = match cur[usize::from(obj.0)] {
                            Some(OsrEntryKind::Record {
                                type_id,
                                field_count,
                                writable,
                            }) if *field_idx < u32::from(field_count) => {
                                match classify_record_field(module, type_id, *field_idx as u16) {
                                    Some(RecordFieldKind::Scalar(ScalarSlotKind::Float)) => {
                                        Some(OsrEntryKind::Float)
                                    }
                                    Some(RecordFieldKind::Scalar(ScalarSlotKind::Int)) => {
                                        Some(OsrEntryKind::Int)
                                    }
                                    Some(RecordFieldKind::Scalar(ScalarSlotKind::Bool)) => {
                                        Some(OsrEntryKind::Bool)
                                    }
                                    Some(
                                        RecordFieldKind::FixedArray(elem, _)
                                        | RecordFieldKind::List(elem),
                                    ) => Some(OsrEntryKind::Array {
                                        elem: Some(elem),
                                        writable,
                                    }),
                                    _ => None,
                                }
                            }
                            _ => None,
                        };
                    }
                    Instruction::LoadK { dst, const_id } => {
                        cur[usize::from(dst.0)] = match module.constants.get(*const_id as usize) {
                            Some(Constant::Int(_)) => Some(OsrEntryKind::Int),
                            Some(Constant::Float(_)) => Some(OsrEntryKind::Float),
                            Some(Constant::String(_)) => Some(OsrEntryKind::TaggedValue),
                            _ => None,
                        };
                    }
                    Instruction::Concat { dst, .. } => {
                        cur[usize::from(dst.0)] = Some(OsrEntryKind::TaggedValue);
                    }
                    Instruction::TextExtended { sub_op, operands } => {
                        if let Some(op) = super::backend::decode_runtime_text_op(*sub_op, operands)
                        {
                            let (dst, kind) = match op {
                                super::backend::RuntimeTextOp::Trim { dst, .. }
                                | super::backend::RuntimeTextOp::IntToText { dst, .. }
                                | super::backend::RuntimeTextOp::Split { dst, .. } => {
                                    (dst, OsrEntryKind::TaggedValue)
                                }
                                super::backend::RuntimeTextOp::HasPrefix { dst, .. }
                                | super::backend::RuntimeTextOp::HasSuffix { dst, .. }
                                | super::backend::RuntimeTextOp::Eq { dst, .. } => {
                                    (dst, OsrEntryKind::Bool)
                                }
                                super::backend::RuntimeTextOp::ByteLen { dst, .. } => {
                                    (dst, OsrEntryKind::Int)
                                }
                            };
                            cur[usize::from(dst.0)] = Some(kind);
                        }
                    }
                    Instruction::LoadTrue { dst }
                    | Instruction::LoadFalse { dst }
                    | Instruction::Not { dst, .. }
                    | Instruction::CmpI { dst, .. }
                    | Instruction::CmpF { dst, .. } => {
                        cur[usize::from(dst.0)] = Some(OsrEntryKind::Bool);
                    }
                    Instruction::LoadUnit { dst } => {
                        cur[usize::from(dst.0)] = Some(OsrEntryKind::Unit);
                    }
                    Instruction::Mov { dst, src } => {
                        cur[usize::from(dst.0)] = cur[usize::from(src.0)];
                    }
                    Instruction::CloneTyped { dst, src, type_ref } => {
                        let typed_kind = match type_ref {
                            TypeRef::Concrete(TypeId::TEXT) => Some(OsrEntryKind::TaggedValue),
                            TypeRef::Concrete(id) if *id == TypeId::FLOAT => {
                                Some(OsrEntryKind::Float)
                            }
                            TypeRef::Concrete(id) if *id == TypeId::INT => {
                                Some(OsrEntryKind::Int)
                            }
                            TypeRef::Concrete(id) if *id == TypeId::BOOL => {
                                Some(OsrEntryKind::Bool)
                            }
                            TypeRef::Concrete(id) if *id == TypeId::UNIT => {
                                Some(OsrEntryKind::Unit)
                            }
                            _ => None,
                        };
                        cur[usize::from(dst.0)] = typed_kind.or(cur[usize::from(src.0)]);
                    }
                    Instruction::GetE { dst, arr, .. } => {
                        let elem = match cur[usize::from(arr.0)] {
                            Some(OsrEntryKind::Array { elem, .. }) => elem,
                            _ => None,
                        };
                        cur[usize::from(dst.0)] = match elem {
                            Some(ArrayElemKind::Float) => Some(OsrEntryKind::Float),
                            Some(ArrayElemKind::Int) => Some(OsrEntryKind::Int),
                            Some(ArrayElemKind::TaggedValue) => Some(OsrEntryKind::TaggedValue),
                            None => None,
                        };
                    }
                    Instruction::SetE { arr, value, .. } => {
                        let arr_r = usize::from(arr.0);
                        let val_k = cur[usize::from(value.0)];
                        // If `arr` is a pinned live-in array and `value` has a known
                        // Int/Float kind, constrain `arr`'s element kind.
                        if let Some(OsrEntryKind::Array { elem, writable }) = entry_kinds[arr_r] {
                            let val_elem = match val_k {
                                Some(OsrEntryKind::Float) => Some(ArrayElemKind::Float),
                                Some(OsrEntryKind::Int) => Some(ArrayElemKind::Int),
                                _ => None,
                            };
                            if let Some(ve) = val_elem {
                                if elem.is_none() {
                                    entry_kinds[arr_r] = Some(OsrEntryKind::Array {
                                        elem: Some(ve),
                                        writable,
                                    });
                                    progress = true;
                                } else if elem != Some(ve) {
                                    continue 'interval;
                                }
                            } else if let Some(ae) = elem {
                                // Conversely, if `value` is a live-in scalar whose kind
                                // wasn't yet known, infer it from `arr`'s element kind.
                                let vr = usize::from(value.0);
                                if header_live.contains(vr)
                                    && entry_kinds[vr].is_none()
                                    && !written_mask[vr]
                                {
                                    entry_kinds[vr] = match ae {
                                        ArrayElemKind::Float => Some(OsrEntryKind::Float),
                                        ArrayElemKind::Int => Some(OsrEntryKind::Int),
                                        ArrayElemKind::TaggedValue => None,
                                    };
                                    if entry_kinds[vr].is_some() {
                                        progress = true;
                                    }
                                }
                            }
                        }
                    }
                    Instruction::MemExtended { sub_op, operands } => {
                        if let Some((list_r, val_r, _)) =
                            super::backend::decode_list_fill(*sub_op, operands)
                        {
                            let arr_r = usize::from(list_r.0);
                            let val_k = cur[usize::from(val_r.0)];
                            if let Some(OsrEntryKind::Array { elem, writable }) = entry_kinds[arr_r]
                            {
                                let val_elem = match val_k {
                                    Some(OsrEntryKind::Float) => Some(ArrayElemKind::Float),
                                    Some(OsrEntryKind::Int) => Some(ArrayElemKind::Int),
                                    _ => None,
                                };
                                if let Some(ve) = val_elem {
                                    if elem.is_none() {
                                        entry_kinds[arr_r] = Some(OsrEntryKind::Array {
                                            elem: Some(ve),
                                            writable,
                                        });
                                        progress = true;
                                    } else if elem != Some(ve) {
                                        continue 'interval;
                                    }
                                } else if let Some(ae) = elem {
                                    let vr = usize::from(val_r.0);
                                    if header_live.contains(vr)
                                        && entry_kinds[vr].is_none()
                                        && !written_mask[vr]
                                    {
                                        entry_kinds[vr] = match ae {
                                            ArrayElemKind::Float => Some(OsrEntryKind::Float),
                                            ArrayElemKind::Int => Some(OsrEntryKind::Int),
                                            ArrayElemKind::TaggedValue => None,
                                        };
                                        if entry_kinds[vr].is_some() {
                                            progress = true;
                                        }
                                    }
                                }
                            }
                        }
                    }
                    _ => {}
                }
                }
                for &s in graph.successors(rel).iter().flatten() {
                    // Cold barriers have no transfer or native successors.
                    if !loop_deopt[s] && fwd.merge(s, &cur) {
                        wl.push(s);
                    }
                }
            }

            // Backward consumer check on every `GetE { dst, arr, .. }` whose `arr`
            // is a live-in array still missing `elem`.
            for rel in 0..body_len {
                if loop_deopt[rel] || !reachable_from_header[rel] {
                    continue;
                }
                if let Instruction::GetE { dst, arr, .. } = &decoded[start_idx + rel].2 {
                    let arr_r = usize::from(arr.0);
                    let Some(OsrEntryKind::Array {
                        elem: None,
                        writable,
                    }) = entry_kinds[arr_r]
                    else {
                        continue;
                    };
                    uses.reset();
                    uses.follow(rel, usize::from(dst.0));
                    let mut found: Option<ArrayElemKind> = None;
                    let mut conflict = false;
                    while let Some((u_rel, u_reg)) = uses.pop() {
                        let u_instr = &decoded[start_idx + u_rel].2;
                        let inferred_elem = match u_instr {
                            Instruction::BinaryF { a, b, .. } | Instruction::CmpF { a, b, .. }
                                if usize::from(a.0) == u_reg || usize::from(b.0) == u_reg =>
                            {
                                Some(ArrayElemKind::Float)
                            }
                            Instruction::UnaryF { src, .. } | Instruction::CvtFI { src, .. }
                                if usize::from(src.0) == u_reg =>
                            {
                                Some(ArrayElemKind::Float)
                            }
                            Instruction::MathExtended { sub_op, operands }
                                if decode_pure_unary_math_f64(*sub_op, operands)
                                    .is_some_and(|(_, _, src)| usize::from(src.0) == u_reg) =>
                            {
                                Some(ArrayElemKind::Float)
                            }
                            Instruction::Call {
                                func_id: callee_raw,
                                args,
                                ..
                            } => {
                                let mut call_elem = None;
                                if let Some(cf) = facts.get(FunctionId(*callee_raw)) {
                                    for k in 0..u16::from(args.count) {
                                        if usize::from(args.start.0.saturating_add(k)) == u_reg {
                                            let k_elem = match cf.param_reps.get(usize::from(k)) {
                                                Some(ValueRep::UnboxedF64) => {
                                                    Some(ArrayElemKind::Float)
                                                }
                                                Some(ValueRep::UnboxedI64) => {
                                                    Some(ArrayElemKind::Int)
                                                }
                                                Some(ValueRep::TaggedValue)
                                                    if cf.return_rep == ValueRep::TaggedValue
                                                        && cf.param_reps.len() == 1 =>
                                                {
                                                    Some(ArrayElemKind::TaggedValue)
                                                }
                                                _ => None,
                                            };
                                            if let Some(ke) = k_elem {
                                                match call_elem {
                                                    None => call_elem = Some(ke),
                                                    Some(prev) if prev == ke => {}
                                                    Some(_) => {
                                                        conflict = true;
                                                        break;
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                                call_elem
                            }
                            Instruction::BinaryI { a, b, .. }
                            | Instruction::CmpI { a, b, .. }
                            | Instruction::JmpCmp { a, b, .. }
                                if usize::from(a.0) == u_reg || usize::from(b.0) == u_reg =>
                            {
                                Some(ArrayElemKind::Int)
                            }
                            Instruction::UnaryI { src, .. } | Instruction::CvtIF { src, .. }
                                if usize::from(src.0) == u_reg =>
                            {
                                Some(ArrayElemKind::Int)
                            }
                            Instruction::Bitwise { op, a, b, .. }
                                if usize::from(a.0) == u_reg
                                    || (!matches!(op, BitwiseOp::Not)
                                        && usize::from(b.0) == u_reg) =>
                            {
                                Some(ArrayElemKind::Int)
                            }
                            Instruction::GetE { idx, .. } | Instruction::SetE { idx, .. }
                                if usize::from(idx.0) == u_reg =>
                            {
                                Some(ArrayElemKind::Int)
                            }
                            Instruction::SetE {
                                arr: dst_arr,
                                value,
                                ..
                            } if usize::from(value.0) == u_reg => {
                                match entry_kinds[usize::from(dst_arr.0)] {
                                    Some(OsrEntryKind::Array { elem, .. }) => elem,
                                    _ => None,
                                }
                            }
                            Instruction::MemExtended { sub_op, operands } => {
                                if let Some((list_r, val_r, count_r)) =
                                    super::backend::decode_list_fill(*sub_op, operands)
                                {
                                    if usize::from(count_r.0) == u_reg {
                                        Some(ArrayElemKind::Int)
                                    } else if usize::from(val_r.0) == u_reg {
                                        match entry_kinds[usize::from(list_r.0)] {
                                            Some(OsrEntryKind::Array { elem, .. }) => elem,
                                            _ => None,
                                        }
                                    } else {
                                        None
                                    }
                                } else {
                                    None
                                }
                            }
                            Instruction::Concat { a, b, .. }
                                if usize::from(a.0) == u_reg || usize::from(b.0) == u_reg =>
                            {
                                Some(ArrayElemKind::TaggedValue)
                            }
                            Instruction::TextExtended { sub_op, operands } => {
                                super::backend::decode_runtime_text_op(*sub_op, operands).and_then(
                                    |op| match op {
                                        super::backend::RuntimeTextOp::Trim {
                                            text, mode, ..
                                        } => {
                                            if usize::from(text.0) == u_reg {
                                                Some(ArrayElemKind::TaggedValue)
                                            } else if usize::from(mode.0) == u_reg {
                                                Some(ArrayElemKind::Int)
                                            } else {
                                                None
                                            }
                                        }
                                        super::backend::RuntimeTextOp::HasPrefix {
                                            text,
                                            prefix,
                                            ..
                                        } if usize::from(text.0) == u_reg
                                            || usize::from(prefix.0) == u_reg =>
                                        {
                                            Some(ArrayElemKind::TaggedValue)
                                        }
                                        super::backend::RuntimeTextOp::HasSuffix {
                                            text,
                                            suffix,
                                            ..
                                        } if usize::from(text.0) == u_reg
                                            || usize::from(suffix.0) == u_reg =>
                                        {
                                            Some(ArrayElemKind::TaggedValue)
                                        }
                                        super::backend::RuntimeTextOp::Eq { lhs, rhs, .. }
                                            if usize::from(lhs.0) == u_reg
                                                || usize::from(rhs.0) == u_reg =>
                                        {
                                            Some(ArrayElemKind::TaggedValue)
                                        }
                                        super::backend::RuntimeTextOp::Split { text, sep, .. }
                                            if usize::from(text.0) == u_reg
                                                || usize::from(sep.0) == u_reg =>
                                        {
                                            Some(ArrayElemKind::TaggedValue)
                                        }
                                        super::backend::RuntimeTextOp::IntToText { src, .. }
                                            if usize::from(src.0) == u_reg =>
                                        {
                                            Some(ArrayElemKind::Int)
                                        }
                                        super::backend::RuntimeTextOp::ByteLen { text, .. }
                                            if usize::from(text.0) == u_reg =>
                                        {
                                            Some(ArrayElemKind::TaggedValue)
                                        }
                                        _ => None,
                                    },
                                )
                            }
                            Instruction::DropTyped {
                                src,
                                type_ref: TypeRef::Concrete(id),
                            } if *id == TypeId::TEXT && usize::from(src.0) == u_reg => {
                                Some(ArrayElemKind::TaggedValue)
                            }
                            Instruction::Mov { dst: md, src: ms }
                                if usize::from(ms.0) == u_reg =>
                            {
                                uses.follow(u_rel, usize::from(md.0));
                                None
                            }
                            Instruction::CloneTyped {
                                dst: md,
                                src: ms,
                                type_ref,
                            } if usize::from(ms.0) == u_reg => match type_ref {
                                TypeRef::Concrete(TypeId::TEXT) => Some(ArrayElemKind::TaggedValue),
                                TypeRef::Concrete(id) if *id == TypeId::FLOAT => {
                                    Some(ArrayElemKind::Float)
                                }
                                TypeRef::Concrete(id) if *id == TypeId::INT => {
                                    Some(ArrayElemKind::Int)
                                }
                                _ => {
                                    uses.follow(u_rel, usize::from(md.0));
                                    None
                                }
                            },
                            _ => None,
                        };
                        if let Some(fe) = inferred_elem {
                            match found {
                                None => found = Some(fe),
                                Some(prev) if prev == fe => {}
                                Some(_) => {
                                    conflict = true;
                                    break;
                                }
                            }
                        }
                        if osr_instr_def(u_instr).map(|d| usize::from(d.0)) != Some(u_reg) {
                            uses.follow(u_rel, u_reg);
                        }
                    }
                    if conflict {
                        continue 'interval;
                    }
                    if let Some(fe) = found {
                        entry_kinds[arr_r] = Some(OsrEntryKind::Array {
                            elem: Some(fe),
                            writable,
                        });
                        progress = true;
                    }
                }
            }
            if !progress {
                break;
            }
        }

        drop((forward, uses));

        // Convert solved live-in registers into `view_params` + `live_in_scalars`.
        let mut view_params: List<VerifiedArrayViewParam> = List::new();
        let mut live_in_scalars: List<(u16, ScalarSlotKind)> = List::new();
        let mut entry_state = List::from_elem(ScalarSlotKind::Unknown, n_regs);
        for r in 0..n_regs {
            if !header_live.contains(r) {
                continue;
            }
            // First-use inference is authoritative. Only fill a gap for
            // an invariant input, never a loop-carried definition.
            let Some(ek) = entry_kinds[r].or_else(|| {
                if written_mask[r] {
                    return None;
                }
                if r < desc.params.len() {
                    return forwarded_scalar(desc, fact, r);
                }
                // Only internal backedges can skip the fallthrough preheader.
                let (first, last) = incoming[start_idx];
                if allow_returns || first < start_idx || last > end_idx {
                    return None;
                }
                let origins = local_origins.get_or_insert_with(|| {
                    LocalOrigins::index(
                        &decoded, &is_cfg_target, n_regs, address_taken, &is_osr_op_allowed,
                    )
                });
                origins.as_ref()?.guard(module, &decoded, r, start_idx)
            }) else {
                continue 'interval;
            };
            match ek {
                OsrEntryKind::Int => {
                    entry_state[r] = ScalarSlotKind::Int;
                    live_in_scalars.push((r as u16, ScalarSlotKind::Int));
                }
                OsrEntryKind::Float => {
                    entry_state[r] = ScalarSlotKind::Float;
                    live_in_scalars.push((r as u16, ScalarSlotKind::Float));
                }
                OsrEntryKind::Bool => {
                    entry_state[r] = ScalarSlotKind::Bool;
                    live_in_scalars.push((r as u16, ScalarSlotKind::Bool));
                }
                OsrEntryKind::Unit => {
                    entry_state[r] = ScalarSlotKind::Unit;
                    live_in_scalars.push((r as u16, ScalarSlotKind::Unit));
                }
                OsrEntryKind::TaggedValue => {
                    entry_state[r] = ScalarSlotKind::TaggedValue;
                    live_in_scalars.push((r as u16, ScalarSlotKind::TaggedValue));
                }
                OsrEntryKind::Array { elem, writable } => {
                    let Some(elem) = elem else {
                        continue 'interval;
                    };
                    if view_params.len() >= MAX_JIT_VIEWS {
                        continue 'interval;
                    }
                    let view_idx = view_params.len() as u8;
                    view_params.push(VerifiedArrayViewParam {
                        param_idx: r as u16,
                        view_idx,
                        kind: ViewKind::DynamicArray { elem },
                        writable,
                    });
                    entry_state[r] = ScalarSlotKind::ArrayView {
                        view_idx,
                        param_idx: r as u16,
                        source_field: None,
                        elem,
                        writable,
                    };
                }
                OsrEntryKind::Record {
                    type_id,
                    field_count,
                    writable,
                } => {
                    if view_params.len() >= MAX_JIT_VIEWS {
                        continue 'interval;
                    }
                    let view_idx = view_params.len() as u8;
                    view_params.push(VerifiedArrayViewParam {
                        param_idx: r as u16,
                        view_idx,
                        kind: ViewKind::Record {
                            type_id,
                            field_count,
                        },
                        writable,
                    });
                    entry_state[r] = ScalarSlotKind::RecordView {
                        view_idx,
                        param_idx: r as u16,
                        type_id,
                        field_count,
                        writable,
                    };
                }
            }
        }

        // Assemble region instructions: [0..body_len] = loop body,
        // [body_len..body_len + exit_pcs.len()] = synthetic cold exit stubs.
        let total_region_len = body_len + exit_pcs.len();
        let mut region_instrs: List<VerifiedInstruction> = List::with_capacity(total_region_len);
        let mut region_pc_to_index: Map<u32, usize> = Map::with_capacity(total_region_len);
        let mut region_direct_methods: List<super::runtime_bridge::DirectMethodEntry> = List::new();
        let mut has_backedge = false;
        for rel in 0..body_len {
            let full_idx = start_idx + rel;
            let (pc, next_pc, ref instr) = decoded[full_idx];
            let is_deopt = loop_deopt[rel] || (has_cold_stubs && !reachable_from_header[rel]);
            let branch_target_mapped = if is_deopt {
                None
            } else if let Some(tgt_full) = full_targets[full_idx].map(FullIndex::get) {
                let target_pc = decoded[tgt_full].0;
                if tgt_full >= start_idx && tgt_full <= end_idx {
                    let tgt_rel = tgt_full - start_idx;
                    let is_back = target_pc <= pc;
                    if is_back {
                        has_backedge = true;
                    }
                    Some((tgt_rel, target_pc, is_back))
                } else {
                    let Some(&exit_slot) = exit_pc_to_slot.get(&target_pc) else {
                        continue 'interval;
                    };
                    Some((body_len + exit_slot, target_pc, false))
                }
            } else {
                None
            };
            let deref_local_src = match sites.at(full_idx) {
                Step::Deref(src) if !is_deopt => Some(src),
                _ => None,
            };
            let (direct_method_idx, direct_method_recv, direct_method_steps) = if !is_deopt
                && let Some(site) = sites.call(full_idx)
            {
                let dm_idx = u16::try_from(region_direct_methods.len()).ok();
                if let Some(dm_idx) = dm_idx {
                    region_direct_methods.push(site.entry);
                    (
                        Some(dm_idx),
                        Some(Reg(site.entry.recv_reg)),
                        site.entry.step_count,
                    )
                } else {
                    continue 'interval;
                }
            } else {
                (None, None, 0)
            };
            let fused_method_noop = !is_deopt
                && matches!(
                    sites.at(full_idx),
                    Step::FusedSetup(_)
                        | Step::FusedTail(_)
                        | Step::RefCallBorrow(_)
                        | Step::RefCallMov(_)
                );
            region_pc_to_index.insert(pc, rel);
            region_instrs.push(VerifiedInstruction {
                pc,
                next_pc,
                instr: instr.clone(),
                branch_target: branch_target_mapped,
                const_bits: if is_deopt { None } else { loop_consts[rel] },
                deopt_to_tier0: is_deopt,
                native_callee: None,
                inline_leaf: None,
                call_view_map: None,
                resolved_field_kind: None,
                deref_local_src,
                direct_method_idx,
                direct_method_recv,
                direct_method_steps,
                fused_method_noop,
                ref_call: None,
                in_slot_kinds: List::new(),
            });
        }
        // Move only reachable links, by their own sites. Dropping a cold
        // link cannot shift a later target to the wrong Call.
        let mut loop_has_calls = false;
        for (rel, link) in loop_native_callees {
            let site = &mut region_instrs[rel];
            if reachable_from_header[rel] && !site.deopt_to_tier0 {
                site.native_callee = Some(link);
                loop_has_calls = true;
            }
        }
        for (rel, leaf) in loop_inline_leaves {
            let site = &mut region_instrs[rel];
            if reachable_from_header[rel] && !site.deopt_to_tier0 {
                site.inline_leaf = Some(leaf);
            }
        }
        for (exit_slot, &exit_pc) in exit_pcs.iter().enumerate() {
            let r_idx = body_len + exit_slot;
            region_pc_to_index.insert(exit_pc, r_idx);
            region_instrs.push(VerifiedInstruction {
                pc: exit_pc,
                next_pc: exit_pc,
                instr: Instruction::Nop,
                branch_target: None,
                const_bits: None,
                deopt_to_tier0: true,
                native_callee: None,
                inline_leaf: None,
                call_view_map: None,
                resolved_field_kind: None,
                deref_local_src: None,
                direct_method_idx: None,
                direct_method_recv: None,
                direct_method_steps: 0,
                fused_method_noop: false,
                ref_call: None,
                in_slot_kinds: List::new(),
            });
        }
        if !has_backedge {
            continue 'interval;
        }

        trace_scan!(stage("scan_dataflow", None));
        // Stage 3: strict forward flow-sensitive CFG dataflow verification
        // over the assembled loop region + synthetic exits. Supports bounded
        // `LocalOwned` element-kind inference restarts (`Float` -> `Int`).
        let base_view_count = view_params.len();
        let pinned_views: List<u16> = view_params.iter().map(|vp| vp.param_idx).collect();
        let mut local_elem_guesses = [ArrayElemKind::Float; MAX_JIT_VIEWS];
        let mut local_elem_pinned = [false; MAX_JIT_VIEWS];
        let mut states: Vec<List<ScalarSlotKind>> = Vec::new();
        let mut visited: Vec<bool> = Vec::new();
        let mut inherited: List<RegisterSet> = List::new();
        let mut resolved_field_kinds: Vec<Option<ScalarSlotKind>> = Vec::new();
        let mut call_view_maps: Vec<Option<([u8; MAX_JIT_VIEWS], u8)>> = Vec::new();
        let mut resolved_ref_calls: Vec<Option<VerifiedRefCall>> = Vec::new();
        let mut verify_ok = false;

        for pass3_round in 0..=MAX_JIT_VIEWS {
            view_params.truncate(base_view_count);
            states = vec![List::from_elem(ScalarSlotKind::Unknown, n_regs); total_region_len];
            visited = vec![false; total_region_len];
            let mut in_wl = vec![false; total_region_len];
            inherited = List::from_elem(RegisterSet::default(), total_region_len);
            inherited[0] = RegisterSet::all(n_regs);
            let mut out = entry_state.clone();
            states[0].copy_from_slice(&out);
            visited[0] = true;
            in_wl[0] = true;
            let mut wl = vec![0usize];
            resolved_field_kinds = vec![None; total_region_len];
            call_view_maps = vec![None; total_region_len];
            resolved_ref_calls = vec![None; total_region_len];
            let mut new_list_view_slots: Vec<Option<u8>> = vec![None; total_region_len];
            let mut call_dst_view_slots: Vec<Option<u8>> = vec![None; total_region_len];
            let mut restart_for_local_elem = false;
            verify_ok = true;

        while let Some(idx) = wl.pop() {
            in_wl[idx] = false;
            let item = &region_instrs[idx];
            if item.deopt_to_tier0 {
                if let Instruction::Ret { value } = item.instr
                    && states[idx].get(usize::from(value.0)).copied()
                        != Some(rep_to_slot_kind(fact.return_rep))
                {
                    continue 'interval;
                }
                continue;
            }
            out.copy_from_slice(&states[idx]);
            let mut has_fallthrough = true;
            let mut branch_succ: Option<usize> = None;
            let req_read = |st: &[ScalarSlotKind], r: Reg, exp: ScalarSlotKind| -> bool {
                st[usize::from(r.0)] == exp
            };
            let not_view = |r: Reg| !pinned_views.contains(&r.0);
            let step_ok = if item.fused_method_noop {
                true
            } else {
                match &item.instr {
                Instruction::Nop => true,
                Instruction::NewList { dst, .. } => {
                    if !not_view(*dst) {
                        false
                    } else {
                        let view_idx_opt = if let Some(existing) = new_list_view_slots[idx] {
                            Some(existing)
                        } else if view_params.len() < MAX_JIT_VIEWS {
                            let next_idx = view_params.len() as u8;
                            let elem = local_elem_guesses[usize::from(next_idx)];
                            view_params.push(VerifiedArrayViewParam {
                                param_idx: LOCAL_OWNED_VIEW_PARAM,
                                view_idx: next_idx,
                                kind: ViewKind::LocalOwned { elem },
                                writable: true,
                            });
                            new_list_view_slots[idx] = Some(next_idx);
                            Some(next_idx)
                        } else {
                            None
                        };
                        if let Some(view_idx) = view_idx_opt {
                            let elem = match view_params[usize::from(view_idx)].kind {
                                ViewKind::LocalOwned { elem } => elem,
                                _ => unreachable!("NewList view slot must be LocalOwned"),
                            };
                            for (r, sk) in out.iter_mut().enumerate() {
                                if r != usize::from(dst.0)
                                    && matches!(sk, ScalarSlotKind::ArrayView { view_idx: v, .. } if *v == view_idx)
                                {
                                    *sk = ScalarSlotKind::Dead;
                                }
                            }
                            let kind = ScalarSlotKind::ArrayView {
                                view_idx,
                                param_idx: LOCAL_OWNED_VIEW_PARAM,
                                source_field: None,
                                elem,
                                writable: true,
                            };
                            resolved_field_kinds[idx] = Some(kind);
                            out[usize::from(dst.0)] = kind;
                            true
                        } else {
                            false
                        }
                    }
                }
                Instruction::ListPush { list, val } => {
                    if let ScalarSlotKind::ArrayView {
                        view_idx,
                        param_idx: LOCAL_OWNED_VIEW_PARAM,
                        elem,
                        writable: true,
                        ..
                    } = out[usize::from(list.0)]
                    {
                        let val_elem = match out[usize::from(val.0)] {
                            ScalarSlotKind::Float => Some(ArrayElemKind::Float),
                            ScalarSlotKind::Int => Some(ArrayElemKind::Int),
                            _ => None,
                        };
                        if let Some(ve) = val_elem {
                            let slot = usize::from(view_idx);
                            if ve != elem {
                                if !local_elem_pinned[slot] && pass3_round < MAX_JIT_VIEWS {
                                    local_elem_guesses[slot] = ve;
                                    local_elem_pinned[slot] = true;
                                    restart_for_local_elem = true;
                                    break;
                                }
                                false
                            } else {
                                local_elem_pinned[slot] = true;
                                true
                            }
                        } else {
                            false
                        }
                    } else {
                        false
                    }
                }
                Instruction::DropTyped { src, type_ref } => {
                    let r = usize::from(src.0);
                    if matches!(type_ref, TypeRef::Concrete(id) if *id == TypeId::TEXT)
                        || super::backend::is_maybe_scalar_drop_type(module, type_ref).is_some()
                    {
                        // Native Text / Maybe<Scalar> drop delegates through `JitRuntimeBridge`
                        // and retires `src` to `Unit` (`NAN_UNIT_HEADER`).
                        if not_view(*src)
                            && matches!(out[r], ScalarSlotKind::TaggedValue | ScalarSlotKind::Unit)
                        {
                            out[r] = ScalarSlotKind::Unit;
                            true
                        } else {
                            false
                        }
                    } else if let Some((expected_elem, _)) =
                        super::backend::runtime_scalar_array_type(type_ref)
                    {
                        let sk = out[r];
                        if let ScalarSlotKind::ArrayView {
                            view_idx,
                            param_idx: LOCAL_OWNED_VIEW_PARAM,
                            elem,
                            ..
                        } = sk
                            && elem != expected_elem
                            && !local_elem_pinned[usize::from(view_idx)]
                            && pass3_round < MAX_JIT_VIEWS
                        {
                            local_elem_guesses[usize::from(view_idx)] = expected_elem;
                            local_elem_pinned[usize::from(view_idx)] = true;
                            restart_for_local_elem = true;
                            break;
                        }
                        if not_view(*src)
                            && (sk == ScalarSlotKind::Unit
                                || matches!(
                                    sk,
                                    ScalarSlotKind::ArrayView {
                                        param_idx: LOCAL_OWNED_VIEW_PARAM,
                                        elem,
                                        ..
                                    } if elem == expected_elem
                                ))
                        {
                            if let ScalarSlotKind::ArrayView { view_idx, .. } = sk {
                                for (ri, slot_k) in out.iter_mut().enumerate() {
                                    if ri != r
                                        && matches!(slot_k, ScalarSlotKind::ArrayView { view_idx: v, .. } if *v == view_idx)
                                    {
                                        *slot_k = ScalarSlotKind::Dead;
                                    }
                                }
                            }
                            out[r] = ScalarSlotKind::Unit;
                            true
                        } else {
                            false
                        }
                    } else if let Some((expected_tid, _)) =
                        super::backend::is_concrete_owned_record_type(module, type_ref)
                    {
                        let sk = out[r];
                        if not_view(*src)
                            && (sk == ScalarSlotKind::Unit
                                || matches!(
                                    sk,
                                    ScalarSlotKind::OwnedRecord { type_id, .. }
                                        if type_id == expected_tid
                                ))
                        {
                            out[r] = ScalarSlotKind::Unit;
                            true
                        } else {
                            false
                        }
                    } else {
                        // Native scalar retirement emits no write. Nothing may
                        // observe the old word before a fresh definition, even
                        // across a backedge or an exit to the enclosing function.
                        // Unknown allows a dead, unseeded scalar slot. A checked
                        // view, its Mov alias or an ambiguous join cannot retire
                        // under a scalar descriptor.
                        not_view(*src)
                            && (out[r] == ScalarSlotKind::Unknown || out[r].is_live_value())
                            && !matches!(
                                out[r],
                                ScalarSlotKind::OwnedRecord { .. }
                                    | ScalarSlotKind::ArrayView { .. }
                            )
                            && fn_live
                                .get(start_idx + idx + 1)
                                .is_some_and(|live| !live.contains(r))
                    }
                }
                Instruction::Ref { dst, src }
                    if sites.at(start_idx + idx) == Step::Borrow =>
                {
                    if not_view(*dst) && req_read(&out, *src, ScalarSlotKind::TaggedValue) {
                        out[usize::from(dst.0)] = ScalarSlotKind::Unknown;
                        true
                    } else {
                        false
                    }
                }
                Instruction::ChkRef { .. }
                    if sites.at(start_idx + idx) == Step::Check =>
                {
                    true
                }
                Instruction::Deref { dst, .. }
                    if !allow_returns && item.deref_local_src.is_some() =>
                {
                    let src = item.deref_local_src.expect("verified deref_local_src");
                    if not_view(*dst) && req_read(&out, src, ScalarSlotKind::TaggedValue) {
                        out[usize::from(dst.0)] = ScalarSlotKind::TaggedValue;
                        true
                    } else {
                        false
                    }
                }
                Instruction::RefLocal { dst, src }
                    if matches!(sites.at(start_idx + idx), Step::Receiver(_)) =>
                {
                    if not_view(*dst) && req_read(&out, *src, ScalarSlotKind::TaggedValue) {
                        out[usize::from(dst.0)] = ScalarSlotKind::Unknown;
                        true
                    } else {
                        false
                    }
                }
                Instruction::SetCallWitness { .. }
                    if matches!(sites.at(start_idx + idx), Step::Witness(_)) =>
                {
                    true
                }
                Instruction::CallM {
                    dst,
                    receiver,
                    args,
                    ..
                } if !allow_returns && item.direct_method_idx.is_some() => {
                    let dm_idx = usize::from(item.direct_method_idx.expect("direct_method_idx"));
                    let spec = region_direct_methods[dm_idx];
                    use super::runtime_bridge::DirectMethodFusion;
                    use crate::interpreter::dispatch_table::handlers::map_probe::DirectMethodKind as DMK;
                    if !not_view(*dst) {
                        false
                    } else {
                        match (spec.kind, spec.fusion) {
                            (
                                DMK::MapGet { .. },
                                DirectMethodFusion::MapGetUnwrapOr {
                                    default_const,
                                    default_reg,
                                    maybe_reg,
                                },
                            ) => {
                                let default_ok = default_const.is_some()
                                    || req_read(&out, Reg(default_reg), spec.val_kind);
                                if not_view(Reg(maybe_reg))
                                    && req_read(
                                        &out,
                                        Reg(spec.recv_reg),
                                        ScalarSlotKind::TaggedValue,
                                    )
                                    && req_read(
                                        &out,
                                        Reg(spec.arg0_reg),
                                        ScalarSlotKind::TaggedValue,
                                    )
                                    && default_ok
                                {
                                    out[usize::from(maybe_reg)] = ScalarSlotKind::Unit;
                                    out[usize::from(dst.0)] = spec.val_kind;
                                    true
                                } else {
                                    false
                                }
                            }
                            (DMK::MapGet { .. }, _) => {
                                if args.count == 1
                                    && req_read(&out, *receiver, ScalarSlotKind::TaggedValue)
                                    && req_read(&out, args.start, ScalarSlotKind::TaggedValue)
                                {
                                    out[usize::from(dst.0)] = ScalarSlotKind::TaggedValue;
                                    true
                                } else {
                                    false
                                }
                            }
                            (DMK::MapInsert { .. }, fusion) => {
                                let map_reg = Reg(spec.recv_reg);
                                if args.count == 2
                                    && req_read(&out, map_reg, ScalarSlotKind::TaggedValue)
                                    && req_read(&out, args.start, ScalarSlotKind::TaggedValue)
                                    && req_read(
                                        &out,
                                        Reg(args.start.0.saturating_add(1)),
                                        spec.val_kind,
                                    )
                                {
                                    out[usize::from(dst.0)] = match fusion {
                                        DirectMethodFusion::MapInsertDiscard { .. } => {
                                            ScalarSlotKind::Unit
                                        }
                                        _ => ScalarSlotKind::TaggedValue,
                                    };
                                    true
                                } else {
                                    false
                                }
                            }
                            (DMK::MaybeUnwrapOr { .. }, _) => {
                                if args.count == 1
                                    && req_read(&out, *receiver, ScalarSlotKind::TaggedValue)
                                    && req_read(&out, args.start, spec.val_kind)
                                {
                                    out[usize::from(dst.0)] = spec.val_kind;
                                    true
                                } else {
                                    false
                                }
                            }
                            (DMK::MaybeUnwrap { .. }, _) => {
                                if args.count == 0
                                    && req_read(&out, *receiver, ScalarSlotKind::TaggedValue)
                                {
                                    out[usize::from(dst.0)] = spec.val_kind;
                                    true
                                } else {
                                    false
                                }
                            }
                            (DMK::None | DMK::ListJoin, _) => false,
                        }
                    }
                }
                Instruction::TryBegin { .. } | Instruction::TryEnd => true,
                Instruction::Concat { dst, a, b } => {
                    if closed_concat
                        && not_view(*dst)
                        && req_read(&out, *a, ScalarSlotKind::TaggedValue)
                        && req_read(&out, *b, ScalarSlotKind::TaggedValue)
                    {
                        out[usize::from(dst.0)] = ScalarSlotKind::TaggedValue;
                        true
                    } else {
                        false
                    }
                }
                Instruction::TextExtended { sub_op, operands } => {
                    if let Some(op) = super::backend::decode_runtime_text_op(*sub_op, operands) {
                        match op {
                            super::backend::RuntimeTextOp::Trim { dst, text, mode } => {
                                if not_view(dst)
                                    && req_read(&out, text, ScalarSlotKind::TaggedValue)
                                    && req_read(&out, mode, ScalarSlotKind::Int)
                                {
                                    out[usize::from(dst.0)] = ScalarSlotKind::TaggedValue;
                                    true
                                } else {
                                    false
                                }
                            }
                            super::backend::RuntimeTextOp::HasPrefix { dst, text, prefix } => {
                                if not_view(dst)
                                    && req_read(&out, text, ScalarSlotKind::TaggedValue)
                                    && req_read(&out, prefix, ScalarSlotKind::TaggedValue)
                                {
                                    out[usize::from(dst.0)] = ScalarSlotKind::Bool;
                                    true
                                } else {
                                    false
                                }
                            }
                            super::backend::RuntimeTextOp::HasSuffix { dst, text, suffix } => {
                                if not_view(dst)
                                    && req_read(&out, text, ScalarSlotKind::TaggedValue)
                                    && req_read(&out, suffix, ScalarSlotKind::TaggedValue)
                                {
                                    out[usize::from(dst.0)] = ScalarSlotKind::Bool;
                                    true
                                } else {
                                    false
                                }
                            }
                            super::backend::RuntimeTextOp::Eq { dst, lhs, rhs } => {
                                if not_view(dst)
                                    && req_read(&out, lhs, ScalarSlotKind::TaggedValue)
                                    && req_read(&out, rhs, ScalarSlotKind::TaggedValue)
                                {
                                    out[usize::from(dst.0)] = ScalarSlotKind::Bool;
                                    true
                                } else {
                                    false
                                }
                            }
                            super::backend::RuntimeTextOp::IntToText { dst, src } => {
                                if not_view(dst) && req_read(&out, src, ScalarSlotKind::Int) {
                                    out[usize::from(dst.0)] = ScalarSlotKind::TaggedValue;
                                    true
                                } else {
                                    false
                                }
                            }
                            super::backend::RuntimeTextOp::ByteLen { dst, text } => {
                                if not_view(dst)
                                    && req_read(&out, text, ScalarSlotKind::TaggedValue)
                                {
                                    out[usize::from(dst.0)] = ScalarSlotKind::Int;
                                    true
                                } else {
                                    false
                                }
                            }
                            super::backend::RuntimeTextOp::Split { .. } => false,
                        }
                    } else {
                        false
                    }
                }
                Instruction::Mov { dst, src } => {
                    let sk = out[usize::from(src.0)];
                    if not_view(*dst) && sk.is_movable() {
                        out[usize::from(dst.0)] = sk;
                        true
                    } else {
                        false
                    }
                }
                Instruction::CloneTyped { dst, src, type_ref } => {
                    let sk = out[usize::from(src.0)];
                    // A native Text clone consumes a tagged word. Conversely a
                    // tagged word must never fall through to a scalar Mov.
                    let text = matches!(type_ref, TypeRef::Concrete(TypeId::TEXT));
                    if not_view(*dst) && sk.is_live_value()
                        && text == (sk == ScalarSlotKind::TaggedValue)
                    {
                        out[usize::from(dst.0)] = sk;
                        true
                    } else {
                        false
                    }
                }
                Instruction::LoadI { dst, .. } | Instruction::LoadSmallI { dst, .. } => {
                    if not_view(*dst) {
                        out[usize::from(dst.0)] = ScalarSlotKind::Int;
                        true
                    } else {
                        false
                    }
                }
                Instruction::LoadF { dst, .. } => {
                    if not_view(*dst) {
                        out[usize::from(dst.0)] = ScalarSlotKind::Float;
                        true
                    } else {
                        false
                    }
                }
                Instruction::LoadK { dst, const_id } => {
                    if !not_view(*dst) {
                        false
                    } else {
                        match module.constants.get(*const_id as usize) {
                            Some(Constant::Int(_)) => {
                                out[usize::from(dst.0)] = ScalarSlotKind::Int;
                                true
                            }
                            Some(Constant::Float(_)) => {
                                out[usize::from(dst.0)] = ScalarSlotKind::Float;
                                true
                            }
                            Some(Constant::String(_)) => {
                                out[usize::from(dst.0)] = ScalarSlotKind::TaggedValue;
                                true
                            }
                            _ => false,
                        }
                    }
                }
                Instruction::LoadTrue { dst } | Instruction::LoadFalse { dst } => {
                    if not_view(*dst) {
                        out[usize::from(dst.0)] = ScalarSlotKind::Bool;
                        true
                    } else {
                        false
                    }
                }
                Instruction::LoadUnit { dst } => {
                    if not_view(*dst) {
                        out[usize::from(dst.0)] = ScalarSlotKind::Unit;
                        true
                    } else {
                        false
                    }
                }
                Instruction::Not { dst, src } => {
                    if not_view(*dst) && req_read(&out, *src, ScalarSlotKind::Bool) {
                        out[usize::from(dst.0)] = ScalarSlotKind::Bool;
                        true
                    } else {
                        false
                    }
                }
                Instruction::CvtIF { dst, src } => {
                    if not_view(*dst) && req_read(&out, *src, ScalarSlotKind::Int) {
                        out[usize::from(dst.0)] = ScalarSlotKind::Float;
                        true
                    } else {
                        false
                    }
                }
                Instruction::CvtBI { dst, src } => {
                    if not_view(*dst) && req_read(&out, *src, ScalarSlotKind::Bool) {
                        out[usize::from(dst.0)] = ScalarSlotKind::Int;
                        true
                    } else {
                        false
                    }
                }
                Instruction::CvtFI { dst, src, .. } => {
                    if not_view(*dst) && req_read(&out, *src, ScalarSlotKind::Float) {
                        out[usize::from(dst.0)] = ScalarSlotKind::Int;
                        true
                    } else {
                        false
                    }
                }
                Instruction::CvtToF { dst, src } => {
                    let sk = out[usize::from(src.0)];
                    if not_view(*dst)
                        && matches!(
                            sk,
                            ScalarSlotKind::Int | ScalarSlotKind::Float | ScalarSlotKind::Bool
                        )
                    {
                        out[usize::from(dst.0)] = ScalarSlotKind::Float;
                        true
                    } else {
                        false
                    }
                }
                Instruction::CvtToI { dst, src } => {
                    let sk = out[usize::from(src.0)];
                    if not_view(*dst)
                        && matches!(
                            sk,
                            ScalarSlotKind::Int | ScalarSlotKind::Float | ScalarSlotKind::Bool
                        )
                    {
                        out[usize::from(dst.0)] = ScalarSlotKind::Int;
                        true
                    } else {
                        false
                    }
                }
                Instruction::BinaryI { dst, a, b, .. } => {
                    if not_view(*dst)
                        && req_read(&out, *a, ScalarSlotKind::Int)
                        && req_read(&out, *b, ScalarSlotKind::Int)
                    {
                        out[usize::from(dst.0)] = ScalarSlotKind::Int;
                        true
                    } else {
                        false
                    }
                }
                Instruction::UnaryI { dst, src, .. } => {
                    if not_view(*dst) && req_read(&out, *src, ScalarSlotKind::Int) {
                        out[usize::from(dst.0)] = ScalarSlotKind::Int;
                        true
                    } else {
                        false
                    }
                }
                Instruction::BinaryF { dst, a, b, .. } => {
                    if not_view(*dst)
                        && req_read(&out, *a, ScalarSlotKind::Float)
                        && req_read(&out, *b, ScalarSlotKind::Float)
                    {
                        out[usize::from(dst.0)] = ScalarSlotKind::Float;
                        true
                    } else {
                        false
                    }
                }
                Instruction::UnaryF { dst, src, .. } => {
                    if not_view(*dst) && req_read(&out, *src, ScalarSlotKind::Float) {
                        out[usize::from(dst.0)] = ScalarSlotKind::Float;
                        true
                    } else {
                        false
                    }
                }
                Instruction::MathExtended { sub_op, operands } => {
                    if let Some((_, dst, src)) = decode_pure_unary_math_f64(*sub_op, operands)
                        && not_view(dst)
                        && req_read(&out, src, ScalarSlotKind::Float)
                    {
                        out[usize::from(dst.0)] = ScalarSlotKind::Float;
                        true
                    } else {
                        false
                    }
                }
                Instruction::Bitwise { op, dst, a, b } => {
                    if not_view(*dst)
                        && req_read(&out, *a, ScalarSlotKind::Int)
                        && (matches!(op, BitwiseOp::Not)
                            || req_read(&out, *b, ScalarSlotKind::Int))
                    {
                        out[usize::from(dst.0)] = ScalarSlotKind::Int;
                        true
                    } else {
                        false
                    }
                }
                Instruction::CmpI { dst, a, b, .. } => {
                    if not_view(*dst)
                        && req_read(&out, *a, ScalarSlotKind::Int)
                        && req_read(&out, *b, ScalarSlotKind::Int)
                    {
                        out[usize::from(dst.0)] = ScalarSlotKind::Bool;
                        true
                    } else {
                        false
                    }
                }
                Instruction::CmpF { dst, a, b, .. } => {
                    if not_view(*dst)
                        && req_read(&out, *a, ScalarSlotKind::Float)
                        && req_read(&out, *b, ScalarSlotKind::Float)
                    {
                        out[usize::from(dst.0)] = ScalarSlotKind::Bool;
                        true
                    } else {
                        false
                    }
                }
                Instruction::Len { dst, arr, .. } => {
                    if not_view(*dst)
                        && matches!(out[usize::from(arr.0)], ScalarSlotKind::ArrayView { .. })
                    {
                        out[usize::from(dst.0)] = ScalarSlotKind::Int;
                        true
                    } else {
                        false
                    }
                }
                Instruction::GetE { dst, arr, idx } => {
                    if not_view(*dst)
                        && req_read(&out, *idx, ScalarSlotKind::Int)
                        && let ScalarSlotKind::ArrayView { elem, .. } = out[usize::from(arr.0)]
                    {
                        out[usize::from(dst.0)] = match elem {
                            ArrayElemKind::Float => ScalarSlotKind::Float,
                            ArrayElemKind::Int => ScalarSlotKind::Int,
                            ArrayElemKind::TaggedValue => ScalarSlotKind::TaggedValue,
                        };
                        true
                    } else {
                        false
                    }
                }
                Instruction::SetE { arr, idx, value } => {
                    if req_read(&out, *idx, ScalarSlotKind::Int)
                        && let ScalarSlotKind::ArrayView {
                            elem,
                            writable: true,
                            ..
                        } = out[usize::from(arr.0)]
                    {
                        match elem {
                            ArrayElemKind::Float => req_read(&out, *value, ScalarSlotKind::Float),
                            ArrayElemKind::Int => req_read(&out, *value, ScalarSlotKind::Int),
                            ArrayElemKind::TaggedValue => false,
                        }
                    } else {
                        false
                    }
                }
                Instruction::MemExtended { sub_op, operands } => {
                    if let Some((list_r, val_r, count_r)) =
                        super::backend::decode_list_fill(*sub_op, operands)
                        && idx + 1 < region_instrs.len()
                        && region_instrs[idx + 1].pc == item.next_pc
                        && req_read(&out, count_r, ScalarSlotKind::Int)
                        && let ScalarSlotKind::ArrayView {
                            view_idx,
                            source_field: None,
                            elem,
                            writable: true,
                            ..
                        } = out[usize::from(list_r.0)]
                        && matches!(
                            view_params.get(usize::from(view_idx)).map(|vp| vp.kind),
                            Some(ViewKind::List { .. } | ViewKind::DynamicArray { .. })
                        )
                    {
                        match elem {
                            ArrayElemKind::Float => req_read(&out, val_r, ScalarSlotKind::Float),
                            ArrayElemKind::Int => req_read(&out, val_r, ScalarSlotKind::Int),
                            ArrayElemKind::TaggedValue => false,
                        }
                    } else {
                        false
                    }
                }
                Instruction::GetF {
                    dst,
                    obj,
                    field_idx,
                } => {
                    if not_view(*dst)
                        && let ScalarSlotKind::RecordView {
                            view_idx: owner_view_idx,
                            param_idx: owner_param_idx,
                            type_id,
                            field_count,
                            writable,
                        } = out[usize::from(obj.0)]
                        && *field_idx < u32::from(field_count)
                        && let Some(fk) = classify_record_field(module, type_id, *field_idx as u16)
                    {
                        let field_slot = *field_idx as u16;
                        let dst_kind_opt = match fk {
                            RecordFieldKind::Scalar(sk) => Some(sk),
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
                                    Some(existing.view_idx)
                                } else if view_params.len() < MAX_JIT_VIEWS {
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
                                    Some(next_idx)
                                } else {
                                    None
                                };
                                derived_idx.map(|view_idx| ScalarSlotKind::ArrayView {
                                    view_idx,
                                    param_idx: owner_param_idx,
                                    source_field: Some((owner_view_idx, field_slot)),
                                    elem,
                                    writable,
                                })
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
                                    Some(existing.view_idx)
                                } else if view_params.len() < MAX_JIT_VIEWS {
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
                                    Some(next_idx)
                                } else {
                                    None
                                };
                                derived_idx.map(|view_idx| ScalarSlotKind::ArrayView {
                                    view_idx,
                                    param_idx: owner_param_idx,
                                    source_field: Some((owner_view_idx, field_slot)),
                                    elem,
                                    writable,
                                })
                            }
                        };
                        if let Some(dst_kind) = dst_kind_opt
                            && resolved_field_kinds[idx].is_none_or(|prev| prev == dst_kind)
                        {
                            resolved_field_kinds[idx] = Some(dst_kind);
                            out[usize::from(dst.0)] = dst_kind;
                            true
                        } else {
                            false
                        }
                    } else {
                        false
                    }
                }
                Instruction::Call {
                    dst,
                    func_id: callee_raw,
                    args,
                } => {
                    if !not_view(*dst) {
                        false
                    } else if let Some(leaf) = item.inline_leaf.as_deref()
                        && leaf.param_reps.len() == usize::from(args.count)
                    {
                        let args_ok = (0..u16::from(args.count)).all(|k| {
                            let arg_reg = Reg(args.start.0.saturating_add(k));
                            req_read(
                                &out,
                                arg_reg,
                                rep_to_slot_kind(leaf.param_reps[usize::from(k)]),
                            )
                        });
                        if args_ok {
                            out[usize::from(dst.0)] = rep_to_slot_kind(leaf.return_rep);
                            true
                        } else {
                            false
                        }
                    } else if item.native_callee.is_none() && item.const_bits.is_some() {
                        if let Some(cf) = facts.get(FunctionId(*callee_raw)) {
                            out[usize::from(dst.0)] = rep_to_slot_kind(cf.return_rep);
                            true
                        } else {
                            false
                        }
                    } else if let Some(nc) = item.native_callee.as_deref()
                        && args.count == 1
                        && nc.callee_view_count > 0
                        && let Some(vp0) = nc.callee_view_params[0]
                        && let Some((owner_reg, resume_pc, step_count)) = sites
                            .ref_call(start_idx + idx)
                            .map(|s| (s.owner_reg, s.ref_pc, (s.call_idx - s.ref_idx + 1) as u8))
                            .or_else(|| {
                                matches!(
                                    out[usize::from(args.start.0)],
                                    ScalarSlotKind::OwnedRecord { .. }
                                        | ScalarSlotKind::ArrayView {
                                            param_idx: LOCAL_OWNED_VIEW_PARAM,
                                            ..
                                        }
                                )
                                .then_some((args.start, item.pc, 1))
                            })
                    {
                        let owner_kind = out[usize::from(owner_reg.0)];
                        let owner_view_opt = match (vp0.kind, owner_kind) {
                            (
                                ViewKind::FixedArray { elem, .. }
                                | ViewKind::List { elem }
                                | ViewKind::DynamicArray { elem },
                                ScalarSlotKind::ArrayView {
                                    view_idx,
                                    param_idx: LOCAL_OWNED_VIEW_PARAM,
                                    elem: owner_elem,
                                    ..
                                },
                            ) if !vp0.writable && vp0.param_idx == 0 => {
                                if owner_elem != elem {
                                    if !local_elem_pinned[usize::from(view_idx)]
                                        && pass3_round < MAX_JIT_VIEWS
                                    {
                                        local_elem_guesses[usize::from(view_idx)] = elem;
                                        local_elem_pinned[usize::from(view_idx)] = true;
                                        restart_for_local_elem = true;
                                        break;
                                    }
                                    None
                                } else {
                                    local_elem_pinned[usize::from(view_idx)] = true;
                                    Some(view_idx)
                                }
                            }
                            (
                                ViewKind::Record {
                                    type_id,
                                    field_count,
                                },
                                ScalarSlotKind::OwnedRecord {
                                    type_id: owner_tid,
                                    field_count: owner_fc,
                                },
                            ) if !vp0.writable
                                && vp0.param_idx == 0
                                && owner_tid == type_id
                                && owner_fc == field_count =>
                            {
                                Some(0xFF)
                            }
                            _ => None,
                        };
                        if let Some(owner_view_idx) = owner_view_opt {
                            let (dst_view_opt, dst_kind_opt) = match nc.callee_return_kind {
                                ScalarSlotKind::ArrayView {
                                    param_idx: LOCAL_OWNED_VIEW_PARAM,
                                    elem,
                                    ..
                                } => {
                                    let dv_opt = if let Some(existing) = call_dst_view_slots[idx] {
                                        Some(existing)
                                    } else if view_params.len() < MAX_JIT_VIEWS {
                                        let next_idx = view_params.len() as u8;
                                        view_params.push(VerifiedArrayViewParam {
                                            param_idx: LOCAL_OWNED_VIEW_PARAM,
                                            view_idx: next_idx,
                                            kind: ViewKind::LocalOwned { elem },
                                            writable: true,
                                        });
                                        local_elem_guesses[usize::from(next_idx)] = elem;
                                        local_elem_pinned[usize::from(next_idx)] = true;
                                        call_dst_view_slots[idx] = Some(next_idx);
                                        Some(next_idx)
                                    } else {
                                        None
                                    };
                                    if let Some(dv) = dv_opt {
                                        for (ri, sk) in out.iter_mut().enumerate() {
                                            if ri != usize::from(dst.0)
                                                && matches!(sk, ScalarSlotKind::ArrayView { view_idx: v, .. } if *v == dv)
                                            {
                                                *sk = ScalarSlotKind::Dead;
                                            }
                                        }
                                        let kind = ScalarSlotKind::ArrayView {
                                            view_idx: dv,
                                            param_idx: LOCAL_OWNED_VIEW_PARAM,
                                            source_field: None,
                                            elem,
                                            writable: true,
                                        };
                                        (Some(dv), Some(kind))
                                    } else {
                                        (None, None)
                                    }
                                }
                                other => (Some(0xFF), Some(other)),
                            };
                            if let (Some(dst_view_idx), Some(dst_kind)) =
                                (dst_view_opt, dst_kind_opt)
                            {
                                let rc = VerifiedRefCall {
                                    owner_reg,
                                    owner_view_idx,
                                    dst_view_idx,
                                    resume_pc,
                                    step_count,
                                };
                                if resolved_ref_calls[idx].is_none_or(|prev| prev == rc) {
                                    resolved_ref_calls[idx] = Some(rc);
                                    if dst_view_idx != 0xFF {
                                        resolved_field_kinds[idx] = Some(dst_kind);
                                    }
                                    out[usize::from(dst.0)] = dst_kind;
                                    true
                                } else {
                                    false
                                }
                            } else {
                                false
                            }
                        } else {
                            false
                        }
                    } else if let Some(nc) = item.native_callee.as_deref()
                        && let Some(cf) = facts.get(FunctionId(*callee_raw))
                        && cf.param_reps.len() == usize::from(args.count)
                    {
                        let cv_count = usize::from(nc.callee_view_count);
                        if nc.callee_is_bridged_tagged {
                            if args.count == 1
                                && req_read(&out, args.start, ScalarSlotKind::TaggedValue)
                            {
                                out[usize::from(dst.0)] = ScalarSlotKind::TaggedValue;
                                true
                            } else {
                                false
                            }
                        } else if cv_count == 0 {
                            let args_ok = (0..u16::from(args.count)).all(|k| {
                                let arg_reg = Reg(args.start.0.saturating_add(k));
                                req_read(
                                    &out,
                                    arg_reg,
                                    rep_to_slot_kind(cf.param_reps[usize::from(k)]),
                                )
                            });
                            if args_ok {
                                out[usize::from(dst.0)] = nc.callee_return_kind;
                                true
                            } else {
                                false
                            }
                        } else {
                            let mut map = [0u8; MAX_JIT_VIEWS];
                            let mut mapped = [false; MAX_JIT_VIEWS];
                            let mut ok = true;
                            for k in 0..u16::from(args.count) {
                                let arg_reg = Reg(args.start.0.saturating_add(k));
                                let rep = cf.param_reps[usize::from(k)];
                                let direct_cv = nc.callee_view_params[..cv_count]
                                    .iter()
                                    .flatten()
                                    .find(|vp| {
                                        !matches!(vp.kind, ViewKind::RecordFieldArray { .. })
                                            && vp.param_idx == k
                                    })
                                    .copied();
                                let Some(cvp) = direct_cv else {
                                    if !is_scalar_rep(rep)
                                        || !req_read(&out, arg_reg, rep_to_slot_kind(rep))
                                    {
                                        ok = false;
                                        break;
                                    }
                                    continue;
                                };
                                let cv_slot = usize::from(cvp.view_idx);
                                if cvp.writable || cv_slot >= cv_count {
                                    ok = false;
                                    break;
                                }
                                let caller_slot_kind = out[usize::from(arg_reg.0)];
                                let matched_v = match (cvp.kind, caller_slot_kind) {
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
                                    ) if c_tid == type_id && c_fc == field_count => Some(caller_v),
                                    (
                                        ViewKind::List { elem },
                                        ScalarSlotKind::ArrayView {
                                            view_idx: caller_v,
                                            elem: c_elem,
                                            ..
                                        },
                                    ) if c_elem == elem
                                        && matches!(
                                            view_params
                                                .get(usize::from(caller_v))
                                                .map(|vp| vp.kind),
                                            Some(
                                                ViewKind::List { .. }
                                                    | ViewKind::RecordFieldArray {
                                                        fixed_len: None,
                                                        ..
                                                    }
                                            )
                                        ) =>
                                    {
                                        Some(caller_v)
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
                                            view_params
                                                .get(usize::from(caller_v))
                                                .map(|vp| vp.kind),
                                            Some(ViewKind::FixedArray { length: cl, .. })
                                                | Some(ViewKind::RecordFieldArray {
                                                    fixed_len: Some(cl),
                                                    ..
                                                }) if cl == length
                                        ) =>
                                    {
                                        Some(caller_v)
                                    }
                                    _ => None,
                                };
                                let Some(caller_v) = matched_v else {
                                    ok = false;
                                    break;
                                };
                                map[cv_slot] = caller_v;
                                mapped[cv_slot] = true;
                            }
                            if ok {
                                // Map or auto-derive child `RecordFieldArray` views needed by callee.
                                for cv in 0..cv_count {
                                    if mapped[cv] {
                                        continue;
                                    }
                                    let Some(cvp) = nc.callee_view_params[cv] else {
                                        ok = false;
                                        break;
                                    };
                                    let ViewKind::RecordFieldArray {
                                        owner_view_idx,
                                        field_idx,
                                        elem,
                                        fixed_len,
                                    } = cvp.kind
                                    else {
                                        ok = false;
                                        break;
                                    };
                                    let parent_cv = usize::from(owner_view_idx);
                                    if cvp.writable || parent_cv >= cv || !mapped[parent_cv] {
                                        ok = false;
                                        break;
                                    }
                                    let caller_owner_v = map[parent_cv];
                                    let Some(caller_parent) =
                                        view_params.get(usize::from(caller_owner_v)).copied()
                                    else {
                                        ok = false;
                                        break;
                                    };
                                    if !matches!(caller_parent.kind, ViewKind::Record { .. }) {
                                        ok = false;
                                        break;
                                    }
                                    let desired_kind = ViewKind::RecordFieldArray {
                                        owner_view_idx: caller_owner_v,
                                        field_idx,
                                        elem,
                                        fixed_len,
                                    };
                                    let derived_v = if let Some(existing) = view_params
                                        .iter()
                                        .find(|vp| vp.kind == desired_kind && !vp.writable)
                                    {
                                        existing.view_idx
                                    } else if view_params.len() < MAX_JIT_VIEWS {
                                        let next_idx = view_params.len() as u8;
                                        view_params.push(VerifiedArrayViewParam {
                                            param_idx: caller_parent.param_idx,
                                            view_idx: next_idx,
                                            kind: desired_kind,
                                            writable: false,
                                        });
                                        next_idx
                                    } else {
                                        ok = false;
                                        break;
                                    };
                                    map[cv] = derived_v;
                                    mapped[cv] = true;
                                }
                            }
                            if ok
                                && mapped[..cv_count].iter().all(|&m| m)
                                && call_view_maps[idx]
                                    .is_none_or(|prev| prev == (map, cv_count as u8))
                            {
                                call_view_maps[idx] = Some((map, cv_count as u8));
                                out[usize::from(dst.0)] = nc.callee_return_kind;
                                true
                            } else {
                                false
                            }
                        }
                    } else {
                        false
                    }
                }
                Instruction::Jmp { .. } => {
                    has_fallthrough = false;
                    branch_succ = item.branch_target.map(|(t, _, _)| t);
                    true
                }
                Instruction::JmpIf { cond, .. } | Instruction::JmpNot { cond, .. } => {
                    let ck = out[usize::from(cond.0)];
                    branch_succ = item.branch_target.map(|(t, _, _)| t);
                    matches!(ck, ScalarSlotKind::Bool | ScalarSlotKind::Int)
                }
                Instruction::JmpCmp { a, b, .. } => {
                    branch_succ = item.branch_target.map(|(t, _, _)| t);
                    req_read(&out, *a, ScalarSlotKind::Int)
                        && req_read(&out, *b, ScalarSlotKind::Int)
                }
                _ => false,
                }
            };
            if !step_ok {
                trace_scan!(stage("scan_dataflow", Some(item.pc)));
                verify_ok = false;
                break;
            }
            let mut surviving = inherited[idx];
            if !item.fused_method_noop {
                if let Some(dst) = osr_instr_def(&item.instr) {
                    surviving.remove(usize::from(dst.0));
                }
                if let Some(dm_idx) = item.direct_method_idx
                    && let super::runtime_bridge::DirectMethodFusion::MapGetUnwrapOr {
                        maybe_reg,
                        ..
                    } = region_direct_methods[usize::from(dm_idx)].fusion
                {
                    surviving.remove(usize::from(maybe_reg));
                }
            }
            let mut prop = |succ: usize| {
                if succ >= total_region_len {
                    return;
                }
                if !visited[succ] {
                    visited[succ] = true;
                    inherited[succ] = surviving;
                    states[succ].copy_from_slice(&out);
                    if !in_wl[succ] {
                        in_wl[succ] = true;
                        wl.push(succ);
                    }
                } else {
                    let mut ch = inherited[succ].merge(surviving);
                    for r in 0..n_regs {
                        let joined = ScalarSlotKind::join(states[succ][r], out[r]);
                        if joined != states[succ][r] {
                            states[succ][r] = joined;
                            ch = true;
                        }
                    }
                    if ch && !in_wl[succ] {
                        in_wl[succ] = true;
                        wl.push(succ);
                    }
                }
            };
            if has_fallthrough {
                prop(idx + 1);
            }
            if let Some(t) = branch_succ {
                prop(t);
            }
        }
        if !restart_for_local_elem {
            break;
        }
        }
        // The emitter lowers the entire body in bytecode order. A skipped
        // instruction has no verified inputs, even if its operands are in
        // range. Only synthetic exits and unreachable code already
        // lowered to cold stubs may lack a reachable predecessor.
        let has_visited_backedge = (0..body_len).any(|rel| {
            visited[rel]
                && !region_instrs[rel].deopt_to_tier0
                && region_instrs[rel]
                    .branch_target
                    .is_some_and(|(_, _, is_back)| is_back)
        });
        if !verify_ok
            || !has_visited_backedge
            || (0..body_len).any(|rel| {
                !visited[rel] && (!has_cold_stubs || !region_instrs[rel].deopt_to_tier0)
            })
        {
            continue 'interval;
        }

        trace_scan!(stage("scan_restore", None));
        // Verify every transfer back to the VM, including a fault before
        // a destination is written and a fuel stop on a taken backedge.
        // An ambiguous word that is live in the enclosing function at `resume`
        // must be seeded from the actual guest register (T6895). Registers
        // provably dead at `resume` in the enclosing function (`!fn_live`) are
        // cleared to `Unknown` at that transfer point so OSR neither clobbers
        // their outer slot nor falsely requires uninitialized loop-local
        // temporaries to match a scalar type before entry.
        let written_regs: List<u16> = (0..n_regs)
            .filter(|&r| written_mask[r])
            .map(|r| r as u16)
            .collect();
        let mut seeds = List::from_elem(ScalarSlotKind::Unknown, n_regs);
        for &(r, kind) in &live_in_scalars {
            seeds[usize::from(r)] = kind;
        }
        let region_total = region_instrs.len();
        let mut resume_indices = [0usize; 3];
        for (idx, item) in region_instrs.iter_mut().enumerate() {
            // Use the same guard classification as the backend. GetF of an
            // already checked array view has no scalar unboxing guard.
            item.resolved_field_kind = resolved_field_kinds[idx];
            item.call_view_map = call_view_maps[idx];
            item.ref_call = resolved_ref_calls[idx];
            loop_has_runtime_ops |= resolved_ref_calls[idx].is_some();
            if !visited[idx] {
                continue;
            }
            let mut resume_len = 0usize;
            item.for_each_deopt_resume_index(idx, region_total, |r| {
                if resume_len < resume_indices.len() {
                    resume_indices[resume_len] = r;
                    resume_len += 1;
                }
            });
            for &resume in &resume_indices[..resume_len] {
                let full_resume_idx = if resume < body_len {
                    start_idx + resume
                } else {
                    let exit = exit_pcs[resume - body_len];
                    let Some(fi) = FullIndex::resolve(&decoded, exit.into()) else {
                        continue 'interval;
                    };
                    fi.get()
                };
                for &wr in &written_regs {
                    let r = usize::from(wr);
                    if !address_taken.contains(r) && !fn_live[full_resume_idx].contains(r) {
                        // Deadness depends only on the resume PC. Filter this
                        // row in place even if multiple branches name it. Live
                        // slots still need the inheritance check on every edge.
                        states[resume][r] = ScalarSlotKind::Unknown;
                        continue;
                    }
                    let kind = states[resume][r];
                    if kind == ScalarSlotKind::Dead {
                        continue 'interval;
                    }
                    if kind == ScalarSlotKind::Unknown || !inherited[resume].contains(r) {
                        continue;
                    }
                    if !kind.is_live_value() || ScalarSlotKind::join(seeds[r], kind) != kind {
                        continue 'interval;
                    }
                    if seeds[r] == ScalarSlotKind::Unknown {
                        seeds[r] = kind;
                        live_in_scalars.push((wr, kind));
                    }
                }
            }
        }

        let mut summary_kinds = List::from_elem(ScalarSlotKind::Unknown, n_regs);
        for (idx, item) in region_instrs.iter_mut().enumerate() {
            if visited[idx] {
                for r in 0..n_regs {
                    summary_kinds[r] = ScalarSlotKind::join(summary_kinds[r], states[idx][r]);
                }
            }
            // Resume filtering and the summary have both consumed this row.
            item.in_slot_kinds = std::mem::take(&mut states[idx]);
        }

        let region = VerifiedScalarRegion {
            func_id,
            register_count: desc.register_count,
            frame_reg_count: desc.register_count,
            inlined_max_frames: 0,
            inlined_max_registers: 0,
            param_count: 0,
            param_reps: List::new(),
            view_params,
            return_rep: ValueRep::TaggedValue,
            returns_unit: true,
            returns_tagged_value: false,
            has_backedge: true,
            has_calls: loop_has_calls,
            has_deopt_ops: true,
            has_runtime_ops: loop_has_runtime_ops,
            has_inline_ref_deref: region_instrs
                .iter()
                .any(|it| !it.deopt_to_tier0 && it.deref_local_src.is_some()),
            slot_kinds: summary_kinds,
            bytecode_digest: fact.bytecode_digest,
            bytecode_len: body.len(),
            instructions: region_instrs,
            pc_to_index: region_pc_to_index,
            direct_methods: region_direct_methods,
        };
        let mut verified = VerifiedOsrLoop {
            entry_pc: decoded[start_idx].0,
            exit_pcs,
            live_in_scalars,
            written_regs,
            region,
        };
        if let Some(head) = join_head {
            if let Some(span) = guarded_span {
                if let Some(tail) = results.get(head + 1)
                    && tail.entry_pc == decoded[span.tail].0
                    && verified.region.instructions.iter().all(|op| {
                        op.deopt_to_tier0
                            || match op.instr {
                                Instruction::Mov { src, .. } => {
                                    op.in_slot_kinds[usize::from(src.0)].is_live_value()
                                }
                                _ => true,
                            }
                    })
                    && guarded_join::Span::permits(&mut verified, &results[head], tail)
                    && span.prune(start_idx, &mut verified.region)
                    && let Some(out) = chains.as_deref_mut()
                {
                    out.push(verified);
                }
                continue;
            }
            // Keep scalar-only entries free of heap guards. An entry already
            // borrowing arrays can append direct views in unused slots. The
            // entire span has proved no writes to their registers. Require
            // the original prefix verbatim, including types and permissions.
            let views = verified.region.view_params.as_slice();
            let prefix = results[head].region.view_params.as_slice();
            if (views.is_empty() || !prefix.is_empty())
                && views.starts_with(prefix)
                && verified.live_in_scalars == results[head].live_in_scalars
                && verified.region.instructions.iter().all(|op| match op.instr {
                    Instruction::Mov { src, .. } => op.in_slot_kinds[usize::from(src.0)].is_live_value(),
                    _ => true,
                })
                && let Some(out) = chains.as_deref_mut()
            {
                out.push(verified);
            }
            continue;
        }
        trace_scan!(finish(true));
        // These are verified static exits. A deferred suffix may contain
        // several runtime ops, but only reachable sites can resume Tier 0.
        #[cfg(feature = "dispatch_samples")]
        for &rel in deferred.iter().rev() {
            if reachable_from_header[rel] {
                trace_scan!(note(Some(verified.entry_pc), "scan_deferred_runtime", Some(decoded[start_idx + rel].0)));
            }
        }
        results.push(verified);
    }

    // Keep dynamic layouts during proposal, then specialize each admitted
    // head and its complete set of alternatives together.
    if route == LoopRoute::Image && complete_targets && let Some(joined) = chains {
        returned::specialize(module, func_id, &decoded, &mut results, joined);
    }

    results
}

#[cfg(test)]
#[path = "../../tests/interpreter/osr_liveness.rs"]
mod osr_liveness;

#[cfg(test)]
#[path = "../../tests/interpreter/jit_reader_scratch.rs"]
mod reader_scratch;
