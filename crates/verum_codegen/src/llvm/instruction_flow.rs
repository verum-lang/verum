//! One bounded instruction-index graph for native block boundaries and reachability.
//! TryBegin contributes its handler edge even when the throwing operation is an
//! indirect call. This is conservative reachability, never proof that a call succeeds.
#[path = "instruction_flow/bare_calls.rs"]
mod bare_calls;
#[path = "instruction_flow/callable.rs"]
pub(super) mod callable;
#[path = "instruction_flow/tables.rs"]
mod tables;
#[path = "instruction_flow/local_tables.rs"]
mod local_tables;
#[path = "instruction_flow/scalar_lists.rs"]
mod scalar_lists;
#[path = "instruction_flow/copied_arrays.rs"]
pub(in crate::llvm) mod copied_arrays;
#[path = "instruction_flow/parameter_fields.rs"]
pub(in crate::llvm) mod parameter_fields;
#[path = "instruction_flow/runtime_arrays.rs"]
pub(in crate::llvm) mod runtime_arrays;
#[path = "instruction_flow/field_transfer.rs"]
pub(in crate::llvm) mod field_transfer;
#[path = "instruction_flow/list_loans.rs"]
pub(in crate::llvm) mod list_loans;
#[path = "instruction_flow/packed.rs"]
mod packed;
#[path = "instruction_flow/selected_reads.rs"]
pub(in crate::llvm) mod selected_reads;
#[path = "instruction_flow/private_reads.rs"]
mod private_reads;
#[path = "instruction_flow/byte_lists.rs"]
pub(in crate::llvm) mod byte_lists;
#[path = "instruction_flow/foreign.rs"]
pub(in crate::llvm) mod foreign;
#[path = "instruction_flow/variant_borrows.rs"]
mod variant_borrows;
#[path = "instruction_flow/integer.rs"]
mod integer;
#[path = "instruction_flow/scalars.rs"]
pub(in crate::llvm) mod scalars;
#[path = "instruction_flow/type_tests.rs"]
pub(super) mod type_tests;

use super::{LlvmLoweringError, Result};
use verum_common::List;
use verum_vbc::{Instruction, VbcModule};

pub(in crate::llvm) struct InstructionFlow {
    pub starts: List<usize>,
    pub reachable: List<bool>,
    pub entry_is_target: bool,
}

pub(in crate::llvm) enum Edges<'a> {
    Next,
    Stop,
    Jump(i32),
    Branch(i32),
    Switch {
        default: i32,
        cases: &'a [(u32, i32)],
    },
}
impl<'a> Edges<'a> {
    pub(in crate::llvm) fn of(instruction: &'a Instruction) -> Self {
        match instruction {
            Instruction::Jmp { offset } => Self::Jump(*offset),
            Instruction::JmpIf { offset, .. }
            | Instruction::JmpNot { offset, .. }
            | Instruction::JmpCmp { offset, .. } => Self::Branch(*offset),
            Instruction::TryBegin { handler_offset } => Self::Branch(*handler_offset),
            Instruction::Switch {
                default_offset,
                cases,
                ..
            } => Self::Switch {
                default: *default_offset,
                cases,
            },
            Instruction::Ret { .. }
            | Instruction::RetV
            | Instruction::TailCall { .. }
            | Instruction::Panic { .. }
            | Instruction::PanicValue { .. }
            | Instruction::PanicAt { .. }
            | Instruction::Trap
            | Instruction::Unreachable
            | Instruction::Throw { .. }
            | Instruction::RethrowException => Self::Stop,
            Instruction::Extended { sub_op, .. }
                if matches!(verum_vbc::instruction::ExtendedSubOpcode::from_byte(*sub_op),
                    Some(verum_vbc::instruction::ExtendedSubOpcode::ProcessExit
                        | verum_vbc::instruction::ExtendedSubOpcode::RethrowException)) =>
            {
                Self::Stop
            }
            _ => Self::Next,
        }
    }
    pub(in crate::llvm) fn successors(&self, pc: usize, count: usize, mut visit: impl FnMut(usize)) -> Result<()> {
        let target = |offset: i32| {
            pc.checked_add_signed(offset as isize)
                .filter(|target| *target <= count)
                .ok_or_else(|| {
                    LlvmLoweringError::unsupported(format!(
                        "native control-flow target is outside the function at instruction {pc}"
                    ))
                })
        };
        match self {
            Self::Next => visit(pc + 1),
            Self::Stop => (),
            Self::Jump(offset) => visit(target(*offset)?),
            Self::Branch(offset) => {
                visit(target(*offset)?);
                visit(pc + 1);
            }
            Self::Switch { default, cases } => {
                visit(target(*default)?);
                for (_, offset) in *cases {
                    visit(target(*offset)?);
                }
            }
        }
        Ok(())
    }
}

/// Exhaustive check for whether `op` overwrites register `target`.
///
/// No wildcard `_ => false` is permitted on `Instruction`: adding a new VBC
/// opcode must classify its written registers here so CFG borrow-tracking
/// passes (`field_borrow_needs_address`, `caller_slot_address_fate`) never
/// leak stale register provenance across register reuse (T5640).
fn overwrites_register(op: &Instruction, target: verum_vbc::Reg) -> bool {
    use crate::llvm::array_storage::operands::{Assignment, Operands};
    use verum_vbc::instruction::{ArithCategory, ArithSubOpcode, Instruction as I};

    match op {
        I::Mov { dst, .. }
        | I::LoadK { dst, .. }
        | I::LoadI { dst, .. }
        | I::LoadF { dst, .. }
        | I::LoadTrue { dst }
        | I::LoadFalse { dst }
        | I::LoadUnit { dst }
        | I::LoadNil { dst }
        | I::LoadSmallI { dst, .. }
        | I::LoadT { dst, .. }
        | I::Exp10 { dst, .. }
        | I::RemQuo { dst, .. }
        | I::ScalarBitcast { dst, .. }
        | I::InitMemory { dst, .. }
        | I::BoundedInteger { dst, .. }
        | I::TypeIdentity { dst, .. }
        | I::TypeInspect { dst, .. }
        | I::TypeLayout { dst, .. }
        | I::TypeResource { dst, .. }
        | I::TargetHasAtomic { dst, .. }
        | I::TargetHasFeature { dst, .. }
        | I::StaticSlotRef { dst, .. }
        | I::ProgramStaticGet { dst, .. }
        | I::CvtIF { dst, .. }
        | I::CvtFI { dst, .. }
        | I::CvtIC { dst, .. }
        | I::CvtCI { dst, .. }
        | I::CvtBI { dst, .. }
        | I::CvtToI { dst, .. }
        | I::CvtToF { dst, .. }
        | I::BinaryI { dst, .. }
        | I::BinaryF { dst, .. }
        | I::BinaryG { dst, .. }
        | I::UnaryI { dst, .. }
        | I::UnaryF { dst, .. }
        | I::Not { dst, .. }
        | I::Bitwise { dst, .. }
        | I::CmpI { dst, .. }
        | I::CmpF { dst, .. }
        | I::CmpG { dst, .. }
        | I::CmpU { dst, .. }
        | I::Call { dst, .. }
        | I::CallM { dst, .. }
        | I::CallG { dst, .. }
        | I::CallV { dst, .. }
        | I::CallR { dst, .. }
        | I::CallClosure { dst, .. }
        | I::CallClosureTyped { dst, .. }
        | I::CallContextMethod { dst, .. }
        | I::NewClosure { dst, .. }
        | I::New { dst, .. }
        | I::NewG { dst, .. }
        | I::NewList { dst, .. }
        | I::NewMap { dst, .. }
        | I::NewSet { dst, .. }
        | I::NewDeque { dst, .. }
        | I::NewRange { dst, .. }
        | I::GetF { dst, .. }
        | I::GetFieldNamed { dst, .. }
        | I::GetE { dst, .. }
        | I::Len { dst, .. }
        | I::ListPop { dst, .. }
        | I::MapGet { dst, .. }
        | I::MapContains { dst, .. }
        | I::SetContains { dst, .. }
        | I::IterNew { dst, .. }
        | I::Iter { dst, .. }
        | I::Clone { dst, .. }
        | I::CloneTyped { dst, .. }
        | I::RetainCopy { dst, .. }
        | I::Ref { dst, .. }
        | I::RefMut { dst, .. }
        | I::RefLocal { dst, .. }
        | I::RefObj { dst, .. }
        | I::RefChecked { dst, .. }
        | I::RefUnsafe { dst, .. }
        | I::Deref { dst, .. }
        | I::DerefWideRef { dst, .. }
        | I::HeapSlot { dst, .. }
        | I::IsVar { dst, .. }
        | I::IsType { dst, .. }
        | I::AsVar { dst, .. }
        | I::GetTag { dst, .. }
        | I::MakeVariant { dst, .. }
        | I::MakeVariantTyped { dst, .. }
        | I::GetVariantData { dst, .. }
        | I::GetVariantDataRef { dst, .. }
        | I::Pack { dst, .. }
        | I::MakePi { dst, .. }
        | I::MakeSigma { dst, .. }
        | I::MakeWitness { dst, .. }
        | I::GenCreate { dst, .. }
        | I::GenNext { dst, .. }
        | I::GenHasNext { dst, .. }
        | I::Spawn { dst, .. }
        | I::Await { dst, .. }
        | I::Select { dst, .. }
        | I::NurseryInit { dst, .. }
        | I::NurserySpawn { dst, .. }
        | I::NurseryGetError { dst, .. }
        | I::GradAccumulate { dst, .. }
        | I::GradStop { dst, .. }
        | I::CtxGet { dst, .. }
        | I::Attenuate { dst, .. }
        | I::ToString { dst, .. }
        | I::Concat { dst, .. }
        | I::CharToStr { dst, .. }
        | I::Pop { dst, .. }
        | I::GetException { dst }
        | I::DiscardException { dst }
        | I::FutureReady { dst, .. }
        | I::FutureGet { dst, .. }
        | I::AsyncNext { dst, .. }
        | I::MetaQuote { dst, .. }
        | I::MetaEval { dst, .. }
        | I::MetaReflect { dst, .. }
        | I::TensorFlashAttention { dst, .. }
        | I::TensorContiguousView { dst, .. }
        | I::RandomU64 { dst }
        | I::RandomFloat { dst, .. }
        | I::GlobalAllocator { dst }
        | I::MemNewId { dst }
        | I::MemAllocTensor { dst, .. }
        | I::PermissionCheckWire { dst, .. }
        | I::PermissionStatsRead { dst, .. }
        | I::PermissionStatsClear { dst }
        | I::GpuAlloc { dst, .. }
        | I::GpuStreamCreate { dst }
        | I::GpuStreamCreateWithPriority { dst, .. }
        | I::GpuStreamCreateNonBlocking { dst }
        | I::GpuStreamQuery { dst, .. }
        | I::GpuStreamGetPriority { dst, .. }
        | I::GpuEventCreate { dst }
        | I::GpuEventCreateWithFlags { dst, .. }
        | I::GpuEventQuery { dst, .. }
        | I::GpuEventElapsed { dst, .. }
        | I::GpuGetDevice { dst }
        | I::GpuGetDeviceCount { dst }
        | I::GpuGetDeviceProperty { dst, .. }
        | I::GpuCanAccessPeer { dst, .. }
        | I::GpuMallocManaged { dst, .. }
        | I::GpuMemGetAttribute { dst, .. }
        | I::GpuGraphCreate { dst }
        | I::GpuGraphEndCapture { dst, .. }
        | I::GpuGraphInstantiate { dst, .. }
        | I::GpuEnumerateDevices { dst, .. }
        | I::TensorArange { dst, .. }
        | I::TensorLinspace { dst, .. }
        | I::TensorRand { dst, .. }
        | I::TensorClone { dst, .. }
        | I::TensorIdentity { dst, .. }
        | I::TensorIndex { dst, .. }
        | I::TensorConcat { dst, .. }
        | I::TensorStack { dst, .. }
        | I::TensorBroadcast { dst, .. }
        | I::TensorSqueeze { dst, .. }
        | I::TensorCmp { dst, .. }
        | I::TensorWhere { dst, .. }
        | I::TensorClamp { dst, .. }
        | I::TensorCast { dst, .. }
        | I::TensorMaskedFill { dst, .. }
        | I::TensorLerp { dst, .. }
        | I::TensorDot { dst, .. }
        | I::TensorConv { dst, .. }
        | I::TensorBatchMatmul { dst, .. }
        | I::TensorEinsum { dst, .. }
        | I::TensorOuter { dst, .. }
        | I::TensorTriSolve { dst, .. }
        | I::TensorCholesky { dst, .. }
        | I::TensorArgmax { dst, .. }
        | I::TensorCumulative { dst, .. }
        | I::TensorSoftmax { dst, .. }
        | I::TensorLayerNorm { dst, .. }
        | I::TensorBatchNorm { dst, .. }
        | I::TensorRmsNorm { dst, .. }
        | I::TensorFft { dst, .. }
        | I::TensorScatter { dst, .. }
        | I::TensorPool { dst, .. }
        | I::TensorArgmin { dst, .. }
        | I::TensorSolve { dst, .. }
        | I::TensorGather { dst, .. }
        | I::TensorPermute { dst, .. }
        | I::TensorDet { dst, .. }
        | I::TensorTrace { dst, .. }
        | I::TensorNorm { dst, .. }
        | I::SyscallLinux { dst, .. }
        | I::Mmap { dst, .. }
        | I::Munmap { dst, .. }
        | I::AtomicLoad { dst, .. }
        | I::AtomicCas { dst, .. }
        | I::IoSubmit { dst, .. }
        | I::IoPoll { dst, .. }
        | I::TlsGet { dst, .. }
        | I::CubicalExtended { dst, .. } => *dst == target,
        I::IterNext { dst, has_next, .. } => *dst == target || *has_next == target,
        I::Unpack { dst_start, count, .. } => {
            target.0 >= dst_start.0 && (target.0 - dst_start.0) < u16::from(*count)
        }
        I::NurseryAwaitAll { success, .. } => *success == target,
        I::GradEnd { grad_out, grad_regs, .. } => {
            *grad_out == target || grad_regs.contains(&target)
        }
        I::GpuGetMemoryInfo { free, total, .. } => *free == target || *total == target,
        I::TensorTopk { values, indices, .. } => *values == target || *indices == target,
        I::TensorQR { q, r, .. } => *q == target || *r == target,
        I::TensorSVD { u, s, vh, .. } => *u == target || *s == target || *vh == target,
        I::TensorLU { p, l, u, .. } => *p == target || *l == target || *u == target,
        I::TensorEig { eigenvalues, eigenvectors, .. }
        | I::TensorEigSymmetric { eigenvalues, eigenvectors, .. } => {
            *eigenvalues == target || *eigenvectors == target
        }
        I::TensorLstsq { x, residuals, rank, s, .. } => {
            *x == target || *residuals == target || *rank == target || *s == target
        }
        I::CbgrExtended { sub_op, operands } => {
            if let Some(decoded) = Operands::for_returned_projection(op) {
                match decoded.assignment {
                    Assignment::Overwrite(dst)
                    | Assignment::Allocate(dst)
                    | Assignment::Move(dst, _) => return dst == target,
                    Assignment::OverwritePair(a, b) => return a == target || b == target,
                    Assignment::OverwriteRange(range) => {
                        return range.iter().any(|dst| dst == target);
                    }
                    Assignment::None => return false,
                }
            }
            if *sub_op == verum_vbc::instruction::CbgrSubOpcode::RefField as u8 {
                return verum_vbc::encoding::decode_reg(operands, &mut 0).ok() == Some(target);
            }
            op.intrinsic_result_type().is_some_and(|(dst, _)| dst == target)
        }
        // Conversions can replace an address or variant without declaring
        // a result type. A malformed payload never certifies a kill, even
        // when a result type can be inferred from the sub-opcode alone.
        I::ArithExtended { sub_op, operands }
            if let Some(kind) = ArithSubOpcode::from_byte(*sub_op)
                && kind.meta().category == ArithCategory::TypeConversions =>
        {
            Operands::arithmetic_conversion(kind, operands)
                .is_some_and(|(dst, _)| dst == target)
        }
        I::MemExtended { .. }
        | I::TextExtended { .. }
        | I::ArithExtended { .. }
        | I::TensorExtended { .. }
        | I::MathExtended { .. }
        | I::SimdExtended { .. }
        | I::CharExtended { .. }
        | I::GpuExtended { .. }
        | I::FfiExtended { .. }
        | I::TimeExtended { .. }
        | I::SysExtended { .. }
        | I::MachExtended { .. }
        | I::SyncExtended { .. }
        | I::Extended { .. }
        | I::LogExtended { .. } => {
            if let Some(decoded) = Operands::for_returned_projection(op) {
                match decoded.assignment {
                    Assignment::Overwrite(dst)
                    | Assignment::Allocate(dst)
                    | Assignment::Move(dst, _) => return dst == target,
                    Assignment::OverwritePair(a, b) => return a == target || b == target,
                    Assignment::OverwriteRange(range) => {
                        return range.iter().any(|dst| dst == target);
                    }
                    Assignment::None => return false,
                }
            }
            op.intrinsic_result_type().is_some_and(|(dst, _)| dst == target)
        }
        I::LocalStorage { .. }
        | I::ProgramStaticSet { .. }
        | I::Nop
        | I::Jmp { .. }
        | I::JmpIf { .. }
        | I::JmpNot { .. }
        | I::JmpCmp { .. }
        | I::Ret { .. }
        | I::RetV
        | I::TailCall { .. }
        | I::SetF { .. }
        | I::SetFieldNamed { .. }
        | I::SetE { .. }
        | I::ListPush { .. }
        | I::MapSet { .. }
        | I::MapInsert { .. }
        | I::DerefMut { .. }
        | I::ChkRef { .. }
        | I::DropRef { .. }
        | I::DropTyped { .. }
        | I::PtrWriteRecord { .. }
        | I::Switch { .. }
        | I::Yield { .. }
        | I::AsyncYield
        | I::NurserySetTimeout { .. }
        | I::NurserySetMaxTasks { .. }
        | I::NurserySetErrorBehavior { .. }
        | I::NurseryEnter { .. }
        | I::NurseryExit { .. }
        | I::NurseryCancel { .. }
        | I::GradBegin { .. }
        | I::GradCheckpoint { .. }
        | I::ProvideContextMethods { .. }
        | I::CtxProvide { .. }
        | I::CtxEnd
        | I::CtxCheckNegative { .. }
        | I::Spec { .. }
        | I::Guard { .. }
        | I::Assert { .. }
        | I::Panic { .. }
        | I::PanicValue { .. }
        | I::PanicAt { .. }
        | I::TakePanic { .. }
        | I::Trap
        | I::DebugTrap
        | I::Assume { .. }
        | I::Prefetch { .. }
        | I::Unreachable
        | I::DebugPrint { .. }
        | I::SetInsert { .. }
        | I::SetRemove { .. }
        | I::Push { .. }
        | I::Throw { .. }
        | I::TryBegin { .. }
        | I::TryEnd
        | I::PushContext { .. }
        | I::PopContext { .. }
        | I::MetaSplice { .. }
        | I::BindMethodReceiver { .. }
        | I::BindProtocolReceiver { .. }
        | I::SetCallWitness { .. }
        | I::SetVariantData { .. }
        | I::PermissionAssert { .. }
        | I::GpuLaunch { .. }
        | I::GpuSync { .. }
        | I::GpuMemcpy { .. }
        | I::GpuStreamDestroy { .. }
        | I::GpuStreamWaitEvent { .. }
        | I::GpuStreamAddCallback { .. }
        | I::GpuEventDestroy { .. }
        | I::GpuEventRecord { .. }
        | I::GpuEventRecordWithFlags { .. }
        | I::GpuEventSynchronize { .. }
        | I::GpuSetDevice { .. }
        | I::GpuEnablePeerAccess { .. }
        | I::GpuDisablePeerAccess { .. }
        | I::GpuDeviceReset { .. }
        | I::GpuSetDeviceFlags { .. }
        | I::GpuMemcpyAsync { .. }
        | I::GpuFree { .. }
        | I::GpuPinMemory { .. }
        | I::GpuUnpinMemory { .. }
        | I::GpuPrefetch { .. }
        | I::GpuMemset { .. }
        | I::GpuMemsetAsync { .. }
        | I::GpuMemcpy2D { .. }
        | I::GpuMemcpy2DAsync { .. }
        | I::GpuMemcpyH2D { .. }
        | I::GpuMemcpyD2H { .. }
        | I::GpuMemcpyD2D { .. }
        | I::GpuMemcpyAsyncH2D { .. }
        | I::GpuMemcpyAsyncD2H { .. }
        | I::GpuMemAdvise { .. }
        | I::GpuPrefetchAsync { .. }
        | I::GpuGraphBeginCapture { .. }
        | I::GpuGraphLaunch { .. }
        | I::GpuGraphDestroy { .. }
        | I::GpuGraphExecDestroy { .. }
        | I::GpuGraphExecUpdate { .. }
        | I::GpuProfileRangeStart { .. }
        | I::GpuProfileRangeEnd
        | I::GpuProfileMarkerPush { .. }
        | I::GpuProfileMarkerPop
        | I::GpuLaunchCooperative { .. }
        | I::GpuLaunchMultiDevice { .. }
        | I::GpuDeviceSync
        | I::AtomicStore { .. }
        | I::AtomicFence { .. }
        | I::TlsSet { .. }
        | I::LoopHint { .. }
        | I::BranchHint { .. }
        | I::PrefetchHint { .. }
        | I::OptBarrier { .. }
        | I::Raw { .. }
        | I::RethrowException => false,
    }
}

/// Follow a variant carrier along the CFG to test whether it reaches `Ret`
/// directly or packed inside an enclosing variant. Bounded identically to
/// `field_borrow_needs_address`.
fn register_reaches_return(
    body: &[Instruction],
    start_pc: usize,
    seed: verum_vbc::Reg,
) -> Result<bool> {
    use verum_vbc::Instruction as I;

    const MAX_ALIAS_STATES: usize = 262_144;
    let start = (start_pc, seed);
    let mut pending = List::from_iter([start]);
    let mut visited = verum_common::Set::from_iter([start]);
    while let Some((pc, live)) = pending.pop() {
        let Some(op) = body.get(pc) else { continue };
        let mut copied_to = None;
        match op {
            I::Ret { value } if *value == live => return Ok(true),
            I::Mov { dst, src } if *src == live => copied_to = Some(*dst),
            I::Attenuate { dst, context, .. } => {
                if *context == live {
                    if *dst != live {
                        copied_to = Some(*dst);
                    }
                } else if *dst == live {
                    continue;
                }
            }
            I::SetVariantData { variant, value, .. } if *value == live => {
                copied_to = Some(*variant);
            }
            I::DropTyped { src, .. } | I::DropRef { src } if *src == live => continue,
            _ if overwrites_register(op, live) => continue,
            _ => {}
        }
        let mut exhausted = false;
        Edges::of(op).successors(pc, body.len(), |next| {
            for reg in std::iter::once(live).chain(copied_to) {
                if !exhausted && visited.insert((next, reg)) {
                    if visited.len() > MAX_ALIAS_STATES {
                        exhausted = true;
                        break;
                    }
                    pending.push((next, reg));
                }
            }
        })?;
        if exhausted {
            return Err(LlvmLoweringError::unsupported("native field-borrow analysis limit"));
        }
    }
    Ok(false)
}

/// Follow this particular field borrow, including copies that survive a write
/// to the original register. A write kills the old value only on its own path.
/// Each reachable (instruction, alias register) pair is queued at most once.
pub(in crate::llvm) fn field_borrow_needs_address(
    body: &[Instruction],
    producer: usize,
    seed: verum_vbc::Reg,
) -> Result<bool> {
    use verum_vbc::Instruction as I;

    const MAX_ALIAS_STATES: usize = 262_144;
    let start = (producer + 1, seed);
    let mut pending = List::from_iter([start]);
    let mut visited = verum_common::Set::from_iter([start]);
    while let Some((pc, live)) = pending.pop() {
        let Some(op) = body.get(pc) else { continue };
        let mut copied_to = None;
        match op {
            I::Ret { value } if *value == live => return Ok(true),
            I::Deref { ref_reg, .. } if *ref_reg == live => return Ok(true),
            I::SetVariantData { variant, value, .. } if *value == live => {
                if register_reaches_return(body, pc + 1, *variant)? {
                    return Ok(true);
                }
            }
            I::Mov { dst, src } if *src == live => copied_to = Some(*dst),
            I::Attenuate { dst, context, .. } => {
                if *context == live {
                    if *dst != live {
                        copied_to = Some(*dst);
                    }
                } else if *dst == live {
                    continue;
                }
            }
            I::CbgrExtended { sub_op, operands }
                if let Ok(Some([dst, src])) = super::super::instruction::place_alias(*sub_op, operands) =>
            {
                if src == live {
                    if dst != live {
                        copied_to = Some(dst);
                    }
                } else if dst == live {
                    continue;
                }
            }
            I::DropTyped { src, .. } | I::DropRef { src } if *src == live => continue,
            _ if overwrites_register(op, live) => continue,
            _ => {}
        }
        let mut exhausted = false;
        Edges::of(op).successors(pc, body.len(), |next| {
            for reg in std::iter::once(live).chain(copied_to) {
                if !exhausted && visited.insert((next, reg)) {
                    if visited.len() > MAX_ALIAS_STATES {
                        exhausted = true;
                        break;
                    }
                    pending.push((next, reg));
                }
            }
        })?;
        if exhausted {
            return Err(LlvmLoweringError::unsupported("native field-borrow analysis limit"));
        }
    }
    Ok(false)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::llvm) enum SlotAddressFate {
    Dropped,
    DerefedHere,
    StoredThrough,
    Returned,
}

/// Follow a call's returned slot-address register along the caller's CFG,
/// killing overwritten registers only on paths that actually overwrite them.
/// Any path that dereferences, stores through, or returns the slot address
/// prevents a caller-side value load; register reuse on the same path does not.
pub(in crate::llvm) fn caller_slot_address_fate(
    body: &[Instruction],
    call_pc: usize,
    seed: verum_vbc::Reg,
) -> SlotAddressFate {
    use verum_vbc::Instruction as I;

    const MAX_ALIAS_STATES: usize = 262_144;
    let start = (call_pc + 1, seed);
    let mut pending = List::from_iter([start]);
    let mut visited = verum_common::Set::from_iter([start]);
    while let Some((pc, live)) = pending.pop() {
        let Some(op) = body.get(pc) else { continue };
        let mut copied_to = None;
        match op {
            I::Deref { ref_reg, .. } if *ref_reg == live => return SlotAddressFate::DerefedHere,
            I::DerefMut { ref_reg, .. } if *ref_reg == live => return SlotAddressFate::StoredThrough,
            I::MemExtended { sub_op, operands }
                if *sub_op == verum_vbc::instruction::MemSubOpcode::Replace as u8 =>
            {
                let mut pos = 0;
                let dst = verum_vbc::encoding::decode_reg(operands, &mut pos).ok();
                let place = verum_vbc::encoding::decode_reg(operands, &mut pos).ok();
                if place == Some(live) {
                    return SlotAddressFate::StoredThrough;
                }
                if dst == Some(live) {
                    continue;
                }
            }
            I::MemExtended { sub_op, operands }
                if *sub_op == verum_vbc::instruction::MemSubOpcode::Swap as u8 =>
            {
                let mut pos = 0;
                let left = verum_vbc::encoding::decode_reg(operands, &mut pos).ok();
                let right = verum_vbc::encoding::decode_reg(operands, &mut pos).ok();
                if left == Some(live) || right == Some(live) {
                    return SlotAddressFate::StoredThrough;
                }
            }
            I::MemExtended { sub_op, operands }
                if *sub_op == verum_vbc::instruction::MemSubOpcode::DerefMutRaw as u8 =>
            {
                if verum_vbc::encoding::decode_reg(operands, &mut 0).ok() == Some(live) {
                    return SlotAddressFate::StoredThrough;
                }
            }
            I::MemExtended { sub_op, operands }
                if matches!(
                    verum_vbc::instruction::MemSubOpcode::from_byte(*sub_op),
                    Some(
                        verum_vbc::instruction::MemSubOpcode::RawStoreU8
                            | verum_vbc::instruction::MemSubOpcode::RawStoreI32
                            | verum_vbc::instruction::MemSubOpcode::RawStoreI64
                    )
                ) =>
            {
                let mut pos = 0;
                let _ = verum_vbc::encoding::decode_reg(operands, &mut pos);
                if verum_vbc::encoding::decode_reg(operands, &mut pos).ok() == Some(live) {
                    return SlotAddressFate::StoredThrough;
                }
            }
            I::MemExtended { sub_op, operands }
                if *sub_op == verum_vbc::instruction::MemSubOpcode::DerefScalarRef as u8 =>
            {
                let mut pos = 0;
                let dst = verum_vbc::encoding::decode_reg(operands, &mut pos).ok();
                let src = verum_vbc::encoding::decode_reg(operands, &mut pos).ok();
                if src == Some(live) {
                    return SlotAddressFate::DerefedHere;
                }
                if dst == Some(live) {
                    continue;
                }
            }
            I::Ret { value } if *value == live => return SlotAddressFate::Returned,
            I::Mov { dst, src } if *src == live => {
                if *dst != live {
                    copied_to = Some(*dst);
                }
            }
            I::Attenuate { dst, context, .. } => {
                if *context == live {
                    if *dst != live {
                        copied_to = Some(*dst);
                    }
                } else if *dst == live {
                    continue;
                }
            }
            I::CbgrExtended { sub_op, operands }
                if let Ok(Some([dst, src])) = super::super::instruction::place_alias(*sub_op, operands) =>
            {
                if src == live {
                    if dst != live {
                        copied_to = Some(dst);
                    }
                } else if dst == live {
                    continue;
                }
            }
            I::DropTyped { src, .. } | I::DropRef { src } if *src == live => continue,
            _ if overwrites_register(op, live) => continue,
            _ => {}
        }
        let mut exhausted = false;
        let step = Edges::of(op).successors(pc, body.len(), |next| {
            for reg in std::iter::once(live).chain(copied_to) {
                if !exhausted && visited.insert((next, reg)) {
                    if visited.len() > MAX_ALIAS_STATES {
                        exhausted = true;
                        break;
                    }
                    pending.push((next, reg));
                }
            }
        });
        if exhausted || step.is_err() {
            return SlotAddressFate::DerefedHere;
        }
    }
    SlotAddressFate::Dropped
}

/// Start and exclusive end of the typed drops in each exceptional rethrow
/// prefix. The bytecode validator enforces the single exceptional entry.
pub(in crate::llvm) fn unwind_cleanup_ranges(body: &[Instruction]) -> verum_common::Map<usize, usize> {
    let handler_entries: verum_common::Set<_> = body.iter().enumerate()
        .filter_map(|(pc, op)| match op {
            Instruction::TryBegin { handler_offset } => pc.checked_add_signed(*handler_offset as isize),
            _ => None,
        })
        .collect();
    let mut ranges = verum_common::Map::new();
    let mut first_drop = None;
    for (pc, instruction) in body.iter().enumerate() {
        if matches!(instruction, Instruction::DropTyped { .. }) {
            first_drop.get_or_insert(pc);
        } else if let Some(start) = first_drop.take()
            && matches!(instruction, Instruction::RethrowException)
            && handler_entries.contains(&start)
        {
            ranges.insert(start, pc);
        }
    }
    ranges
}

pub(in crate::llvm) fn has_linear_fallthrough(body: &[Instruction]) -> bool {
    let Some((last, prefix)) = body.split_last() else { return false };
    prefix.iter().all(|op| matches!(Edges::of(op), Edges::Next))
        && matches!(Edges::of(last), Edges::Next | Edges::Stop)
}

impl InstructionFlow {
    /// One instruction may end the same lexical provide on several mutually
    /// exclusive paths. Intern the active scopes so each reachable program
    /// counter is visited once, even with loops or deeply nested providers.
    pub fn check_context_scopes(&self, instructions: &[Instruction]) -> Result<()> {
        if !instructions.iter().any(|op| matches!(op, Instruction::CtxEnd)) {
            return Ok(());
        }
        let count = instructions.len();
        let mut entries = List::from_elem(None, self.reachable.len());
        let mut pending = List::from_iter([0usize]);
        let mut parents = List::from_iter([0usize]);
        let mut scopes = verum_common::Map::new();
        entries[0] = Some(0usize);
        while let Some(pc) = pending.pop() {
            if pc == count { continue; }
            let incoming = entries[pc]
                .ok_or_else(|| LlvmLoweringError::internal("queued context entry"))?;
            let active = match &instructions[pc] {
                Instruction::CtxProvide { ctx_type, .. }
                | Instruction::ProvideContextMethods { ctx_type, .. } => {
                    *scopes.entry((incoming, *ctx_type)).or_insert_with(|| {
                        let id = parents.len();
                        parents.push(incoming);
                        id
                    })
                }
                Instruction::CtxEnd if incoming == 0 => return Err(
                    LlvmLoweringError::unsupported(format!("CtxEnd without a reachable CtxProvide at instruction {pc}"))
                ),
                Instruction::CtxEnd => parents[incoming],
                _ => incoming,
            };
            let mut mismatch = None;
            Edges::of(&instructions[pc]).successors(pc, count, |next| {
                match entries[next] {
                    Some(previous) if previous != active => mismatch = Some(next),
                    Some(_) => (),
                    None => {
                        entries[next] = Some(active);
                        pending.push(next);
                    }
                }
            })?;
            if let Some(next) = mismatch {
                return Err(LlvmLoweringError::unsupported(format!(
                    "incompatible lexical context scopes reach instruction {next}"
                )));
            }
        }
        Ok(())
    }

    /// Propagate facts through the same reachable blocks used by the emitter.
    /// Recovery has a separate entry state: the throwing instruction can be
    /// anywhere inside the protected body.
    pub(in crate::llvm) fn propagate<State: Clone>(
        &self,
        instructions: &[Instruction],
        entry: State,
        recovery: &State,
        visit: impl FnMut(std::ops::Range<usize>, &mut State),
        merge: impl FnMut(&mut State, &State) -> bool,
    ) -> Result<()> {
        self.propagate_inputs(instructions, entry, recovery, visit, merge).map(drop)
    }

    fn reachable_block(&self, block: usize, count: usize) -> std::ops::Range<usize> {
        let start = self.starts[block];
        let limit = self.starts.get(block + 1).copied().unwrap_or(count);
        start..(start..limit).find(|&pc| !self.reachable[pc]).unwrap_or(limit)
    }

    /// Keep final entry states for proofs that cannot publish a result during
    /// an intermediate visit. An unreached block has no entry, even if State
    /// itself represents missing evidence on some reachable predecessor.
    fn propagate_inputs<State: Clone>(
        &self,
        instructions: &[Instruction],
        entry: State,
        recovery: &State,
        mut visit: impl FnMut(std::ops::Range<usize>, &mut State),
        mut merge: impl FnMut(&mut State, &State) -> bool,
    ) -> Result<List<Option<State>>> {
        let mut entries = List::from_iter(self.starts.iter().map(|_| None));
        entries[0] = Some(entry);
        let mut pending = List::from_iter([0usize]);
        let mut queued = List::from_elem(false, self.starts.len());
        queued[0] = true;
        while let Some(block) = pending.pop() {
            queued[block] = false;
            let mut state = entries[block]
                .clone()
                .ok_or_else(|| LlvmLoweringError::internal("reachable incoming edge"))?;
            let range = self.reachable_block(block, instructions.len());
            if range.is_empty() { continue; }
            let last = range.end - 1;
            visit(range, &mut state);
            let handler = match instructions[last] {
                Instruction::TryBegin { handler_offset } => last.checked_add_signed(handler_offset as isize),
                _ => None,
            };
            Edges::of(&instructions[last]).successors(last, instructions.len(), |next| {
                let Ok(successor) = self.starts.binary_search(&next) else { return };
                let offered = if handler == Some(next) { recovery } else { &state };
                let changed = if let Some(previous) = &mut entries[successor] {
                    merge(previous, offered)
                } else {
                    entries[successor] = Some(offered.clone());
                    true
                };
                if changed && !queued[successor] {
                    queued[successor] = true;
                    pending.push(successor);
                }
            })?;
        }
        Ok(entries)
    }

}

/// CFG-proven variant tag fact for a register at a specific `AsVar` /
/// `GetVariantData` instruction, derived strictly from dominating `IsVar`
/// branch edges across all reachable predecessors.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::llvm) enum ProvenVariantTag {
    /// Every reachable path reached this instruction through the TRUE edge of `IsVar(v, tag)`.
    Is(u32),
    /// Every reachable path reached this instruction through the FALSE edge of `IsVar(v, tag)`.
    IsNot(u32),
}

impl InstructionFlow {
    /// Compute edge-sensitive proven variant tags for `AsVar` and `GetVariantData`
    /// instructions using the same reachable block CFG as LLVM lowering.
    ///
    /// A join of distinct or unknown incoming facts drops to unknown, so an `Err`
    /// branch or merged block can never inherit the `Ok` arm's type (T1441 / T5577).
    pub(in crate::llvm) fn proven_variant_tags(
        &self,
        instructions: &[Instruction],
    ) -> Result<verum_common::Map<usize, ProvenVariantTag>> {
        use crate::llvm::array_storage::operands::{Assignment, Operands};
        use verum_common::Map;

        if !instructions
            .iter()
            .any(|op| matches!(op, Instruction::AsVar { .. } | Instruction::GetVariantData { .. }))
        {
            return Ok(Map::new());
        }

        #[derive(Clone, Copy, PartialEq, Eq)]
        enum TagFact {
            Known(ProvenVariantTag),
            Unknown,
        }

        // The first test of a short-circuit conjunction can reach the
        // join either unchanged or replaced by the second test on a path
        // where the first was true. At that join truth still proves the
        // first tag, but falsity no longer excludes it.
        #[derive(Clone, Copy, PartialEq, Eq)]
        struct Guard {
            variant: u16,
            tag: u32,
            exact: bool,
        }

        #[derive(Clone, Default)]
        struct TagState {
            tags: Map<u16, TagFact>,
            conds: Map<u16, Guard>,
        }

        fn kill_reg(state: &mut TagState, reg: u16) {
            state.tags.remove(&reg);
            state.conds.retain(|&cond, guard| cond != reg && guard.variant != reg);
        }

        fn step_instruction(state: &mut TagState, op: &Instruction) {
            match op {
                Instruction::IsVar { dst, value, tag } => {
                    kill_reg(state, dst.0);
                    if dst != value {
                        state.conds.insert(dst.0, Guard {
                            variant: value.0, tag: *tag, exact: true,
                        });
                    }
                }
                Instruction::Mov { dst, src } => {
                    let carried = state.tags.get(&src.0).copied();
                    kill_reg(state, dst.0);
                    if let Some(fact) = carried {
                        state.tags.insert(dst.0, fact);
                    }
                }
                Instruction::AsVar { dst, .. } => {
                    kill_reg(state, dst.0);
                }
                Instruction::SetVariantData { variant, .. } => {
                    kill_reg(state, variant.0);
                }
                Instruction::Jmp { .. }
                | Instruction::JmpIf { .. }
                | Instruction::JmpNot { .. }
                | Instruction::JmpCmp { .. }
                | Instruction::Ret { .. }
                | Instruction::RetV
                | Instruction::Throw { .. }
                | Instruction::Nop
                | Instruction::TryBegin { .. }
                | Instruction::TryEnd => {}
                other => match Operands::for_returned_projection(other) {
                    Some(decoded) => match decoded.assignment {
                        Assignment::None => {}
                        Assignment::Overwrite(dst) | Assignment::Allocate(dst) => {
                            kill_reg(state, dst.0);
                        }
                        Assignment::OverwritePair(a, b) => {
                            kill_reg(state, a.0);
                            kill_reg(state, b.0);
                        }
                        Assignment::OverwriteRange(range) => {
                            for reg in range.iter() {
                                kill_reg(state, reg.0);
                            }
                        }
                        Assignment::Move(dst, src) => {
                            let carried = state.tags.get(&src.0).copied();
                            kill_reg(state, dst.0);
                            if let Some(fact) = carried {
                                state.tags.insert(dst.0, fact);
                            }
                        }
                    },
                    None => {
                        // Conservative fallback for instructions whose register
                        // writes are not decoded by `Operands`.
                        state.tags.clear();
                        state.conds.clear();
                    }
                },
            }
        }

        fn merge_state(previous: &mut TagState, offered: &TagState) -> bool {
            // Intersect implications before dropping unconditional tag facts.
            // An unrelated incoming value cannot certify either branch.
            let implies = |state: &TagState, g: Guard| {
                state.tags.get(&g.variant) == Some(&TagFact::Known(ProvenVariantTag::Is(g.tag)))
            };
            let old = std::mem::take(&mut previous.conds);
            let mut guards = Map::new();
            for (&cond, &guard) in &old {
                if let Some(other) = offered.conds.get(&cond)
                    && (guard.variant, guard.tag) == (other.variant, other.tag)
                {
                    guards.insert(cond, Guard { exact: guard.exact && other.exact, ..guard });
                } else if implies(offered, guard) {
                    guards.insert(cond, Guard { exact: false, ..guard });
                }
            }
            for (&cond, &guard) in &offered.conds {
                if !guards.contains_key(&cond) && implies(previous, guard) {
                    guards.insert(cond, Guard { exact: false, ..guard });
                }
            }
            let mut changed = guards != old;
            previous.conds = guards;
            for (reg, fact) in previous.tags.iter_mut() {
                if *fact == TagFact::Unknown {
                    continue;
                }
                if offered.tags.get(reg) != Some(fact) {
                    *fact = TagFact::Unknown;
                    changed = true;
                }
            }
            for (&reg, _) in &offered.tags {
                if !previous.tags.contains_key(&reg) {
                    previous.tags.insert(reg, TagFact::Unknown);
                    changed = true;
                }
            }
            changed
        }

        let mut entries: List<Option<TagState>> = self.starts.iter().map(|_| None).collect();
        if entries.is_empty() {
            return Ok(Map::new());
        }
        entries[0] = Some(TagState::default());
        let mut pending = List::from_iter([0usize]);
        let mut queued = List::from_elem(false, self.starts.len());
        queued[0] = true;

        while let Some(block) = pending.pop() {
            queued[block] = false;
            let mut state = entries[block]
                .clone()
                .ok_or_else(|| LlvmLoweringError::internal("reachable incoming edge"))?;
            let start = self.starts[block];
            let limit = self.starts.get(block + 1).copied().unwrap_or(instructions.len());
            let end = (start..limit).find(|&pc| !self.reachable[pc]).unwrap_or(limit);
            if start == end {
                continue;
            }
            for pc in start..end {
                step_instruction(&mut state, &instructions[pc]);
            }
            let last = end - 1;
            let handler = match instructions[last] {
                Instruction::TryBegin { handler_offset } => {
                    last.checked_add_signed(handler_offset as isize)
                }
                _ => None,
            };
            let branch_refinement = match instructions[last] {
                Instruction::JmpIf { cond, offset } => state.conds.get(&cond.0).copied().map(
                    |guard| (guard, last.checked_add_signed(offset as isize), true),
                ),
                Instruction::JmpNot { cond, offset } => state.conds.get(&cond.0).copied().map(
                    |guard| (guard, last.checked_add_signed(offset as isize), false),
                ),
                _ => None,
            };

            Edges::of(&instructions[last]).successors(last, instructions.len(), |next| {
                let Ok(successor) = self.starts.binary_search(&next) else {
                    return;
                };
                let offered = if handler == Some(next) {
                    TagState::default()
                } else {
                    let mut edge_state = state.clone();
                    if let Some((guard, taken, taken_is_true)) = branch_refinement {
                        let Guard { variant, tag, exact } = guard;
                        let is_taken = taken == Some(next);
                        let is_fallthrough = next == last + 1;
                        if is_taken != is_fallthrough && (is_taken == taken_is_true || exact) {
                            let proven = if is_taken == taken_is_true {
                                ProvenVariantTag::Is(tag)
                            } else {
                                ProvenVariantTag::IsNot(tag)
                            };
                            edge_state.tags.insert(variant, TagFact::Known(proven));
                        }
                    }
                    edge_state
                };
                let changed = if let Some(previous) = &mut entries[successor] {
                    merge_state(previous, &offered)
                } else {
                    entries[successor] = Some(offered);
                    true
                };
                if changed && !queued[successor] {
                    queued[successor] = true;
                    pending.push(successor);
                }
            })?;
        }

        let mut out = Map::new();
        for (block, entry) in entries.into_iter().enumerate() {
            let Some(mut state) = entry else { continue };
            let start = self.starts[block];
            let limit = self.starts.get(block + 1).copied().unwrap_or(instructions.len());
            let end = (start..limit).find(|&pc| !self.reachable[pc]).unwrap_or(limit);
            for pc in start..end {
                match &instructions[pc] {
                    Instruction::AsVar { value, .. } => {
                        if let Some(TagFact::Known(proven)) = state.tags.get(&value.0).copied() {
                            out.insert(pc, proven);
                        }
                    }
                    Instruction::GetVariantData { variant, .. } => {
                        if let Some(TagFact::Known(proven)) = state.tags.get(&variant.0).copied() {
                            out.insert(pc, proven);
                        }
                    }
                    _ => {}
                }
                step_instruction(&mut state, &instructions[pc]);
            }
        }
        Ok(out)
    }

    pub fn build(module: &VbcModule, instructions: &[Instruction]) -> Result<Self> {
        let mut starts = List::new();
        let mut reachable = List::new();
        let count = instructions
            .len()
            .checked_add(1)
            .ok_or_else(|| LlvmLoweringError::unsupported("native instruction count overflow"))?;
        for storage in [&mut starts, &mut reachable] {
            storage.try_reserve_exact(count).map_err(|_| {
                LlvmLoweringError::unsupported("native control-flow allocation limit")
            })?;
        }
        starts.resize(count, false);
        reachable.resize(count, false);
        starts[0] = true;
        let mut entry_is_target = false;
        // Validate every structural target, including dead instructions. Being
        // unreachable does not make malformed bytecode admissible.
        for (pc, instruction) in instructions.iter().enumerate() {
            let edges = Edges::of(instruction);
            if !matches!(edges, Edges::Next) {
                edges.successors(pc, instructions.len(), |target| {
                    starts[target] = true;
                })?;
                if pc + 1 < instructions.len() {
                    starts[pc + 1] = true;
                }
            }
        }
        let mut pending = List::new();
        pending
            .try_reserve_exact(count)
            .map_err(|_| LlvmLoweringError::unsupported("native control-flow allocation limit"))?;
        pending.push(0);
        reachable[0] = true;
        while let Some(pc) = pending.pop() {
            let Some(instruction) = instructions.get(pc) else {
                continue;
            };
            if let Instruction::NewClosure {
                func_id,
                captures,
                capture_types,
                lexical_types,
                ..
            } = instruction
                && crate::llvm::instruction::native_capture_admission(
                    module, *func_id,
                    capture_types.as_deref(),
                    captures.len(),
                    lexical_types,
                )
                .is_err()
            {
                // The emitter runs this same admission before allocation and
                // terminates the path with its executable refusal. A surrounding
                // TryBegin has already contributed the exceptional successor.
                continue;
            }
            // Shared unspecialized generic templates can remain reachable alongside
            // their concrete specializations. Operations that require a concrete
            // type witness unconditionally emit an executable runtime refusal and
            // `unreachable`, so their fallthrough instructions cannot run.
            match instruction {
                // Use the same staged receiver/argument check as body
                // discovery. A branch to the successor is still traversed.
                Instruction::CallM { .. }
                    if verum_vbc::reachability::native_open_method_witness(
                        &instructions[..pc],
                        |target| starts[target],
                    ) =>
                {
                    continue;
                }
                Instruction::TypeLayout {
                    type_ref, property, ..
                } if verum_vbc::type_layout::query(module, type_ref, *property).is_none() => {
                    continue;
                }
                Instruction::LoadT { type_ref, .. } if type_ref.is_generic() => {
                    continue;
                }
                Instruction::InitMemory { type_ref, .. }
                    if type_ref.is_generic()
                        && verum_vbc::type_layout::storage_init_layout(module, type_ref)
                            .ok()
                            .flatten()
                            .is_none() =>
                {
                    continue;
                }
                _ => {}
            }
            Edges::of(instruction).successors(pc, instructions.len(), |next| {
                entry_is_target |= next == 0;
                if !reachable[next] {
                    reachable[next] = true;
                    pending.push(next);
                }
            })?;
        }
        Ok(Self {
            starts: starts
                .into_iter()
                .enumerate()
                .filter_map(|(pc, start)| (start && reachable[pc]).then_some(pc))
                .collect(),
            reachable,
            entry_is_target,
        })
    }
}

#[cfg(test)]
#[path = "../../tests/llvm/instruction_flow.rs"]
mod tests;

#[cfg(test)]
#[path = "../../tests/llvm/returned_projections.rs"]
mod returned_projections;
