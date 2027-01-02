#![allow(missing_docs)]
//! Compact, Verum-owned verified baseline JIT prototype (T6607).
//!
//! Design boundaries (matching T6607 acceptance criteria):
//! - Zero external compiler/JIT dependencies (no Cranelift, no embedded LLVM).
//! - Default-OFF (`JitPolicy::Disabled`); explicit opt-in required
//!   (`VERUM_BASELINE_JIT=1` or explicit `InterpreterConfig::jit_policy`).
//! - Consumes ONLY verified [`TypedExecutionFacts`] + canonical VBC bytecode
//!   decoding via [`verify_scalar_region_with_callees`].
//! - Explicit inputs, exits, backedge fuel budget, exact recoverable VBC PC
//!   maps, W^X host permission enforcement, deterministic `munmap` on `Drop`,
//!   and lossless Tier-0 interpreter fallback/deopt on rejection or cold ops.

#[cfg(test)]
#[path = "../../tests/interpreter/jit_body_admission.rs"]
mod body_admission;

#[cfg(test)]
#[path = "../../tests/interpreter/jit_osr_chain.rs"]
mod osr_chain;

#[cfg(test)]
#[path = "../../tests/interpreter/jit_osr_guarded_join.rs"]
mod osr_guarded_join;

#[cfg(test)]
#[path = "../../tests/interpreter/jit_osr_resumes.rs"]
mod osr_resumes;

pub mod aarch64;
pub mod backend;
mod block_facts;
pub(crate) mod borrowed_calls;
pub(crate) mod borrowed_run;
#[cfg(test)]
#[path = "../../tests/interpreter/jit_borrowed_execution.rs"]
mod jit_borrowed_execution;
#[cfg(test)]
#[path = "../../tests/interpreter/jit_borrowed_aarch64.rs"]
mod jit_borrowed_aarch64;
pub mod exec_mem;
mod index_ranges;
mod liveness;
#[cfg(feature = "dispatch_samples")]
mod osr_samples;
pub mod runtime_bridge;
pub mod verify;
pub mod x86_64;

pub use backend::{
    host_native_arch, host_supports_native_jit, EmittedCode, NativeArch, PcMapEntry, X86CallingConv,
};
#[cfg(feature = "dispatch_samples")]
pub use osr_samples::{AdmissionSample, FunctionExitBreakdown, OsrExits, OsrSample, OsrSamples};
pub use runtime_bridge::RuntimeBridgeStats;

use crate::instruction::Reg;
use crate::interpreter::{Interpreter, InterpreterError, InterpreterResult, InterpreterState};
use crate::module::{FunctionId, VbcModule};
use crate::typed_facts::{TypedExecutionFacts, ValueRep};
use crate::value::Value;
use backend::{
    STATUS_DEOPT_TO_TIER0, STATUS_DIVISION_BY_ZERO, STATUS_FUEL_EXHAUSTED, STATUS_NORMAL_RETURN,
    STATUS_RUNTIME_ERROR,
};
use exec_mem::{ExecCodeArena, ExecCodeBuffer, ExecMemError};
use std::mem::MaybeUninit;
use std::sync::{Arc, Weak};
use std::time::Instant;
use verify::{
    CalleeResolution, JitRejectReason, MAX_JIT_VIEWS, ScalarSlotKind, VerifiedArrayViewParam,
    VerifiedNativeCall, VerifiedOsrLoop, VerifiedScalarRegion,
    verify_scalar_region_with_callees,
};
use verum_common::{List, Map, Text};

/// Maximum call-graph compilation nesting depth for direct native scalar calls.
const MAX_CALLEE_COMPILE_DEPTH: usize = 4;

/// Inline stack window for zero-allocation native execution (`<= MAX_JIT_REGISTERS`).
const STACK_REG_WINDOW: usize = verify::MAX_JIT_REGISTERS as usize;

type RegisterWindow = [MaybeUninit<i64>; STACK_REG_WINDOW];
const EMPTY_WINDOW: RegisterWindow = [MaybeUninit::uninit(); STACK_REG_WINDOW];

/// Bound shared storage before selecting the dense or sparse initializer.
#[inline]
fn register_prefix(
    storage: &mut RegisterWindow,
    count: u16,
) -> InterpreterResult<&mut [MaybeUninit<i64>]> {
    let len = usize::from(count).max(1);
    let Some(prefix) = storage.get_mut(..len) else {
        return Err(InterpreterError::InvalidBytecode {
            pc: 0,
            message: format!("JIT register count {count} exceeds {STACK_REG_WINDOW}"),
        });
    };
    Ok(prefix)
}

/// Sparse OSR live-ins and the explicit snapshot API keep a zeroed window.
#[inline]
fn register_window(storage: &mut RegisterWindow, count: u16) -> InterpreterResult<&mut [i64]> {
    let prefix = register_prefix(storage, count)?;
    Ok(prefix.write_copy_of_slice(&[0; STACK_REG_WINDOW][..prefix.len()]))
}

/// Execution policy controlling whether native JIT compilation is permitted.
/// Always defaults to [`JitPolicy::Disabled`] — never default-on.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum JitPolicy {
    /// Portable Tier-0 interpreter only (default).
    #[default]
    Disabled,
    /// Permit Verum-owned native baseline execution for verified scalar regions,
    /// falling back cleanly to Tier-0 whenever verification or host W^X fails.
    AllowNative,
}

/// Errors returned when compiling a function with the baseline JIT.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum JitCompileError {
    PolicyDisabled,
    BranchOutOfRange {
        source_word: usize,
        target_word: usize,
        bits: u8,
    },
    CodeTooLarge {
        words: usize,
    },
    Rejected(JitRejectReason),
    ExecMem(ExecMemError),
}

impl std::fmt::Display for JitCompileError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::PolicyDisabled => write!(f, "baseline JIT disabled by JitPolicy::Disabled"),
            Self::BranchOutOfRange {
                source_word,
                target_word,
                bits,
            } => write!(
                f,
                "AArch64 branch from word {source_word} to {target_word} exceeds signed imm{bits}"
            ),
            Self::CodeTooLarge { words } => {
                write!(f, "AArch64 code of {words} words exceeds the PC map offset range")
            }
            Self::Rejected(r) => write!(f, "region rejected by verifier: {r}"),
            Self::ExecMem(e) => write!(f, "executable memory allocation failed: {e}"),
        }
    }
}

impl std::error::Error for JitCompileError {}

/// Native execution outcome for a compiled verified scalar region.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NativeExit {
    /// Function returned normally with an unboxed scalar result.
    Returned { value: i64, remaining_fuel: u64 },
    /// Backedge fuel hit zero at exact recoverable `vbc_pc` with full live
    /// register snapshot ready for Tier-0 resumption.
    FuelExhausted { vbc_pc: u32, regs: List<i64> },
    /// Division or remainder by zero at exact recoverable `vbc_pc`.
    DivisionByZero { vbc_pc: u32, regs: List<i64> },
    /// Cold exit to Tier-0 at an unsupported/effectful instruction (`vbc_pc`)
    /// or non-zero status from a pure callee, with full live register snapshot.
    DeoptToTier0 {
        vbc_pc: u32,
        regs: List<i64>,
        remaining_fuel: u64,
    },
}

/// Combined outcome of [`execute_or_fallback`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum JitExecutionOutcome {
    Native {
        exit: NativeExit,
        compile_ns: u64,
        code_bytes: usize,
        mapped_bytes: usize,
    },
    PortableFallback {
        value: Value,
        reason: Text,
    },
}

/// Compiled, W^X-sealed native scalar region with exact PC map and safe `Drop`.
pub struct CompiledScalarRegion {
    region: VerifiedScalarRegion,
    buffer: ExecCodeBuffer,
    pc_map: List<PcMapEntry>,
    compile_ns: u64,
}

/// Validated borrowed `List<T>` backing descriptor passed into [`JitEntryFn`].
/// Layout is pinned `#[repr(C)]`: `[0..8] = data (*mut u64)`, `[8..16] = len (u64)`.
#[repr(C)]
#[derive(Debug, Clone, Copy, Default)]
pub struct JitArrayView {
    pub data: *mut u64,
    pub len: u64,
}

type JitEntryFn = unsafe extern "C" fn(
    regs: *mut i64,
    fuel: *mut u64,
    out_val: *mut i64,
    deopt_pc: *mut u32,
    views: *mut JitArrayView,
    retired: *mut u64,
    ctx: *mut core::ffi::c_void,
) -> u32;

fn emit_host_region(
    region: &VerifiedScalarRegion,
    metered: bool,
) -> Result<EmittedCode, JitCompileError> {
    #[cfg(target_arch = "aarch64")]
    {
        aarch64::emit_region(region, metered)
    }
    #[cfg(target_arch = "x86_64")]
    {
        Ok(x86_64::emit_region(region, metered))
    }
    #[cfg(not(any(target_arch = "aarch64", target_arch = "x86_64")))]
    {
        let _ = (region, metered);
        Err(JitCompileError::ExecMem(ExecMemError::UnsupportedTarget(
            format!("{}-{}", std::env::consts::ARCH, std::env::consts::OS).into(),
        )))
    }
}

impl CompiledScalarRegion {
    /// Verify `func_id` against `facts`, emit host native machine code, and map it
    /// into a W^X executable buffer (only when `policy == JitPolicy::AllowNative`).
    pub fn compile(
        policy: JitPolicy,
        module: &VbcModule,
        func_id: FunctionId,
        facts: &TypedExecutionFacts,
    ) -> Result<Self, JitCompileError> {
        Self::compile_with_callees(policy, module, func_id, facts, false, &mut |_| {
            CalleeResolution::Unavailable
        })
    }

    /// Compile with optional verified direct scalar callee resolution.
    pub fn compile_with_callees(
        policy: JitPolicy,
        module: &VbcModule,
        func_id: FunctionId,
        facts: &TypedExecutionFacts,
        allow_entry_cold_deopt: bool,
        resolve_callee: &mut dyn FnMut(FunctionId) -> CalleeResolution,
    ) -> Result<Self, JitCompileError> {
        if policy != JitPolicy::AllowNative {
            return Err(JitCompileError::PolicyDisabled);
        }
        let t0 = Instant::now();
        let region = verify_scalar_region_with_callees(
            module,
            func_id,
            facts,
            allow_entry_cold_deopt,
            resolve_callee,
        )
        .map_err(JitCompileError::Rejected)?;
        let EmittedCode { code, pc_map, .. } = emit_host_region(&region, false)?;
        let buffer =
            ExecCodeBuffer::from_bytes(code.as_slice()).map_err(JitCompileError::ExecMem)?;
        let compile_ns = t0.elapsed().as_nanos() as u64;
        Ok(Self {
            region,
            buffer,
            pc_map,
            compile_ns,
        })
    }

    pub fn region(&self) -> &VerifiedScalarRegion {
        &self.region
    }

    pub fn entry_ptr(&self) -> usize {
        self.buffer.as_ptr() as usize
    }

    pub fn pc_map(&self) -> &[PcMapEntry] {
        self.pc_map.as_slice()
    }

    pub fn compile_ns(&self) -> u64 {
        self.compile_ns
    }

    pub fn code_bytes(&self) -> usize {
        self.buffer.code_len()
    }

    pub fn mapped_bytes(&self) -> usize {
        self.buffer.mapped_len()
    }

    /// Execute the compiled region with explicit scalar `args` and backedge `fuel`.
    pub fn execute(&self, args: &[i64], fuel: u64) -> Result<NativeExit, InterpreterError> {
        self.execute_with_views(args, &[], fuel)
    }

    /// Execute a compiled region that reads/writes validated [`JitArrayView`] buffers.
    pub fn execute_with_views(
        &self,
        args: &[i64],
        views: &[JitArrayView],
        fuel: u64,
    ) -> Result<NativeExit, InterpreterError> {
        check_explicit_views(self.region.view_params.as_slice(), views)?;
        execute_native_entry(
            self.buffer.as_ptr() as usize,
            self.region.param_count,
            self.region.register_count,
            args,
            views,
            fuel,
            &mut 0,
        )
    }
}

// These APIs take an already resolved table. Require the physical layout
// used by the emitter, including any fields reached through a nested call.
// The caller still owns the backing and its lifetime for the entire call.
fn check_explicit_views(
    params: &[VerifiedArrayViewParam],
    views: &[JitArrayView],
) -> InterpreterResult<()> {
    if params.len() != views.len() {
        return Err(InterpreterError::InvalidOperand {
            message: format!(
                "JIT view count mismatch: expected {}, got {}",
                params.len(),
                views.len()
            ),
        });
    }
    for (i, (param, view)) in params.iter().zip(views).enumerate() {
        if usize::from(param.view_idx) != i || (view.len != 0 && view.data.is_null()) {
            return Err(InterpreterError::InvalidOperand {
                message: format!("invalid JIT view at slot {i}"),
            });
        }
        if let Some(expected) = backend::declared_view_len(&param.kind)
            && view.len != expected
        {
            return Err(InterpreterError::InvalidOperand {
                message: format!(
                    "JIT view {i} length mismatch: expected {expected}, got {}",
                    view.len
                ),
            });
        }
    }
    Ok(())
}

/// The explicit execution API hands snapshots to its caller. Live transitions
/// instead consume the borrowed window directly and allocate no snapshot.
fn execute_native_entry(
    entry_ptr: usize,
    param_count: usize,
    register_count: u16,
    args: &[i64],
    views: &[JitArrayView],
    fuel: u64,
    retired: &mut u64,
) -> Result<NativeExit, InterpreterError> {
    if args.len() != param_count {
        return Err(InterpreterError::InvalidOperand {
            message: format!(
                "JIT arity mismatch: expected {param_count}, got {}",
                args.len()
            ),
        });
    }
    let mut storage = EMPTY_WINDOW;
    let regs = register_window(&mut storage, register_count)?;
    if args.len() > regs.len() {
        return Err(InterpreterError::InvalidBytecode {
            pc: 0,
            message: "JIT arguments exceed the register window".into(),
        });
    }
    regs[..args.len()].copy_from_slice(args);
    let exit = run_native_window(
        entry_ptr,
        regs,
        NativeViews::Fixed(views),
        fuel,
        retired,
    )?;
    let WindowExit { status, value, vbc_pc, remaining_fuel } = exit;
    let snapshot = || List::from_iter(regs.iter().copied());
    Ok(match status {
        STATUS_NORMAL_RETURN => NativeExit::Returned { value, remaining_fuel },
        STATUS_FUEL_EXHAUSTED => NativeExit::FuelExhausted { vbc_pc, regs: snapshot() },
        STATUS_DIVISION_BY_ZERO => NativeExit::DivisionByZero { vbc_pc, regs: snapshot() },
        STATUS_DEOPT_TO_TIER0 => NativeExit::DeoptToTier0 {
            vbc_pc,
            regs: snapshot(),
            remaining_fuel,
        },
        _ => unreachable!("run_native_window validates the status"),
    })
}

// Full-frame exits consume the verified IR after emission. Transfer the
// selected rows once, including when several guards share a resume PC.
fn take_deopt_rows(
    region: &mut VerifiedScalarRegion,
    pcs: &[u32],
) -> Map<u32, List<ScalarSlotKind>> {
    let mut rows = Map::with_capacity(pcs.len());
    for &pc in pcs {
        if let Some(&index) = region.pc_to_index.get(&pc) {
            rows.entry(pc)
                .or_insert_with(|| std::mem::take(&mut region.instructions[index].in_slot_kinds));
        }
    }
    rows
}

// A backedge-free segment can visit each instruction once, including
// the work of linked callees and both instructions of a folded getter.
struct SegmentBounds {
    steps: u64,
    backedge: bool,
    frames: u8,
    registers: u32,
}

fn segment_bounds(
    region: &VerifiedScalarRegion,
    module: &VbcModule,
    slots: &[JitSlot],
) -> Option<SegmentBounds> {
    let mut bounds = SegmentBounds {
        steps: (region.instructions.len() as u64).max(1),
        backedge: region.has_backedge,
        frames: region.inlined_max_frames,
        registers: region.inlined_max_registers,
    };
    // Use just the calls retained in this region. A verifier pass can
    // resolve several disjoint OSR loops and reject some candidate edges.
    for item in &region.instructions {
        let crate::instruction::Instruction::Call { func_id, .. } = item.instr else {
            continue;
        };
        let (frames, registers) = if let Some(link) = item.native_callee.as_ref() {
            let JitSlot::Compiled(child) = slots.get(func_id as usize)? else {
                return None;
            };
            let expected_ret_kind = if link.callee_is_bridged_ref_owner {
                child.can_link_bridged_ref_owner(module, FunctionId(func_id))?
            } else {
                child.return_slot_kind()
            };
            // The descriptor drives code emission, while the pinned entry
            // owns the transitive bounds. Their duplicated fields must agree.
            if child.entry_ptr != link.entry_ptr
                || child.fast_entry_ptr() != link.fast_entry_ptr
                || child.register_count != link.callee_reg_count
                || expected_ret_kind != link.callee_return_kind
                || child.has_backedge != link.callee_has_backedge
                || child.max_segment_steps != link.callee_max_segment_steps
                || child.view_params.len() != usize::from(link.callee_view_count)
                || child.view_params.len() > MAX_JIT_VIEWS
                || child.view_params.iter().enumerate().any(|(i, vp)| {
                    link.callee_view_params[i].as_ref() != Some(vp)
                })
            {
                return None;
            }
            bounds.backedge |= link.callee_has_backedge;
            bounds.steps = bounds.steps.saturating_add(link.callee_max_segment_steps);
            (
                child.nested_frames.checked_add(1)?,
                child
                    .nested_registers
                    .checked_add(u32::from(child.frame_reg_count))?,
            )
        } else if item.const_bits.is_some() {
            // A folded getter still needs its declared guest frame. Its
            // window can exceed the native register limit.
            let child = module.get_function(FunctionId(func_id))?;
            bounds.steps = bounds.steps.saturating_add(2);
            (1, u32::from(child.register_count))
        } else {
            continue;
        };
        // Sequential calls release the preceding child before the next one.
        bounds.frames = bounds.frames.max(frames);
        bounds.registers = bounds.registers.max(registers);
    }
    Some(bounds)
}

const NATIVE_FUEL: u64 = 10_000_000;

// An ordinary entry can spend at most NATIVE_FUEL counter ticks. In the
// final such window switch to exact retirement even without a user limit.
// A direct call must materialize its child through normal dispatch here.
#[inline]
fn needs_exact_counter(charged: u64) -> bool {
    charged >= u64::MAX - NATIVE_FUEL
}

#[inline]
fn live_allowance(state: &InterpreterState, limit: u64) -> Option<u64> {
    let charged = state.global_instruction_count;
    let poll = crate::interpreter::dispatch_table::live_jit_poll_window(state);
    if limit == 0 && poll.is_none() && !needs_exact_counter(charged) {
        return None;
    }
    let end = if limit == 0 { u64::MAX } else { limit };
    // The dispatch loop charged the instruction at the entry PC already.
    let available = end.saturating_sub(charged.saturating_sub(1));
    Some(available.min(poll.unwrap_or(u64::MAX)))
}

// Check before entering code that can write through a borrowed view.
// The first segment runs even with zero fuel. Child backedges consume
// the same fuel as the caller. A saturated bound cannot grant admission.
#[inline]
fn fits_unmetered(charged: u64, segment: u64, backedge: bool) -> bool {
    let steps = if backedge {
        segment.saturating_mul(NATIVE_FUEL + 1)
    } else {
        segment
    };
    steps < u64::MAX - charged
}

/// Compact runtime metadata for one baseline-compiled function inside
/// [`JitCache`]. Drops the decoded `VerifiedInstruction` IR after codegen and
/// retains flow-sensitive slot maps ONLY for PCs that actually emit a deopt stub.
pub struct CompiledEntry {
    entry_ptr: usize,
    fast_entry_ptr: Option<usize>,
    code_bytes: usize,
    register_count: u16,
    frame_reg_count: u16,
    param_reps: List<ValueRep>,
    view_params: List<VerifiedArrayViewParam>,
    return_rep: ValueRep,
    returns_unit: bool,
    returns_tagged_value: bool,
    /// True iff this function or any transitive native callee has a backedge.
    has_backedge: bool,
    /// Conservative upper bound on logical VBC instructions executed between
    /// consecutive backedge fuel checks (or across one full straight-line call).
    max_segment_steps: u64,
    /// Maximum additional guest frames elided by one native call chain.
    /// Parallel branches and sequential calls take the maximum, not a sum.
    nested_frames: u8,
    /// Peak additional register slots reserved by the same guest calls.
    nested_registers: u32,
    has_deopt_ops: bool,
    has_runtime_ops: bool,
    bytecode_digest: [u8; 32],
    deopt_slot_maps: Map<u32, List<ScalarSlotKind>>,
}

impl CompiledEntry {
    // A child restarted at its caller's Call must not have committed
    // writes or a runtime operation before the native side exit.
    pub(super) fn can_link_read_only(&self) -> bool {
        !self.has_deopt_ops
            && !self.has_runtime_ops
            && !self.returns_unit
            && !self.returns_tagged_value
            && self.view_params.len() <= MAX_JIT_VIEWS
            && !self.view_params.iter().any(|vp| vp.writable)
    }

    /// True iff this compiled entry is a 1-arg `TaggedValue -> TaggedValue`
    /// native function eligible for invocation through `jit_rt_call_native_tagged`
    /// (with isolated guest frame & exception handler unwind).
    #[inline]
    pub(super) fn can_link_bridged_tagged(&self) -> bool {
        self.returns_tagged_value
            && !self.returns_unit
            && self.view_params.is_empty()
            && self.param_reps.as_slice() == [ValueRep::TaggedValue]
            && self.frame_reg_count <= verify::MAX_JIT_REGISTERS
    }

    /// Returns `Some(return_slot_kind)` when this compiled entry is a 1-arg
    /// borrowed-owner (`&[Scalar; N]` / `&List` / `&Record`) native function
    /// eligible for invocation through `jit_rt_call_native_ref_owner` from a
    /// native OSR loop (returning a scalar, concrete `OwnedRecord`, or
    /// fixed scalar `LocalOwned` array) (Wave 5C-3C).
    pub(super) fn can_link_bridged_ref_owner(
        &self,
        module: &VbcModule,
        func_id: FunctionId,
    ) -> Option<ScalarSlotKind> {
        if self.returns_unit
            || self.param_reps.len() != 1
            || self.frame_reg_count > verify::MAX_JIT_REGISTERS
            || self.view_params.is_empty()
            || self.view_params.len() > MAX_JIT_VIEWS
        {
            return None;
        }
        let first = self.view_params[0];
        if first.param_idx != 0
            || first.writable
            || !matches!(
                first.kind,
                verify::ViewKind::FixedArray { .. }
                    | verify::ViewKind::List { .. }
                    | verify::ViewKind::DynamicArray { .. }
                    | verify::ViewKind::Record { .. }
            )
        {
            return None;
        }
        for vp in &self.view_params.as_slice()[1..] {
            let ok = match vp.kind {
                verify::ViewKind::RecordFieldArray {
                    owner_view_idx: 0, ..
                } => !vp.writable,
                verify::ViewKind::LocalOwned { .. } => true,
                _ => false,
            };
            if !ok {
                return None;
            }
        }
        let desc = module.get_function(func_id)?;
        if !self.returns_tagged_value {
            return Some(self.return_slot_kind());
        }
        if let Some((type_id, field_count)) =
            backend::is_concrete_owned_record_type(module, &desc.return_type)
        {
            return Some(ScalarSlotKind::OwnedRecord {
                type_id,
                field_count,
            });
        }
        if let Some((elem, _)) = backend::runtime_scalar_array_type(&desc.return_type) {
            return Some(ScalarSlotKind::ArrayView {
                view_idx: 0,
                param_idx: verify::LOCAL_OWNED_VIEW_PARAM,
                source_field: None,
                elem,
                writable: true,
            });
        }
        None
    }

    #[inline]
    pub(super) fn frame_reg_count(&self) -> u16 {
        self.frame_reg_count
    }

    #[inline]
    pub(super) fn nested_frames(&self) -> u8 {
        self.nested_frames
    }

    #[inline]
    pub(super) fn nested_registers(&self) -> u32 {
        self.nested_registers
    }

    #[inline]
    pub(super) fn max_segment_steps(&self) -> u64 {
        self.max_segment_steps
    }

    #[inline]
    pub fn entry_ptr(&self) -> usize {
        self.entry_ptr
    }

    #[inline]
    pub fn fast_entry_ptr(&self) -> Option<usize> {
        self.fast_entry_ptr
    }

    #[inline]
    pub fn code_bytes(&self) -> usize {
        self.code_bytes
    }

    #[inline]
    pub fn register_count(&self) -> u16 {
        self.register_count
    }

    #[inline]
    pub fn param_reps(&self) -> &[ValueRep] {
        self.param_reps.as_slice()
    }

    #[inline]
    pub fn view_params(&self) -> &[VerifiedArrayViewParam] {
        self.view_params.as_slice()
    }

    #[inline]
    pub fn return_rep(&self) -> ValueRep {
        self.return_rep
    }

    #[inline]
    pub fn returns_unit(&self) -> bool {
        self.returns_unit
    }

    #[inline]
    pub fn returns_tagged_value(&self) -> bool {
        self.returns_tagged_value
    }

    #[inline]
    pub fn has_backedge(&self) -> bool {
        self.has_backedge
    }

    #[inline]
    pub fn has_deopt_ops(&self) -> bool {
        self.has_deopt_ops
    }

    #[inline]
    pub fn has_runtime_ops(&self) -> bool {
        self.has_runtime_ops
    }

    #[inline]
    pub fn bytecode_digest(&self) -> [u8; 32] {
        self.bytecode_digest
    }

    #[inline]
    pub fn return_slot_kind(&self) -> ScalarSlotKind {
        if self.returns_unit {
            ScalarSlotKind::Unit
        } else if self.returns_tagged_value {
            ScalarSlotKind::TaggedValue
        } else {
            verify::rep_to_slot_kind(self.return_rep)
        }
    }

    #[inline]
    pub fn slot_kinds_at_pc(&self, vbc_pc: u32) -> &[ScalarSlotKind] {
        self.deopt_slot_maps
            .get(&vbc_pc)
            .map(List::as_slice)
            .unwrap_or(&[])
    }

    pub fn execute(&self, args: &[i64], fuel: u64) -> Result<NativeExit, InterpreterError> {
        self.execute_with_views(args, &[], fuel)
    }

    pub fn execute_with_views(
        &self,
        args: &[i64],
        views: &[JitArrayView],
        fuel: u64,
    ) -> Result<NativeExit, InterpreterError> {
        check_explicit_views(self.view_params(), views)?;
        execute_native_entry(
            self.entry_ptr,
            self.param_reps.len(),
            self.register_count,
            args,
            views,
            fuel,
            &mut 0,
        )
    }
}

// A resume point needs neither a full register row nor the view's type metadata.
// Preserve the verifier's write order, including aliases and record fields.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum OsrWrite {
    Int(Reg),
    Float(Reg),
    Bool(Reg),
    Unit(Reg),
    TaggedValue(Reg),
    Alias { dst: Reg, src: Reg },
    Field { dst: Reg, owner: u8, index: u16 },
}

impl OsrWrite {
    fn project(dst: Reg, kind: ScalarSlotKind) -> Option<Self> {
        use ScalarSlotKind as K;
        match kind {
            K::Unknown | K::Dead => None,
            K::Int => Some(Self::Int(dst)),
            K::Float => Some(Self::Float(dst)),
            K::Bool => Some(Self::Bool(dst)),
            K::Unit => Some(Self::Unit(dst)),
            K::TaggedValue
            | K::TextList
            | K::OwnedRecord { .. }
            | K::ArrayView {
                param_idx: verify::LOCAL_OWNED_VIEW_PARAM,
                ..
            } => Some(Self::TaggedValue(dst)),
            K::ArrayView {
                source_field: Some((owner, index)),
                ..
            } => Some(Self::Field { dst, owner, index }),
            K::ArrayView { param_idx, .. } | K::RecordView { param_idx, .. } => {
                (dst.0 != param_idx).then_some(Self::Alias {
                    dst,
                    src: Reg(param_idx),
                })
            }
        }
    }
}

// The two branch exits use the same immutable write tape as other guards.
// Bind offsets only after the backend has selected every resume PC. No
// address, reference or heap-owner identity is retained between invocations.
struct GuardedRows {
    branch: verify::guarded_join::Contract,
    normal: std::ops::Range<u32>,
    side: std::ops::Range<u32>,
}

impl GuardedRows {
    fn bind(branch: verify::guarded_join::Contract, resumes: &OsrResumes) -> Option<Self> {
        if branch.side >= branch.normal {
            return None;
        }
        // The prefix retires its slot before writeback. No transfer beyond
        // the split may resurrect it or use the retired slot as a view.
        if let Some(slot) = branch.retired {
            for (&pc, row) in &resumes.rows {
                if pc < branch.side {
                    continue;
                }
                for &write in resumes.interval(row)? {
                    let dst = match write {
                        OsrWrite::Int(dst)
                        | OsrWrite::Float(dst)
                        | OsrWrite::Bool(dst)
                        | OsrWrite::Unit(dst)
                        | OsrWrite::TaggedValue(dst)
                        | OsrWrite::Field { dst, .. } => dst,
                        OsrWrite::Alias { src, .. } if src == slot => return None,
                        OsrWrite::Alias { dst, .. } => dst,
                    };
                    if dst == slot {
                        return None;
                    }
                }
            }
        }
        let row = |pc| {
            let range = resumes.rows.get(&pc)?;
            resumes.interval(range)?;
            Some(range.clone())
        };
        Some(Self {
            normal: row(branch.normal)?,
            side: row(branch.side)?,
            branch,
        })
    }
}

// Keep the single normal PC and its exact interval in place of the
// retained PC list. Faults and other exits still use the emitted map.
// Put the short row length next to the tag to fit three words even on
// 32-bit hosts. Both the bytecode PC and the write offset stay full-width.
#[repr(u16)]
enum OsrNormalExits {
    Single { len: u16, pc: u32, start: u32 },
    Other(Box<[u32]>),
    Guarded(Box<GuardedRows>),
}

const _: () = assert!(size_of::<OsrNormalExits>() <= size_of::<List<u32>>());
const _: () = assert!(std::mem::align_of::<OsrNormalExits>() <= std::mem::align_of::<List<u32>>());

impl OsrNormalExits {
    fn new(pcs: List<u32>, resumes: &OsrResumes) -> Self {
        if let &[pc] = pcs.as_slice()
            && let Some(row) = resumes.rows.get(&pc)
            && let Ok(len) = u16::try_from(row.end - row.start)
        {
            return Self::Single {
                len,
                pc,
                start: row.start,
            };
        }
        Self::Other(pcs.into_boxed_slice())
    }

    #[cfg(test)]
    fn pcs(&self) -> &[u32] {
        match self {
            Self::Single { pc, .. } => std::slice::from_ref(pc),
            Self::Other(pcs) => pcs,
            Self::Guarded(gap) => std::slice::from_ref(&gap.branch.normal),
        }
    }

    #[inline]
    fn for_status(&self, status: u32) -> Option<&Self> {
        (status == STATUS_DEOPT_TO_TIER0).then_some(self)
    }
}

// One allocation for all writes. Distinct resume PCs can name the same
// interval, including an empty interval when all loop writes are dead.
struct OsrResumes {
    rows: crate::interpreter::AddrTable<u32, std::ops::Range<u32>>,
    writes: Box<[OsrWrite]>,
}

impl OsrResumes {
    // This is the last consumer of each dense verifier row. Drop it as
    // soon as its compact writes are recorded, so wide regions do not
    // retain both complete representations while growing the output.
    fn compile(osr: &mut VerifiedOsrLoop, pcs: &[u32]) -> Option<Self> {
        let region = &mut osr.region;
        let mut rows = crate::interpreter::AddrTable::with_capacity(pcs.len());
        let mut writes = List::new();
        for &pc in pcs {
            if rows.contains_key(&pc) {
                continue;
            }
            // A missing resume point must not select the whole-function summary.
            let item = region.instructions.get_mut(*region.pc_to_index.get(&pc)?)?;
            if item.pc != pc || item.in_slot_kinds.len() != usize::from(region.register_count) {
                return None;
            }
            let start = writes.len();
            for &r in &osr.written_regs {
                let kind = *item.in_slot_kinds.get(usize::from(r))?;
                if let Some(write) = OsrWrite::project(Reg(r), kind) {
                    writes.push(write);
                }
            }
            item.in_slot_kinds = List::new();
            // Consecutive guards often require identical stores. Reuse a
            // matching suffix without a second lookup table or a scan over
            // older guards. Compare the full instructions, including sources.
            let len = writes.len() - start;
            if len <= start && writes.as_slice()[start - len..start] == writes.as_slice()[start..] {
                writes.truncate(start);
            }
            let end = u32::try_from(writes.len()).ok()?;
            rows.insert(pc, end - u32::try_from(len).ok()?..end);
        }
        Some(Self {
            rows,
            writes: writes.into_boxed_slice(),
        })
    }

    #[inline]
    fn at(&self, pc: u32) -> Option<&[OsrWrite]> {
        self.interval(self.rows.get(&pc)?)
    }

    #[inline]
    fn interval(&self, row: &std::ops::Range<u32>) -> Option<&[OsrWrite]> {
        self.writes.get(row.start as usize..row.end as usize)
    }

    // A clean transfer is credited only after all guest writes succeed.
    // The empty interval is valid, a missing row is an invalid transfer.
    fn restore(
        &self,
        pc: u32,
        normal: Option<&OsrNormalExits>,
        state: &mut InterpreterState,
        base: u32,
        buf: &[i64],
        views: &[JitArrayView],
    ) -> InterpreterResult<bool> {
        let (row, clean) = match normal {
            Some(OsrNormalExits::Single {
                pc: exit,
                start,
                len,
            }) if *exit == pc => {
                let row = self
                    .writes
                    .get(*start as usize..)
                    .and_then(|tail| tail.get(..usize::from(*len)));
                (row, true)
            }
            Some(OsrNormalExits::Guarded(gap)) if pc == gap.branch.normal => {
                (self.interval(&gap.normal), true)
            }
            Some(OsrNormalExits::Guarded(gap)) if pc == gap.branch.side => {
                (self.interval(&gap.side), false)
            }
            Some(OsrNormalExits::Other(pcs)) => (self.at(pc), pcs.contains(&pc)),
            _ => (self.at(pc), false),
        };
        let row = row.ok_or_else(|| InterpreterError::InvalidBytecode {
            pc: pc as usize,
            message: format!("missing OSR resume map at bytecode PC {pc}"),
        })?;
        for &write in row {
            let (dst, kind) = match write {
                OsrWrite::Int(dst) => (dst, ScalarSlotKind::Int),
                OsrWrite::Float(dst) => (dst, ScalarSlotKind::Float),
                OsrWrite::Bool(dst) => (dst, ScalarSlotKind::Bool),
                OsrWrite::Unit(dst) => (dst, ScalarSlotKind::Unit),
                OsrWrite::TaggedValue(dst) => (dst, ScalarSlotKind::TaggedValue),
                OsrWrite::Alias { dst, src } => {
                    let value = state.registers.get(base, src);
                    state.registers.set(base, dst, value);
                    continue;
                }
                OsrWrite::Field { dst, owner, index } => {
                    let parent = views[usize::from(owner)];
                    debug_assert!(!parent.data.is_null() && u64::from(index) < parent.len);
                    // SAFETY: GetF verified the field and the entry guard validated this live owner.
                    let value = unsafe {
                        parent
                            .data
                            .cast::<Value>()
                            .add(usize::from(index))
                            .read_unaligned()
                    };
                    state.registers.set(base, dst, value);
                    continue;
                }
            };
            restore_scalar(state, base, dst, buf[usize::from(dst.0)], kind)?;
        }
        Ok(clean)
    }
}

// Required prefix of the native OSR buffer. Slot numbers do not change.
// Live-ins also include inherited words needed only on a fault or fuel stop.
// Resume writes are a subset of written_regs. A dirty or promoted register
// can spill even if every resume row subsequently discards its value.
fn osr_window_words(osr: &VerifiedOsrLoop) -> Option<u16> {
    let region = &osr.region;
    let frame = usize::from(region.register_count);
    if frame == 0 || frame > STACK_REG_WINDOW {
        return None;
    }
    let end = |reg: u16| usize::from(reg) + 1;
    let mut reads = region.param_count.max(region.param_reps.len()).max(1);
    for &(r, _) in &osr.live_in_scalars {
        reads = reads.max(end(r));
    }
    for view in &region.view_params {
        if view.param_idx != verify::LOCAL_OWNED_VIEW_PARAM {
            reads = reads.max(end(view.param_idx));
        }
    }
    let mut writes = osr.written_regs.iter().copied().map(end).max().unwrap_or(0);
    // Cross-check the prefix against the backends' own operands, including
    // the complete argument range of each native call. Children spill to
    // their own stack windows. A cold stub only flushes earlier definitions.
    // The original cold opcode runs in Tier 0 after restoring the frame.
    for item in &region.instructions {
        if reads.max(writes) >= frame {
            break;
        }
        if !item.deopt_to_tier0 {
            backend::instr_uses_defs(
                item,
                region.direct_methods.as_slice(),
                region.register_count,
                |r| reads = reads.max(end(r)),
                |r| writes = writes.max(end(r)),
            );
        }
    }
    let words = reads.max(writes);
    (words <= frame).then_some(words as u16)
}

/// A verified loop with machine code but no published entry point. Keep
/// the code paired with its resume map throughout batch installation.
struct PreparedOsrLoop {
    osr: VerifiedOsrLoop,
    window_words: u16,
    bounds: SegmentBounds,
    emitted: EmittedCode,
    resumes: OsrResumes,
}

/// Compact runtime metadata for one verified mid-function OSR loop region
/// stored inside [`JitCache`].
pub struct CompiledOsrLoop {
    // At most one reverified alternative, never another chain.
    chain: Option<Box<CompiledOsrLoop>>,
    entry_pc: u32,
    exits: OsrNormalExits,
    entry_ptr: usize,
    frame_reg_count: u16,
    window_words: u16,
    view_params: List<VerifiedArrayViewParam>,
    live_in_scalars: List<(u16, ScalarSlotKind)>,
    nested_frames: u8,
    nested_registers: u32,
    max_segment_steps: u64,
    resumes: OsrResumes,
    joined_exits: u16,
    has_runtime_ops: bool,
    has_inline_ref_deref: bool,
    has_ref_calls: bool,
    direct_methods: List<runtime_bridge::DirectMethodEntry>,
}

impl CompiledOsrLoop {
    #[inline]
    fn fits_budget(&self, allowance: Option<u64>, before: u64) -> bool {
        match allowance {
            Some(available) => available >= self.max_segment_steps,
            None => fits_unmetered(before, self.max_segment_steps, true),
        }
    }

    #[inline]
    fn fits_guest_room(&self, frames: usize, slots: usize) -> bool {
        usize::from(self.nested_frames) <= frames && self.nested_registers as usize <= slots
    }

    // The guest stack and physical page reservation do not change while
    // resolving the head and its optional tail. Read both limits on the
    // first actual call demand and discard the snapshot before execution.
    #[inline]
    fn admit_calls(
        &self,
        room: &mut Option<(usize, usize)>,
        read: impl FnOnce() -> (usize, usize),
    ) -> bool {
        if self.nested_frames == 0 {
            return true;
        }
        let (frames, slots) = *room.get_or_insert_with(read);
        self.fits_guest_room(frames, slots)
    }

    #[inline]
    fn for_budget(
        &self,
        allowance: Option<u64>,
        before: u64,
        admit: impl FnOnce(&Self) -> bool,
    ) -> &Self {
        let Some(chain) = self.chain.as_deref() else { return self };
        if chain.fits_budget(allowance, before) && admit(chain) {
            chain
        } else {
            self
        }
    }
}

/// Negative PC tests must not walk full resume and view descriptors.
/// This summary lives only on functions with published code. The low bits
/// can collide, so only an exact entry in the sorted install order is a hit.
struct OsrGroup {
    occupied: u64,
    entries: List<CompiledOsrLoop>,
}

// A hint lives only across the handoff from the shared cache probe to
// exclusive execution. Never carry a code pointer, frame or live view.
#[derive(Clone, Copy)]
enum OsrSite {
    Prepare,
    Installed(usize),
}

impl OsrGroup {
    fn new(entries: List<CompiledOsrLoop>) -> Self {
        debug_assert!(entries.windows(2).all(|pair| pair[0].entry_pc < pair[1].entry_pc));
        let occupied = entries.iter().fold(0, |bits, e| bits | 1u64.wrapping_shl(e.entry_pc));
        Self { occupied, entries }
    }

    #[inline]
    fn locate(&self, pc: u32) -> Option<usize> {
        if self.occupied & 1u64.wrapping_shl(pc) == 0 {
            return None;
        }
        self.entries.binary_search_by_key(&pc, |e| e.entry_pc).ok()
    }
}

/// Each function owns exactly one routing decision. A native entry and an
/// OSR group cannot coexist: after a full-function deopt we resume in Tier 0.
/// Only functions with executable loops index the image's dense group list.
pub(crate) enum JitSlot {
    Unseen,
    Compiling,
    Compiled(Box<CompiledEntry>),
    CheckLoops(verify::LoopCandidate),
    Loops(usize),
    Interpreted,
}

// Keep the per-function cost independent of the size of a loop descriptor.
const _: () = assert!(size_of::<JitSlot>() <= 2 * size_of::<usize>());

enum CompileSlotOutcome {
    Compiled,
    DepthExceeded,
    Rejected,
}

/// Logical transitions published to the live VM, per image. A paired
/// reader entry may publish two windows. A discarded probe publishes none.
/// A native-to-native call belongs to its outer frame.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct LiveFrameExits {
    pub returned: u64,
    pub deoptimized: u64,
}

/// Physical returns from outer native entries into the live VM, per image.
/// Count before validating the status or publishing any guest results. This
/// includes guard failures and discarded speculation. Standalone invocations,
/// native children, callbacks and declined admissions contribute nothing.
#[cfg(feature = "dispatch_samples")]
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct NativeWindowReturns {
    pub direct: u64,
    pub frame: u64,
    /// One per OSR invocation, including a chain with any number of regions.
    pub osr: u64,
    /// Single readers and contiguous multi-reader groups.
    pub readers: u64,
    /// One per paired entry regardless of which children published.
    pub pairs: u64,
}

#[cfg(feature = "dispatch_samples")]
impl NativeWindowReturns {
    pub fn total(self) -> u64 {
        self.direct
            .saturating_add(self.frame)
            .saturating_add(self.osr)
            .saturating_add(self.readers)
            .saturating_add(self.pairs)
    }
}

// Public caches accept an arbitrary module and count. Only from_image
// consumes the proof of VBTF admission. The Weak ties either source to the
// allocation and cannot keep the bytecode alive after image replacement.
enum BodyOwner {
    Standalone(Weak<VbcModule>),
    Image(Weak<VbcModule>),
}

// A table borrow outlives a single caller lookup but never outlives the
// immutable module. It does not borrow the mutable code arena or JIT slots.
#[derive(Clone, Copy)]
enum FactSource<'m> {
    External(&'m TypedExecutionFacts),
    Image,
}

#[derive(Clone, Copy)]
struct BoundBodies<'m> {
    module: &'m VbcModule,
    limit: usize,
    source: FactSource<'m>,
}

impl<'m> BoundBodies<'m> {
    fn standalone(module: &'m VbcModule, facts: &'m TypedExecutionFacts) -> Self {
        Self {
            module,
            limit: module.functions.len(),
            source: FactSource::External(facts),
        }
    }

    fn facts(self) -> &'m TypedExecutionFacts {
        match self.source {
            FactSource::External(facts) => facts,
            FactSource::Image => &self.module.typed_facts,
        }
    }

    #[inline]
    fn bind(self, id: FunctionId) -> Option<BoundBody<'m>> {
        ((id.0 as usize) < self.limit).then_some(BoundBody { table: self, id })
    }
}

struct BoundBody<'m> {
    table: BoundBodies<'m>,
    id: FunctionId,
}

impl<'m> BoundBody<'m> {
    fn admitted(&self) -> bool {
        matches!(self.table.source, FactSource::Image)
    }

    // Eligibility still depends on the current lowering. Only
    // verify_against's three invariants survive the image handoff.
    fn checked(
        &self,
        eligible: impl FnOnce(
            &crate::module::FunctionDescriptor,
            &crate::typed_facts::FunctionExecutionFact,
        ) -> bool,
    ) -> Option<(
        &'m crate::module::FunctionDescriptor,
        &'m crate::typed_facts::FunctionExecutionFact,
    )> {
        let module = self.table.module;
        let desc = module.get_function(self.id)?;
        let fact = self.table.facts().get(self.id)?;
        if desc.id != self.id || !eligible(desc, fact) {
            return None;
        }
        if !self.admitted() {
            fact.verify_binding(module, desc).ok()?;
        }
        Some((desc, fact))
    }
}

/// Per-image W^X code cache owned by [`InterpreterState`] when opted into
/// `JitPolicy::AllowNative`.
///
/// Strictly pinned to one immutable [`Arc<VbcModule>`] via a [`Weak`] handle
/// (immune to cross-module cache aliasing and `Arc` ABA pointer reuse). Packs
/// all compiled functions densely into a shared [`ExecCodeArena`] and unmaps
/// every slab deterministically on `Drop` or image replacement.
pub struct JitCache {
    owner: BodyOwner,
    verified_functions: usize,
    arena: ExecCodeArena,
    slots: List<JitSlot>,
    loop_groups: List<OsrGroup>,
    exits: LiveFrameExits,
    #[cfg(feature = "dispatch_samples")]
    native_returns: NativeWindowReturns,
    #[cfg(feature = "dispatch_samples")]
    reader_publications: borrowed_run::ReaderPublications,
    joined_osr_exits: u64,
    borrowed_plans: borrowed_calls::Plans,
    borrowed_exits: u64,
    borrowed_calls_count: u64,
    #[cfg(feature = "dispatch_samples")]
    borrowed_window_transfers: u64,
    runtime_bridge: RuntimeBridgeStats,
    /// Cold slot carrying a typed error raised by a native runtime bridge
    /// callout so [`LiveJitStep`] remains a 16-byte `Copy` enum with zero
    /// `Drop` glue in the Tier-0 dispatch loop.
    pending_runtime_error: Option<InterpreterError>,
    #[cfg(feature = "dispatch_samples")]
    osr_samples: OsrSamples,
    metered: Option<bool>,
}

impl JitCache {
    pub fn new(module: &Arc<VbcModule>, verified_functions: usize) -> Self {
        Self::with_owner(BodyOwner::Standalone(Arc::downgrade(module)), verified_functions)
    }

    pub(crate) fn from_image(image: crate::interpreter::AdmittedBodies<'_>) -> Self {
        let (module, count) = image.into_parts();
        Self::with_owner(BodyOwner::Image(Arc::downgrade(module)), count)
    }

    fn with_owner(owner: BodyOwner, verified_functions: usize) -> Self {
        let mut slots = List::with_capacity(verified_functions);
        slots.resize_with(verified_functions, || JitSlot::Unseen);
        Self {
            owner,
            verified_functions,
            arena: ExecCodeArena::new(),
            slots,
            loop_groups: List::new(),
            exits: LiveFrameExits::default(),
            #[cfg(feature = "dispatch_samples")]
            native_returns: NativeWindowReturns::default(),
            #[cfg(feature = "dispatch_samples")]
            reader_publications: borrowed_run::ReaderPublications::default(),
            joined_osr_exits: 0,
            borrowed_plans: borrowed_calls::Plans::default(),
            borrowed_exits: 0,
            borrowed_calls_count: 0,
            #[cfg(feature = "dispatch_samples")]
            borrowed_window_transfers: 0,
            runtime_bridge: RuntimeBridgeStats::default(),
            pending_runtime_error: None,
            #[cfg(feature = "dispatch_samples")]
            osr_samples: OsrSamples::default(),
            metered: None,
        }
    }

    #[cold]
    #[inline(never)]
    pub(crate) fn take_pending_runtime_error(&mut self, fallback_pc: u32) -> InterpreterError {
        self.pending_runtime_error.take().unwrap_or_else(|| {
            InterpreterError::InvalidBytecode {
                pc: fallback_pc as usize,
                message: "missing runtime bridge error".into(),
            }
        })
    }

    fn select_metering(&mut self, metered: bool) {
        if let Some(previous) = self.metered.replace(metered)
            && previous != metered
        {
            // Entry points and direct callee links belong to the same arena.
            // No native frame is active while the dispatcher holds this cache.
            for slot in self.slots.iter_mut() {
                *slot = JitSlot::Unseen;
            }
            self.loop_groups.clear();
            // Metered code cannot reuse any reader plan or negative entry.
            // Drop the caller table as well as the bodies it owns.
            self.borrowed_plans = borrowed_calls::Plans::default();
            self.arena = ExecCodeArena::new();
        }
    }

    /// True iff `module` is the exact immutable `Arc<VbcModule>` this cache
    /// was constructed for.
    #[inline]
    pub fn is_bound_to(&self, module: &Arc<VbcModule>) -> bool {
        self.owns_module(module)
    }

    #[inline]
    fn owns_module(&self, module: &VbcModule) -> bool {
        let owner = match &self.owner {
            BodyOwner::Standalone(owner) | BodyOwner::Image(owner) => owner,
        };
        std::ptr::eq(Weak::as_ptr(owner), module) && owner.strong_count() > 0
    }

    #[inline]
    fn bind_bodies<'m>(&self, module: &'m VbcModule) -> Option<BoundBodies<'m>> {
        if !self.owns_module(module) {
            return None;
        }
        let source = match &self.owner {
            BodyOwner::Standalone(_) => FactSource::External(&module.typed_facts),
            BodyOwner::Image(_) => FactSource::Image,
        };
        Some(BoundBodies {
            module,
            limit: self.verified_functions,
            source,
        })
    }

    #[inline]
    fn bind_body<'m>(&self, module: &'m Arc<VbcModule>, id: FunctionId) -> Option<BoundBody<'m>> {
        self.bind_bodies(module)?.bind(id)
    }

    pub fn verified_functions(&self) -> usize {
        self.verified_functions
    }

    pub fn arena_code_bytes(&self) -> usize {
        self.arena.total_code_bytes()
    }

    pub fn live_frame_exits(&self) -> LiveFrameExits {
        self.exits
    }

    #[cfg(feature = "dispatch_samples")]
    pub fn native_window_returns(&self) -> NativeWindowReturns {
        self.native_returns
    }

    pub fn runtime_bridge_stats(&self) -> RuntimeBridgeStats {
        self.runtime_bridge
    }

    /// Original OSR returns avoided by fully completed loop chains.
    /// Separate from actual transfers back to the interpreter.
    pub fn joined_osr_exits(&self) -> u64 {
        self.joined_osr_exits
    }

    pub fn arena_mapped_bytes(&self) -> usize {
        self.arena.total_mapped_bytes()
    }

    pub fn arena_slab_count(&self) -> usize {
        self.arena.slab_count()
    }

    /// This is a negative decision for the whole function only. A pending
    /// or compiled loop is still eligible at its own PC. An unseen slot
    /// includes depth cutoffs, which can compile from a shallower caller.
    /// On a mode change select_metering must invalidate the old routes.
    #[inline]
    fn declined_body(&self, module: &Arc<VbcModule>, id: FunctionId, metered: bool) -> bool {
        matches!(
            self.slots.get(id.0 as usize),
            Some(JitSlot::CheckLoops(_) | JitSlot::Loops(_) | JitSlot::Interpreted)
        ) && self.metered == Some(metered)
            && self.is_bound_to(module)
    }

    /// Direct entry cannot retire exact instruction counts. Use the same
    /// budget, poll and near-overflow decision as a freshly pushed frame.
    #[inline]
    pub(crate) fn skip_direct_entry(&self, state: &InterpreterState, id: FunctionId) -> bool {
        live_allowance(state, state.config.max_instructions).is_some()
            || self.declined_body(&state.module, id, false)
    }

    /// Portable execution may take over only after both native routes
    /// declined the function for the bound image and current metering mode.
    #[cfg(feature = "portable_loops")]
    #[inline]
    pub(crate) fn declined_function(&self, module: &Arc<VbcModule>, id: FunctionId) -> bool {
        self.is_bound_to(module)
            && matches!(self.slots.get(id.0 as usize), Some(JitSlot::Interpreted))
    }

    /// Probe an already compiled loop or request one lazy verification.
    #[inline]
    pub fn may_have_osr_at(
        &self,
        module: &Arc<VbcModule>,
        func_id: FunctionId,
        pc: u32,
    ) -> bool {
        self.osr_site(module, func_id, pc).is_some()
    }

    #[inline]
    fn osr_site(&self, module: &Arc<VbcModule>, id: FunctionId, pc: u32) -> Option<OsrSite> {
        if !self.is_bound_to(module) {
            return None;
        }
        match self.slots.get(id.0 as usize)? {
            JitSlot::CheckLoops(_) => Some(OsrSite::Prepare),
            JitSlot::Loops(group) => self.loop_groups[*group].locate(pc).map(OsrSite::Installed),
            _ => None,
        }
    }

    /// Lazily verify and compile outermost pure numeric/array loop regions inside
    /// `func_id`, returning the matching [`CompiledOsrLoop`] for `entry_pc`.
    pub fn get_or_compile_osr_loop(
        &mut self,
        module: &Arc<VbcModule>,
        func_id: FunctionId,
        entry_pc: u32,
    ) -> Option<&CompiledOsrLoop> {
        let site = self.osr_site(module, func_id, entry_pc)?;
        self.prepare_osr_site(module, func_id, site);
        self.installed_osr_loop(func_id, entry_pc, site)
    }

    #[inline]
    fn prepare_osr_site(&mut self, module: &VbcModule, id: FunctionId, site: OsrSite) {
        let idx = id.0 as usize;
        if let OsrSite::Prepare = site
            && let Some(JitSlot::CheckLoops(candidate)) = self.slots.get(idx)
        {
            self.compile_osr_slot(module, idx, *candidate);
        }
    }

    // Metering changes can revoke all installations between probe and use.
    // Select the current function's table again and require the exact PC.
    #[inline]
    fn installed_osr_loop(&self, id: FunctionId, pc: u32, site: OsrSite) -> Option<&CompiledOsrLoop> {
        let JitSlot::Loops(group) = self.slots.get(id.0 as usize)? else {
            return None;
        };
        let group = &self.loop_groups[*group];
        let index = match site {
            OsrSite::Prepare => group.locate(pc)?,
            OsrSite::Installed(index) => index,
        };
        group.entries.get(index).filter(|entry| entry.entry_pc == pc)
    }

    fn compile_osr_slot(
        &mut self,
        module: &VbcModule,
        idx: usize,
        candidate: verify::LoopCandidate,
    ) {
        debug_assert!(matches!(self.slots[idx], JitSlot::CheckLoops(_)));
        let Some(bodies) = self.bind_bodies(module) else {
            return;
        };
        let metered = *self.metered.get_or_insert(false);
        let mut chains = List::new();
        #[cfg(feature = "dispatch_samples")]
        let mut scan = osr_samples::LoopScan::default();
        let mut scalars = verify::ScalarCalls::new(bodies, metered);
        let verified_loops = candidate.verify_scanned(
            module,
            &mut chains,
            #[cfg(feature = "dispatch_samples")]
            Some(&mut scan),
            &mut |callee_id| {
                if callee_id.0 as usize >= self.verified_functions {
                    return CalleeResolution::Unavailable;
                }
                if let Some(lowering) = scalars.resolve(callee_id) {
                    return lowering;
                }
                match self.compile_callee_for_osr(module, callee_id, 1) {
                    CalleeResolution::Native(nc) => CalleeResolution::Native(nc),
                    _ => CalleeResolution::Unavailable,
                }
            },
        );
        #[cfg(feature = "dispatch_samples")]
        let candidates = !verified_loops.is_empty() || !chains.is_empty();
        let compiled = Self::install_osr_group(
            &mut self.arena,
            verified_loops,
            chains,
            metered,
            module,
            &self.slots,
        );
        #[cfg(feature = "dispatch_samples")]
        self.osr_samples.record_admission(
            FunctionId(idx as u32),
            None,
            metered,
            if !compiled.is_empty() {
                "osr_installed"
            } else if candidates {
                "osr_install_declined"
            } else {
                "osr_no_verified_loop"
            },
            None,
        );
        #[cfg(feature = "dispatch_samples")]
        self.osr_samples.record_scan(FunctionId(idx as u32), metered, scan);
        self.slots[idx] = if compiled.is_empty() {
            JitSlot::Interpreted
        } else {
            let group = self.loop_groups.len();
            self.loop_groups.push(OsrGroup::new(compiled));
            JitSlot::Loops(group)
        };
    }

    fn prepare_osr_loop(
        mut osr: VerifiedOsrLoop,
        metered: bool,
        module: &VbcModule,
        slots: &[JitSlot],
    ) -> Option<PreparedOsrLoop> {
        if metered
            && (osr.region.has_inline_ref_deref
                || osr
                    .region
                    .instructions
                    .iter()
                    .any(|it| !it.deopt_to_tier0 && it.ref_call.is_some())
                || !osr.region.direct_methods.is_empty())
        {
            return None;
        }
        if !verify::expand_inline_leaves(&mut osr.region) {
            return None;
        }
        let window_words = osr_window_words(&osr)?;
        let bounds = segment_bounds(&osr.region, module, slots)?;
        let emitted = emit_host_region(&osr.region, metered).ok()?;
        let resumes = OsrResumes::compile(&mut osr, &emitted.deopt_pcs)?;
        Some(PreparedOsrLoop {
            osr,
            window_words,
            bounds,
            emitted,
            resumes,
        })
    }

    fn finalize_osr_loop(prepared: PreparedOsrLoop, ptr: std::ptr::NonNull<u8>) -> CompiledOsrLoop {
        let PreparedOsrLoop {
            osr,
            window_words,
            bounds,
            resumes,
            ..
        } = prepared;
        CompiledOsrLoop {
            chain: None,
            entry_pc: osr.entry_pc,
            exits: OsrNormalExits::new(osr.exit_pcs, &resumes),
            entry_ptr: ptr.as_ptr() as usize,
            frame_reg_count: osr.region.frame_reg_count,
            window_words,
            view_params: osr.region.view_params,
            live_in_scalars: osr.live_in_scalars,
            nested_frames: bounds.frames,
            nested_registers: bounds.registers,
            max_segment_steps: bounds.steps,
            resumes,
            joined_exits: 0,
            has_runtime_ops: osr.region.has_runtime_ops,
            has_inline_ref_deref: osr.region.has_inline_ref_deref,
            has_ref_calls: osr
                .region
                .instructions
                .iter()
                .any(|it| !it.deopt_to_tier0 && it.ref_call.is_some()),
            direct_methods: osr.region.direct_methods,
        }
    }

    fn install_osr_group(
        arena: &mut ExecCodeArena,
        singles: List<VerifiedOsrLoop>,
        chains: List<VerifiedOsrLoop>,
        metered: bool,
        module: &VbcModule,
        slots: &[JitSlot],
    ) -> List<CompiledOsrLoop> {
        Self::install_osr_group_with(arena, singles, chains, |osr| {
            Self::prepare_osr_loop(osr, metered, module, slots)
        })
    }

    fn install_osr_group_with(
        arena: &mut ExecCodeArena,
        singles: List<VerifiedOsrLoop>,
        chains: List<VerifiedOsrLoop>,
        mut prepare: impl FnMut(VerifiedOsrLoop) -> Option<PreparedOsrLoop>,
    ) -> List<CompiledOsrLoop> {
        let count = singles.len();
        let prepared: List<_> = singles.into_iter().filter_map(&mut prepare).collect();
        // Validate optional chains against the original prepared entries.
        // Never link a chain if even one individual loop failed preparation.
        let mut targets = List::new();
        for long in chains {
            if prepared.len() != count {
                break;
            }
            let Ok(head) = prepared.binary_search_by_key(&long.entry_pc, |e| e.osr.entry_pc)
            else {
                continue;
            };
            let Some(&end) = long.exit_pcs.last() else {
                continue;
            };
            let next = prepared.as_slice().partition_point(|e| e.osr.entry_pc < end);
            let Some(skipped) = next.checked_sub(head + 1) else {
                continue;
            };
            let Ok(joined) = u16::try_from(skipped) else {
                continue;
            };
            // Ordinary chains have no internal side exits. Additional
            // guarded pairs must retain the exact original head exits.
            let contract = if long
                .region
                .instructions
                .iter()
                .take(long.region.instructions.len() - long.exit_pcs.len())
                .any(|op| op.deopt_to_tier0)
            {
                let [start] = prepared[head].osr.exit_pcs.as_slice() else {
                    continue;
                };
                if joined != 1 {
                    continue;
                }
                let Some(c) = verify::guarded_join::Contract::link(
                    &long,
                    *start,
                    prepared[head + 1].osr.entry_pc,
                ) else {
                    continue;
                };
                Some(c)
            } else {
                None
            };
            if let Some(p) = prepare(long) {
                let contract = if let Some(c) = contract {
                    let short = &prepared[head];
                    if p.window_words < short.window_words
                        || p.osr.region.frame_reg_count != short.osr.region.frame_reg_count
                        || p.osr.region.view_params != short.osr.region.view_params
                        || !p.osr.live_in_scalars.starts_with(&short.osr.live_in_scalars)
                        || short.resumes.rows.keys().any(|&pc| {
                            pc < c.side
                                && !short.osr.exit_pcs.contains(&pc)
                                && p.resumes.at(pc).is_none()
                        })
                        || p.resumes
                            .rows
                            .keys()
                            .any(|&pc| pc < c.side && short.resumes.at(pc).is_none())
                    {
                        continue;
                    }
                    let Some(rows) = GuardedRows::bind(c, &p.resumes) else {
                        continue;
                    };
                    Some(rows)
                } else {
                    None
                };
                targets.push((head, joined, contract, p));
            }
        }

        // All entries share one publication, including the last page on
        // page-sealing hosts. On refusal try only the independent entries
        // once. No address from the failed batch may be installed.
        let n = prepared.len();
        let chunks: List<_> = prepared
            .iter()
            .chain(targets.iter().map(|(_, _, _, p)| p))
            .map(|p| p.emitted.code.as_slice())
            .collect();
        let ptrs = match arena.allocate_batch(&chunks) {
            Ok(ptrs) => ptrs,
            Err(_) if !targets.is_empty() => {
                let Ok(ptrs) = arena.allocate_batch(&chunks.as_slice()[..n]) else {
                    return List::new();
                };
                ptrs
            }
            Err(_) => return List::new(),
        };
        let mut ptrs = ptrs.into_iter();
        let mut installed: List<_> = prepared
            .into_iter()
            .zip(&mut ptrs)
            .map(|(p, ptr)| Self::finalize_osr_loop(p, ptr))
            .collect();
        for ((head, joined, contract, p), ptr) in targets.into_iter().zip(ptrs) {
            let mut chain = Self::finalize_osr_loop(p, ptr);
            if let Some(c) = contract {
                chain.exits = OsrNormalExits::Guarded(Box::new(c));
            }
            chain.joined_exits = joined;
            installed[head].chain = Some(Box::new(chain));
        }
        installed
    }

    /// Lazily verify and compile `func_id` (and up to `MAX_CALLEE_COMPILE_DEPTH`
    /// levels of verified pure-scalar callees), caching the compact entry inside
    /// this image's W^X arena. Fails closed (`None`) if `module` does not match
    /// the bound image.
    pub fn get_or_compile(
        &mut self,
        module: &Arc<VbcModule>,
        func_id: FunctionId,
    ) -> Option<&CompiledEntry> {
        if !self.is_bound_to(module) {
            return None;
        }
        let idx = func_id.0 as usize;
        if idx >= self.verified_functions {
            return None;
        }
        if matches!(self.slots[idx], JitSlot::Unseen) {
            let _ = self.compile_slot(module.as_ref(), func_id, 0);
        }
        match &self.slots[idx] {
            JitSlot::Compiled(entry) => Some(entry.as_ref()),
            _ => None,
        }
    }

    fn compile_callee(
        &mut self,
        module: &VbcModule,
        callee_id: FunctionId,
        depth: usize,
    ) -> CalleeResolution {
        if depth > MAX_CALLEE_COMPILE_DEPTH {
            return CalleeResolution::DepthExceeded;
        }
        let idx = callee_id.0 as usize;
        if idx >= self.verified_functions {
            return CalleeResolution::Unavailable;
        }
        // Only compile_slot publishes entries. Its immutable image and
        // descriptor verdict also cover every later caller of this slot.
        if matches!(self.slots[idx], JitSlot::Unseen) {
            match self.compile_slot(module, callee_id, depth) {
                CompileSlotOutcome::Compiled => {}
                CompileSlotOutcome::DepthExceeded => return CalleeResolution::DepthExceeded,
                CompileSlotOutcome::Rejected => return CalleeResolution::Unavailable,
            }
        }
        match &self.slots[idx] {
            JitSlot::Compiled(entry) => {
                // Only pure-scalar or strictly read-only view callees may be
                // invoked directly from native callers: a callee deopt resumes
                // at the caller's `Call` PC, which is observationally exact
                // only when the callee performs zero heap writes.
                if !entry.can_link_read_only() {
                    return CalleeResolution::Unavailable;
                }
                // A precompiled child may have been admitted at a shallower
                // depth. Recheck its entire chain before linking this edge.
                if usize::from(entry.nested_frames) > MAX_CALLEE_COMPILE_DEPTH - depth {
                    return CalleeResolution::DepthExceeded;
                }
                let mut callee_view_params = [None; MAX_JIT_VIEWS];
                for (i, &vp) in entry.view_params.iter().enumerate() {
                    callee_view_params[i] = Some(vp);
                }
                CalleeResolution::Native(VerifiedNativeCall {
                    entry_ptr: entry.entry_ptr(),
                    fast_entry_ptr: entry.fast_entry_ptr(),
                    callee_func_id: callee_id,
                    callee_is_bridged_tagged: false,
                    callee_is_bridged_ref_owner: false,
                    callee_reg_count: entry.register_count(),
                    callee_return_kind: entry.return_slot_kind(),
                    callee_has_backedge: entry.has_backedge(),
                    callee_max_segment_steps: entry.max_segment_steps,
                    callee_view_params,
                    callee_view_count: entry.view_params.len() as u8,
                })
            }
            _ => CalleeResolution::Unavailable,
        }
    }

    fn compile_callee_for_osr(
        &mut self,
        module: &VbcModule,
        callee_id: FunctionId,
        depth: usize,
    ) -> CalleeResolution {
        if depth > MAX_CALLEE_COMPILE_DEPTH {
            return CalleeResolution::DepthExceeded;
        }
        let idx = callee_id.0 as usize;
        if idx >= self.verified_functions {
            return CalleeResolution::Unavailable;
        }
        if matches!(self.slots[idx], JitSlot::Unseen) {
            match self.compile_slot(module, callee_id, depth) {
                CompileSlotOutcome::Compiled => {}
                CompileSlotOutcome::DepthExceeded => return CalleeResolution::DepthExceeded,
                CompileSlotOutcome::Rejected => return CalleeResolution::Unavailable,
            }
        }
        match &self.slots[idx] {
            JitSlot::Compiled(entry) => {
                if usize::from(entry.nested_frames) > MAX_CALLEE_COMPILE_DEPTH - depth {
                    return CalleeResolution::DepthExceeded;
                }
                if entry.can_link_read_only() {
                    let mut callee_view_params = [None; MAX_JIT_VIEWS];
                    for (i, &vp) in entry.view_params.iter().enumerate() {
                        callee_view_params[i] = Some(vp);
                    }
                    CalleeResolution::Native(VerifiedNativeCall {
                        entry_ptr: entry.entry_ptr(),
                        fast_entry_ptr: entry.fast_entry_ptr(),
                        callee_func_id: callee_id,
                        callee_is_bridged_tagged: false,
                        callee_is_bridged_ref_owner: false,
                        callee_reg_count: entry.register_count(),
                        callee_return_kind: entry.return_slot_kind(),
                        callee_has_backedge: entry.has_backedge(),
                        callee_max_segment_steps: entry.max_segment_steps,
                        callee_view_params,
                        callee_view_count: entry.view_params.len() as u8,
                    })
                } else if entry.can_link_bridged_tagged() {
                    CalleeResolution::Native(VerifiedNativeCall {
                        entry_ptr: entry.entry_ptr(),
                        fast_entry_ptr: None,
                        callee_func_id: callee_id,
                        callee_is_bridged_tagged: true,
                        callee_is_bridged_ref_owner: false,
                        callee_reg_count: entry.register_count(),
                        callee_return_kind: ScalarSlotKind::TaggedValue,
                        callee_has_backedge: entry.has_backedge(),
                        callee_max_segment_steps: entry.max_segment_steps,
                        callee_view_params: [None; MAX_JIT_VIEWS],
                        callee_view_count: 0,
                    })
                } else if let Some(ret_kind) = entry.can_link_bridged_ref_owner(module, callee_id) {
                    let mut callee_view_params = [None; MAX_JIT_VIEWS];
                    for (i, &vp) in entry.view_params.iter().enumerate() {
                        callee_view_params[i] = Some(vp);
                    }
                    CalleeResolution::Native(VerifiedNativeCall {
                        entry_ptr: entry.entry_ptr(),
                        fast_entry_ptr: None,
                        callee_func_id: callee_id,
                        callee_is_bridged_tagged: false,
                        callee_is_bridged_ref_owner: true,
                        callee_reg_count: entry.register_count(),
                        callee_return_kind: ret_kind,
                        callee_has_backedge: entry.has_backedge(),
                        callee_max_segment_steps: entry.max_segment_steps,
                        callee_view_params,
                        callee_view_count: entry.view_params.len() as u8,
                    })
                } else {
                    CalleeResolution::Unavailable
                }
            }
            _ => CalleeResolution::Unavailable,
        }
    }

    fn compile_slot(
        &mut self,
        module: &VbcModule,
        func_id: FunctionId,
        depth: usize,
    ) -> CompileSlotOutcome {
        let idx = func_id.0 as usize;
        if idx >= self.verified_functions || !matches!(self.slots[idx], JitSlot::Unseen) {
            return CompileSlotOutcome::Rejected;
        }
        let Some(bodies) = self.bind_bodies(module) else {
            return CompileSlotOutcome::Rejected;
        };
        self.slots[idx] = JitSlot::Compiling;
        let metered = *self.metered.get_or_insert(false);
        let mut pending = None;
        let mut scalars = verify::ScalarCalls::new(bodies, metered);
        let verified = verify::verify_bound_region(
            bodies,
            func_id,
            depth == 0,
            &mut pending,
            &mut |callee_id| {
                if depth >= MAX_CALLEE_COMPILE_DEPTH {
                    return CalleeResolution::DepthExceeded;
                }
                if callee_id.0 as usize >= self.verified_functions {
                    return CalleeResolution::Unavailable;
                }
                if let Some(lowering) = scalars.resolve(callee_id) {
                    return lowering;
                }
                self.compile_callee(module, callee_id, depth + 1)
            },
        );
        #[cfg(feature = "dispatch_samples")]
        if let Err(reason) = &verified {
            self.osr_samples.reject_body(func_id, depth, metered, reason);
        }
        let fallback = || pending.map_or(JitSlot::Interpreted, JitSlot::CheckLoops);
        let mut region = match verified {
            Ok(r) => r,
            Err(JitRejectReason::CalleeDepthExceeded { .. }) => {
                // Depth cutoff is caller-context-dependent: leave slot Unseen so a
                // shallower call path or direct invocation can still compile it.
                self.slots[idx] = JitSlot::Unseen;
                return CompileSlotOutcome::DepthExceeded;
            }
            Err(JitRejectReason::DecodeFailed { .. } | JitRejectReason::RegionTooLarge { .. }) => {
                // Both paths use the canonical decoder and the same cap.
                self.slots[idx] = JitSlot::Interpreted;
                return CompileSlotOutcome::Rejected;
            }
            Err(_) => {
                self.slots[idx] = fallback();
                return CompileSlotOutcome::Rejected;
            }
        };

        if !verify::expand_inline_leaves(&mut region) {
            self.slots[idx] = fallback();
            #[cfg(feature = "dispatch_samples")]
            self.osr_samples
                .record_admission(func_id, Some(depth), metered, "inline_expansion", None);
            return CompileSlotOutcome::Rejected;
        }
        let Some(bounds) = segment_bounds(&region, module, &self.slots) else {
            self.slots[idx] = fallback();
            #[cfg(feature = "dispatch_samples")]
            self.osr_samples
                .record_admission(func_id, Some(depth), metered, "segment_bounds", None);
            return CompileSlotOutcome::Rejected;
        };
        let Ok(emitted) = emit_host_region(&region, metered) else {
            self.slots[idx] = fallback();
            #[cfg(feature = "dispatch_samples")]
            self.osr_samples
                .record_admission(func_id, Some(depth), metered, "emit_failed", None);
            return CompileSlotOutcome::Rejected;
        };
        let Ok(ptr) = self.arena.allocate(emitted.code.as_slice()) else {
            self.slots[idx] = fallback();
            #[cfg(feature = "dispatch_samples")]
            self.osr_samples
                .record_admission(func_id, Some(depth), metered, "arena_failed", None);
            return CompileSlotOutcome::Rejected;
        };
        let deopt_slot_maps = take_deopt_rows(&mut region, &emitted.deopt_pcs);

        let entry_ptr = ptr.as_ptr() as usize;
        let fast_entry_ptr = emitted
            .fast_entry_offset
            .map(|off| entry_ptr.wrapping_add(off));
        let entry = CompiledEntry {
            entry_ptr,
            fast_entry_ptr,
            code_bytes: emitted.code.len(),
            register_count: region.register_count,
            frame_reg_count: region.frame_reg_count,
            param_reps: region.param_reps,
            view_params: region.view_params,
            return_rep: region.return_rep,
            returns_unit: region.returns_unit,
            returns_tagged_value: region.returns_tagged_value,
            has_backedge: bounds.backedge,
            nested_frames: bounds.frames,
            nested_registers: bounds.registers,
            max_segment_steps: bounds.steps,
            has_deopt_ops: region.has_deopt_ops,
            has_runtime_ops: region.has_runtime_ops,
            bytecode_digest: region.bytecode_digest,
            deopt_slot_maps,
        };
        self.slots[idx] = JitSlot::Compiled(Box::new(entry));
        #[cfg(feature = "dispatch_samples")]
        self.osr_samples
            .record_admission(func_id, Some(depth), metered, "body_installed", None);
        CompileSlotOutcome::Compiled
    }
}

/// Outcome of attempting to run the live top frame through the opt-in baseline JIT.
///
/// Kept `Copy` and `<= 16` bytes so the Tier-0 dispatch loop never emits
/// `Drop` glue or unwind landing pads on the normal hot path; any cold
/// runtime-bridge error is parked on [`JitCache::pending_runtime_error`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum LiveJitStep {
    /// Function not eligible or argument unboxing bailed — proceed with Tier-0.
    Skipped,
    /// Guard failed before the first instruction. Its budget and poll
    /// already belong to the pending Tier-0 operation.
    EntryGuard,
    /// Native execution completed the function and produced its return `Value`.
    ReturnedValue(Value),
    /// Native execution exited early (`FuelExhausted`, `DivisionByZero`, or
    /// `DeoptToTier0`) after materializing all live scalar registers and exact
    /// `vbc_pc` onto the active Tier-0 frame.
    Deopted,
    /// A callback-free OSR region reached its normal, unpaid successor
    /// after committing all guest state. The original frame is still active.
    OsrNormal,
    /// A native runtime bridge operation raised a typed [`InterpreterError`]
    /// at exact `(pc, opcode)` after materializing live registers; the error
    /// payload is stored in `JitCache::pending_runtime_error` for routing into
    /// `handle_dispatch_error` (T6963).
    RuntimeError { pc: u32, opcode: u8 },
}

const _: () = assert!(size_of::<LiveJitStep>() <= 2 * size_of::<usize>());

/// Live body entries define a dense prefix. Load it directly into the
/// final window before clearing its remaining locals and inline scratch.
fn load_parameters<'a>(
    state: &InterpreterState,
    regs: &'a mut [MaybeUninit<i64>],
    reps: &[ValueRep],
    view_params: &[VerifiedArrayViewParam],
    read: impl Fn(usize) -> Value,
) -> Option<&'a mut [i64]> {
    let (params, locals) = regs.split_at_mut_checked(reps.len())?;
    // The verifier classifies every non-scalar parameter as either a borrowed
    // view or a concrete `TaggedValue` (`Text`). A view's zero register is a
    // placeholder, never a raw guest pointer.
    for (idx, slot) in params.iter_mut().enumerate() {
        let rep = reps[idx];
        let word = if verify::is_scalar_rep(rep) {
            unbox_slot_kind(read(idx), verify::rep_to_slot_kind(rep))?
        } else if rep == ValueRep::TaggedValue
            && !view_params.iter().any(|vp| usize::from(vp.param_idx) == idx)
        {
            // A direct identity return can reach Ret without any text opcode.
            // Validate the input here, including its current backing allocation.
            use crate::interpreter::dispatch_table::handlers::text_storage::TextStorage;
            let val = read(idx);
            if !val.is_small_string() && TextStorage::checked(state, val).is_err() {
                return None;
            }
            val.to_bits() as i64
        } else {
            0
        };
        slot.write(word);
    }
    locals.fill(MaybeUninit::new(0));
    // SAFETY: split_at_mut_checked partitions the whole slice. Each parameter
    // was written once, including every view placeholder. An invalid argument
    // returns before this point. All remaining slots were initialized above.
    Some(unsafe { regs.assume_init_mut() })
}

fn box_slot_value(raw: i64, kind: ScalarSlotKind) -> InterpreterResult<Value> {
    match kind {
        ScalarSlotKind::Float => Ok(Value::from_f64(f64::from_bits(raw as u64))),
        ScalarSlotKind::Bool => Ok(Value::from_bool(raw != 0)),
        ScalarSlotKind::TaggedValue
        | ScalarSlotKind::TextList
        | ScalarSlotKind::OwnedRecord { .. }
        | ScalarSlotKind::ArrayView {
            param_idx: verify::LOCAL_OWNED_VIEW_PARAM,
            ..
        } => Ok(Value::from_bits(raw as u64)),
        ScalarSlotKind::Unit
        | ScalarSlotKind::ArrayView { .. }
        | ScalarSlotKind::RecordView { .. } => Ok(Value::unit()),
        ScalarSlotKind::Int | ScalarSlotKind::Unknown | ScalarSlotKind::Dead => {
            Ok(Value::try_from_i64(raw)?)
        }
    }
}

/// OSR and frame deoptimization can both return a wide integer untouched.
/// Keep its table entry instead of allocating a duplicate on each transfer.
#[inline]
fn restore_scalar(
    state: &mut InterpreterState,
    base: u32,
    reg: Reg,
    raw: i64,
    kind: ScalarSlotKind,
) -> InterpreterResult<()> {
    use crate::value::{MAX_SMALL_INT, MIN_SMALL_INT};

    if kind == ScalarSlotKind::Int && !(MIN_SMALL_INT..=MAX_SMALL_INT).contains(&raw) {
        let old = state.registers.get(base, reg);
        if old.try_as_u64_bits() == Some(raw as u64) {
            return Ok(());
        }
    }
    state.registers.set(base, reg, box_slot_value(raw, kind)?);
    Ok(())
}

fn box_return_value(raw: i64, entry: &CompiledEntry) -> InterpreterResult<Value> {
    if entry.returns_unit() {
        return Ok(Value::unit());
    }
    if entry.returns_tagged_value() {
        return Ok(Value::from_bits(raw as u64));
    }
    match entry.return_rep() {
        ValueRep::UnboxedI64 => Ok(Value::try_from_i64(raw)?),
        ValueRep::UnboxedF64 => Ok(Value::from_f64(f64::from_bits(raw as u64))),
        ValueRep::UnboxedBool => Ok(Value::from_bool(raw != 0)),
        _ => Ok(Value::unit()),
    }
}

/// Attempt zero-frame direct native invocation of a verified scalar or view
/// callee directly from `calls::enter_body` (`Call`) or `calls::enter_method_body`
/// (`CallM`) (T6607).
///
/// The caller has already verified unmetered/non-suspending/non-tracing/
/// convention preconditions and passes `caller_base`, optional method `receiver`,
/// caller `resume_pc`, and remaining register capacity `max_reg_room`.
///
/// - On normal return: completes in zero frames (`Ok(true)`).
/// - On deopt of a strictly read-only callee: leaves `state` untouched and
///   returns `Ok(false)` so Tier-0 enters normally from `pc = 0`.
/// - On deopt of a writable (`&mut` view) callee: lazily materializes the callee
///   frame at exact `(vbc_pc, regs)` so earlier writes are NEVER replayed, and
///   returns `Ok(true)` so Tier-0 resumes cleanly at `vbc_pc`.
#[inline]
pub(crate) fn try_execute_direct_call(
    state: &mut InterpreterState,
    caller_base: u32,
    func_id: FunctionId,
    receiver: Option<Value>,
    args: crate::instruction::RegRange,
    dst: Reg,
    resume_pc: u32,
    max_reg_room: usize,
) -> InterpreterResult<bool> {
    if needs_exact_counter(state.global_instruction_count) {
        return Ok(false);
    }
    let Some(mut cache) = state.take_active_baseline_jit() else {
        return Ok(false);
    };

    let total_args = usize::from(args.count) + usize::from(receiver.is_some());
    let read_arg = |registers: &crate::interpreter::RegisterFile, idx: usize| -> Value {
        match receiver {
            Some(recv) if idx == 0 => recv,
            Some(_) => registers.get(caller_base, Reg(args.start.0.saturating_add((idx - 1) as u16))),
            None => registers.get(caller_base, Reg(args.start.0.saturating_add(idx as u16))),
        }
    };

    // Writable deopt pushes a callee frame. Capture the original caller first.
    #[cfg(all(feature = "heap_census", feature = "dispatch_samples"))]
    let direct_caller = state
        .call_stack
        .current()
        .filter(|frame| frame.pc == resume_pc)
        .map(|frame| frame.function);

    enum DirectOutcome {
        Fallback,
        Returned,
        WritableDeopt,
    }

    // Only the pre-entry guards and read-only deopts may restart at pc 0.
    // Every error after a writable entry is terminal for this invocation.
    #[cfg(feature = "dispatch_samples")]
    let mut physical = cache.native_returns.direct;
    let outcome = (|| -> InterpreterResult<DirectOutcome> {
        cache.select_metering(false);
        let Some(entry) = cache.get_or_compile(&state.module, func_id) else {
            return Ok(DirectOutcome::Fallback);
        };
        if entry.has_deopt_ops
            || entry.has_runtime_ops
            || !fits_unmetered(
                state.global_instruction_count,
                entry.max_segment_steps,
                entry.has_backedge,
            )
            || entry.param_reps().len() != total_args
            || !state
                .call_stack
                .can_push_frames(1 + usize::from(entry.nested_frames))
            || usize::from(entry.frame_reg_count) + entry.nested_registers as usize > max_reg_room
        {
            return Ok(DirectOutcome::Fallback);
        }

        let param_reps = entry.param_reps();
        let view_params = entry.view_params();
        let mut stack_views = [JitArrayView::default(); MAX_JIT_VIEWS];
        if !view_params.is_empty()
            && !crate::interpreter::dispatch_table::handlers::jit_views::resolve_live_view_table_with_receiver(
                state,
                caller_base,
                receiver,
                args.start.0,
                view_params,
                &mut stack_views,
            )
        {
            return Ok(DirectOutcome::Fallback);
        }
        let active_views = &stack_views[..view_params.len()];
        let mut storage = EMPTY_WINDOW;
        let reg_count = entry.register_count();
        let regs = register_prefix(&mut storage, reg_count)?;
        let Some(regs) = load_parameters(state, regs, param_reps, view_params, |idx| {
            read_arg(&state.registers, idx)
        }) else {
            return Ok(DirectOutcome::Fallback);
        };

        let exit = run_counted_window(
            entry.entry_ptr,
            regs,
            NativeViews::Fixed(active_views),
            NATIVE_FUEL,
            &mut 0,
            #[cfg(feature = "dispatch_samples")]
            &mut physical,
        )?;
        if exit.status != STATUS_NORMAL_RETURN && !view_params.iter().any(|vp| vp.writable) {
            return Ok(DirectOutcome::Fallback);
        }
        state.global_instruction_count = state
            .global_instruction_count
            .saturating_add(exit.consumed(NATIVE_FUEL));
        if exit.status == STATUS_NORMAL_RETURN {
            let boxed = box_return_value(exit.value, entry)?;
            state.set_reg(dst, boxed);
            return Ok(DirectOutcome::Returned);
        }

        // Earlier guest stores are visible. Borrow the slot map and register
        // window until the exact suspended frame has been restored.
        // Only the descriptor's registers belong to the guest frame. Inlined
        // leaves may have extended the native window with private temporaries.
        let guest_width = entry.frame_reg_count;
        let new_base = state.call_stack.push_frame(func_id, guest_width, resume_pc, dst)?;
        if let Err(new_top) = state.registers.try_push_frame(guest_width) {
            let _ = state.call_stack.pop_frame();
            return Err(crate::interpreter::RegisterFile::frame_overflow(new_top));
        }
        for idx in 0..total_args {
            let val = read_arg(&state.registers, idx);
            state.registers.set(new_base, Reg(idx as u16), val);
        }
        if let Some(frame) = state.call_stack.current_mut() {
            frame.parameter_convention_checked = true;
        }
        state.record_call();
        state.call_stack.set_pc(exit.vbc_pc);
        materialize_live_regs(
            state,
            new_base,
            guest_width,
            regs,
            entry.slot_kinds_at_pc(exit.vbc_pc),
            active_views,
        )?;
        Ok(DirectOutcome::WritableDeopt)
    })();

    match &outcome {
        Ok(DirectOutcome::Returned) => {
            cache.exits.returned = cache.exits.returned.saturating_add(1);
            #[cfg(all(feature = "heap_census", feature = "dispatch_samples"))]
            state
                .heap
                .census_direct_exit(direct_caller, resume_pc, func_id, "jit_direct_return");
        }
        Ok(DirectOutcome::WritableDeopt) => {
            cache.exits.deoptimized = cache.exits.deoptimized.saturating_add(1);
            #[cfg(all(feature = "heap_census", feature = "dispatch_samples"))]
            state
                .heap
                .census_direct_exit(direct_caller, resume_pc, func_id, "jit_direct_writable_deopt");
        }
        Ok(DirectOutcome::Fallback) | Err(_) => {}
    }
    #[cfg(feature = "dispatch_samples")]
    {
        cache.native_returns.direct = physical;
    }
    state.baseline_jit = Some(cache);
    Ok(!matches!(outcome?, DirectOutcome::Fallback))
}

/// Attempt to execute the freshly validated top frame `(func_id, pc == 0)` via
/// the Verum-owned baseline JIT, materializing registers/PC back onto the live
/// [`InterpreterState`] losslessly on any deopt exit.
#[inline]
pub(crate) fn try_execute_live_frame(
    state: &mut InterpreterState,
    func_id: FunctionId,
    max_instructions: u64,
    timeout_deadline: Option<Instant>,
) -> InterpreterResult<LiveJitStep> {
    // Frame conventions have already been validated by dispatch. Decline
    // before detaching the cache or preparing the native register window.
    let allowance = live_allowance(state, max_instructions);
    if state.baseline_jit().is_none_or(|cache| {
        cache.declined_body(&state.module, func_id, allowance.is_some())
    }) {
        return Ok(LiveJitStep::Skipped);
    }
    execute_live_frame(state, func_id, allowance, timeout_deadline)
}

fn execute_live_frame(
    state: &mut InterpreterState,
    func_id: FunctionId,
    allowance: Option<u64>,
    timeout_deadline: Option<Instant>,
) -> InterpreterResult<LiveJitStep> {
    let Some(frame) = state.call_stack.current() else {
        return Ok(LiveJitStep::Skipped);
    };
    if frame.operand_end != u32::MAX || state.pending_call_witness.is_some() {
        return Ok(LiveJitStep::Skipped);
    }
    // Fail closed whenever reverse/Hessian autodiff taping is active so every
    // scalar arithmetic and math op records onto the live VM tape.
    if state.scalar_recording.is_some()
        || state.hessian_input.is_some()
        || !state.grad_reg_nodes.is_empty()
    {
        return Ok(LiveJitStep::Skipped);
    }
    let reg_base = frame.reg_base;
    let frame_reg_count = frame.reg_count;

    // Temporarily move `baseline_jit` out of `state` to avoid aliasing borrows
    // while reading `state.module` and `state.registers`.
    let Some(mut cache) = state.take_active_baseline_jit() else {
        return Ok(LiveJitStep::Skipped);
    };

    let mut bridge = None;
    let mut deferred_error: Option<InterpreterError> = None;
    #[cfg(feature = "dispatch_samples")]
    let mut physical = cache.native_returns.frame;
    let step_result = (|| -> InterpreterResult<LiveJitStep> {
        let metered = allowance.is_some();
        cache.select_metering(metered);
        let Some(entry) = cache.get_or_compile(&state.module, func_id) else {
            return Ok(LiveJitStep::Skipped);
        };
        let _ = entry;
        let JitSlot::Compiled(entry) = &cache.slots[func_id.0 as usize] else {
            return Ok(LiveJitStep::Skipped);
        };
        let jit_slots = cache.slots.as_slice();
        // Let Tier 0 report overflow at the actual Call, after any earlier
        // branch or failure. A skipped native entry has made no writes.
        if entry.frame_reg_count > frame_reg_count
            || (entry.nested_frames != 0
                && (!state.call_stack.can_push_frames(usize::from(entry.nested_frames))
                    || entry.nested_registers as usize > state.registers.frame_room()))
        {
            return Ok(LiveJitStep::Skipped);
        }

        if entry.has_runtime_ops
            && (state
                .registers
                .has_native_cell_in_window(reg_base, entry.frame_reg_count)
                || state.config.typed_copy_limits.max_work == 0
                || state.current_exception.is_some()
                || state.has_active_local_borrows())
        {
            return Ok(LiveJitStep::Skipped);
        }

        // Unbox live argument registers according to verified `TypedExecutionFacts`
        // and validate borrowed List/FixedArray/Record/derived views into inline stack buffers.
        let param_reps = entry.param_reps();
        let view_params = entry.view_params();
        let mut stack_views = [JitArrayView::default(); MAX_JIT_VIEWS];
        if !crate::interpreter::dispatch_table::handlers::jit_views::resolve_live_view_table(
            state,
            reg_base,
            view_params,
            &mut stack_views,
        ) {
            return Ok(LiveJitStep::Skipped);
        }
        let mut fuel: u64 = if state.config.cancel_flag.is_some() || timeout_deadline.is_some() {
            65_536
        } else {
            NATIVE_FUEL
        };
        let before = state.global_instruction_count.saturating_sub(1);
        if let Some(available) = allowance {
            let segments = available / entry.max_segment_steps;
            if segments == 0 {
                return Ok(LiveJitStep::Skipped);
            }
            fuel = fuel.min(segments - 1);
        } else if !fits_unmetered(before, entry.max_segment_steps, entry.has_backedge) {
            return Ok(LiveJitStep::Skipped);
        }

        let mut storage = EMPTY_WINDOW;
        let regs = register_prefix(&mut storage, entry.register_count)?;
        let Some(regs) = load_parameters(state, regs, param_reps, view_params, |idx| {
            state.registers.get(reg_base, Reg(idx as u16))
        }) else {
            return Ok(LiveJitStep::Skipped);
        };
        let view_len = view_params.len();
        let mut retired = 0;
        let active_views = &mut stack_views[..view_len];
        let exit = if entry.has_runtime_ops {
            run_bridged_window(
                entry.entry_ptr,
                regs,
                active_views,
                fuel,
                &mut retired,
                state,
                reg_base,
                jit_slots,
                &[],
                view_params,
                before,
                allowance,
                timeout_deadline,
                &mut bridge,
                #[cfg(feature = "dispatch_samples")]
                &mut physical,
            )?
        } else {
            run_counted_window(
                entry.entry_ptr,
                regs,
                NativeViews::Fixed(active_views),
                fuel,
                &mut retired,
                #[cfg(feature = "dispatch_samples")]
                &mut physical,
            )?
        };

        if metered {
            if retired == 0
                && exit.vbc_pc == 0
                && matches!(exit.status, STATUS_DEOPT_TO_TIER0 | STATUS_DIVISION_BY_ZERO)
            {
                // No native effects or writes. Keep the original parameter
                // carriers, first-step charge and any completed poll.
                return Ok(LiveJitStep::EntryGuard);
            }
            // Undo the speculative first charge. A deopt resumes before the
            // unexecuted command. An exhausted backedge resumes at its target.
            state.global_instruction_count = before + retired;
        } else {
            state.global_instruction_count =
                state.global_instruction_count.saturating_add(exit.consumed(fuel));
        }
        if exit.status == STATUS_NORMAL_RETURN {
            return Ok(LiveJitStep::ReturnedValue(box_return_value(exit.value, entry)?));
        }
        materialize_live_regs(
            state,
            reg_base,
            frame_reg_count,
            regs,
            entry.slot_kinds_at_pc(exit.vbc_pc),
            active_views,
        )?;
        if exit.status == STATUS_RUNTIME_ERROR {
            return Ok(defer_bridge_error(state, exit.vbc_pc, &mut bridge, &mut deferred_error));
        }
        state.call_stack.set_pc(exit.vbc_pc);
        Ok(LiveJitStep::Deopted)
    })();

    // Account once per completed transition, outside the native loop and
    // only after boxing or register materialization succeeded.
    if let Some(completed) = bridge {
        cache.runtime_bridge.merge(completed.stats);
    }
    cache.pending_runtime_error = deferred_error;
    match &step_result {
        Ok(LiveJitStep::ReturnedValue(_)) => {
            // A physical frame retains its caller's continuation, not the
            // Call opcode address. Never infer a varint width by subtraction.
            #[cfg(all(feature = "heap_census", feature = "dispatch_samples"))]
            if let (Some(parent), Some(frame)) =
                (state.call_stack.parent(), state.call_stack.current())
            {
                state.heap.census_iteration_probe(
                    parent.function,
                    frame.return_pc,
                    func_id,
                    "jit_frame_return",
                );
            } else {
                state.heap.census_iteration_probe(func_id, 0, func_id, "jit_root_return");
            }
            cache.exits.returned = cache.exits.returned.saturating_add(1);
        }
        Ok(LiveJitStep::Deopted | LiveJitStep::EntryGuard | LiveJitStep::RuntimeError { .. }) => {
            cache.exits.deoptimized = cache.exits.deoptimized.saturating_add(1);
        }
        Ok(LiveJitStep::OsrNormal) => unreachable!("OSR exit at whole-frame entry"),
        Ok(LiveJitStep::Skipped) | Err(_) => {}
    }
    #[cfg(feature = "dispatch_samples")]
    {
        cache.native_returns.frame = physical;
    }
    state.baseline_jit = Some(cache);
    step_result
}

fn unbox_slot_kind(val: Value, kind: ScalarSlotKind) -> Option<i64> {
    match kind {
        ScalarSlotKind::Int => val.try_as_u64_bits().map(|bits| bits as i64),
        ScalarSlotKind::Float => val.is_float().then(|| val.as_f64().to_bits() as i64),
        ScalarSlotKind::Bool => val.is_bool().then(|| i64::from(val.as_bool())),
        ScalarSlotKind::Unit => val.is_unit().then_some(Value::unit().to_bits() as i64),
        ScalarSlotKind::TaggedValue => Some(val.to_bits() as i64),
        _ => None,
    }
}

/// Native return metadata. Resumable values stay in the caller's window.
struct WindowExit {
    status: u32,
    value: i64,
    vbc_pc: u32,
    remaining_fuel: u64,
}

impl WindowExit {
    #[inline]
    fn consumed(&self, fuel: u64) -> u64 {
        match self.status {
            STATUS_FUEL_EXHAUSTED => fuel,
            STATUS_DIVISION_BY_ZERO => 0,
            _ => fuel.saturating_sub(self.remaining_fuel),
        }
    }
}

/// Ordinary native entries can write payloads but never replace descriptors.
/// A runtime call can move storage and must refresh the very table in the ABI.
enum NativeViews<'a> {
    Fixed(&'a [JitArrayView]),
    #[cfg(target_arch = "aarch64")]
    Reader(&'a mut borrowed_run::Suffix<'a>),
    Refreshable(&'a mut runtime_bridge::JitRuntimeContext),
}

struct BridgeExit {
    stats: RuntimeBridgeStats,
    fault: Option<(u32, u8, InterpreterError)>,
}

/// Called after the relevant resume map has materialized the guest frame.
#[cold]
fn defer_bridge_error(
    state: &mut InterpreterState,
    exit_pc: u32,
    bridge: &mut Option<BridgeExit>,
    deferred: &mut Option<InterpreterError>,
) -> LiveJitStep {
    let (pc, opcode, error) = bridge.as_mut().and_then(|b| b.fault.take()).unwrap_or_else(|| {
        (
            exit_pc,
            crate::instruction::Opcode::MemExtended as u8,
            InterpreterError::InvalidBytecode {
                pc: exit_pc as usize,
                message: "missing runtime bridge error".into(),
            },
        )
    });
    state.call_stack.set_pc(exit_pc.saturating_add(1));
    *deferred = Some(error);
    LiveJitStep::RuntimeError { pc, opcode }
}

/// Only runtime-capable entries need a VM context. Keep its large error
/// slot off both ordinary native paths and collect telemetry exactly once.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn run_bridged_window(
    entry_ptr: usize,
    buf: &mut [i64],
    views: &mut [JitArrayView],
    fuel: u64,
    retired: &mut u64,
    state: &mut InterpreterState,
    reg_base: u32,
    jit_slots: &[JitSlot],
    direct_methods: &[runtime_bridge::DirectMethodEntry],
    params: &[VerifiedArrayViewParam],
    before: u64,
    allowance: Option<u64>,
    deadline: Option<Instant>,
    completed: &mut Option<BridgeExit>,
    #[cfg(feature = "dispatch_samples")] physical: &mut u64,
) -> InterpreterResult<WindowExit> {
    let mut ctx = runtime_bridge::JitRuntimeContext::new(
        state,
        reg_base,
        jit_slots,
        direct_methods,
        views,
        params,
        allowance.map_or(u64::MAX, |a| before.saturating_add(a)),
        before,
        allowance.is_some(),
        deadline,
    );
    let exit = run_counted_window(
        entry_ptr,
        buf,
        NativeViews::Refreshable(&mut ctx),
        fuel,
        retired,
        #[cfg(feature = "dispatch_samples")]
        physical,
    )?;
    if exit.status == STATUS_NORMAL_RETURN {
        ctx.handoff_native_return(state, Value::from_bits(exit.value as u64));
    }
    *completed = Some(BridgeExit {
        stats: ctx.stats,
        fault: ctx
            .pending_error
            .map(|error| (ctx.pending_error_pc, ctx.pending_error_opcode, error)),
    });
    Ok(exit)
}

// Standalone execution and backend probes have no live VM to charge.
#[inline]
fn run_native_window(
    entry_ptr: usize,
    buf: &mut [i64],
    views: NativeViews<'_>,
    fuel: u64,
    retired: &mut u64,
) -> InterpreterResult<WindowExit> {
    run_counted_window(
        entry_ptr,
        buf,
        views,
        fuel,
        retired,
        #[cfg(feature = "dispatch_samples")]
        &mut 0,
    )
}

#[inline]
fn run_counted_window(
    entry_ptr: usize,
    buf: &mut [i64],
    views: NativeViews<'_>,
    fuel: u64,
    retired: &mut u64,
    #[cfg(feature = "dispatch_samples")] physical: &mut u64,
) -> InterpreterResult<WindowExit> {
    #[allow(unused_mut)]
    let mut rem_fuel = fuel;
    let mut out_val: i64 = 0;
    #[allow(unused_mut)]
    let mut deopt_pc: u32 = 0;
    let retired_ptr = std::ptr::from_mut(retired);
    let buf_len = buf.len();
    let buf_ptr = buf.as_mut_ptr();
    // Derive each pointer exactly once. In particular, do not take a fresh
    // exclusive reference to the live counter, register buffer, or table after
    // handing their addresses to the runtime. All aliases end at the native return.
    let (views_ptr, ctx_ptr) = match views {
        NativeViews::Fixed(table) => {
            let ptr = if table.is_empty() {
                std::ptr::null_mut()
            } else {
                table.as_ptr().cast_mut()
            };
            (ptr, std::ptr::null_mut())
        }
        #[cfg(target_arch = "aarch64")]
        NativeViews::Reader(ctx) => (ctx.table(), std::ptr::from_mut(ctx).cast()),
        NativeViews::Refreshable(ctx) => {
            ctx.retired_ptr = retired_ptr;
            ctx.regs_ptr = if buf_len == 0 {
                std::ptr::null_mut()
            } else {
                buf_ptr
            };
            ctx.regs_len = buf_len;
            (ctx.views, std::ptr::from_mut(ctx).cast::<core::ffi::c_void>())
        }
    };
    #[cfg(any(target_arch = "aarch64", target_arch = "x86_64"))]
    let status = {
        // SAFETY: the selected entry is W^X-sealed code emitted for this ABI.
        let entry: JitEntryFn = unsafe { std::mem::transmute(entry_ptr) };
        // SAFETY: ordinary entries initialize the whole frame. OSR entries
        // initialize every slot accessed by the selected region and all its
        // exits. Output cells are disjoint and views/ctx outlive this call.
        let status = unsafe {
            entry(
                buf_ptr,
                &mut rem_fuel,
                &mut out_val,
                &mut deopt_pc,
                views_ptr,
                retired_ptr,
                ctx_ptr,
            )
        };
        #[cfg(feature = "dispatch_samples")]
        {
            *physical = physical.saturating_add(1);
        }
        status
    };
    #[cfg(not(any(target_arch = "aarch64", target_arch = "x86_64")))]
    let status = {
        #[cfg(feature = "dispatch_samples")]
        let _ = physical;
        let _ = (entry_ptr, buf, views_ptr, retired_ptr, ctx_ptr, &mut out_val);
        STATUS_DEOPT_TO_TIER0
    };
    if !matches!(
        status,
        STATUS_NORMAL_RETURN
            | STATUS_FUEL_EXHAUSTED
            | STATUS_DIVISION_BY_ZERO
            | STATUS_DEOPT_TO_TIER0
            | STATUS_RUNTIME_ERROR
    ) {
        return Err(InterpreterError::InvalidBytecode {
            pc: deopt_pc as usize,
            message: format!("unexpected JIT exit status {status}"),
        });
    }
    Ok(WindowExit {
        status,
        value: out_val,
        vbc_pc: deopt_pc,
        remaining_fuel: rem_fuel,
    })
}

// A longer native lifetime must not carry an aliased writable view
// across a former dispatch boundary. Reject even partial byte overlaps.
fn chain_views_disjoint(params: &[VerifiedArrayViewParam], views: &[JitArrayView]) -> bool {
    if params.len() != views.len() {
        return false;
    }
    let extent = |v: &JitArrayView| {
        let start = v.data as usize;
        let bytes = usize::try_from(v.len).ok()?.checked_mul(size_of::<u64>())?;
        Some(start..start.checked_add(bytes)?)
    };
    // As before, even an empty writable peer requires checked arithmetic.
    // No extent is needed for a single view or an entirely read-only set.
    let check = params.len() > 1 && params.iter().any(|p| p.writable);
    let (mut lo, mut hi) = (usize::MAX, 0);
    for (i, a) in params.iter().enumerate() {
        if usize::from(a.view_idx) != i {
            return false;
        }
        if !check {
            continue;
        }
        let Some(left) = extent(&views[i]) else { return false };
        if left.is_empty() {
            continue;
        }
        // All preceding nonempty ranges lie in [lo, hi). Only an
        // intersection with this hull needs individual comparisons.
        if left.start < hi && lo < left.end {
            if i == 1 && (a.writable || params[0].writable) {
                return false;
            }
            for (b, v) in params[..i].iter().zip(views) {
                if !a.writable && !b.writable {
                    continue;
                }
                let Some(right) = extent(v) else { return false };
                if !right.is_empty() && left.start < right.end && right.start < left.end {
                    return false;
                }
            }
        }
        lo = lo.min(left.start);
        hi = hi.max(left.end);
    }
    true
}

/// Attempt OSR at the charged header of the current frame. A preceding
/// region can suggest a site, but cannot supply the next site's identity,
/// registers or live views across a constructor or other VM operation.
#[inline]
pub(crate) fn try_execute_live_osr_loop(
    state: &mut InterpreterState,
    max_instructions: u64,
    timeout_deadline: Option<Instant>,
) -> InterpreterResult<LiveJitStep> {
    // A miss stays outside the native window's stack frame. The same cache
    // remains in state until take_active_baseline_jit rechecks permission.
    let Some(site) = state.active_baseline_jit().and_then(|cache| {
        let frame = state.call_stack.current()?;
        cache.osr_site(&state.module, frame.function, frame.pc)
    }) else {
        return Ok(LiveJitStep::Skipped);
    };
    execute_osr_site(state, site, max_instructions, timeout_deadline)
}

fn execute_osr_site(
    state: &mut InterpreterState,
    site: OsrSite,
    max_instructions: u64,
    timeout_deadline: Option<Instant>,
) -> InterpreterResult<LiveJitStep> {
    let Some(frame) = state.call_stack.current() else {
        return Ok(LiveJitStep::Skipped);
    };
    if !frame.parameter_convention_checked
        || frame.operand_end != u32::MAX
        || state.pending_call_witness.is_some()
        || state.call_stack.current_generic_witnesses().is_some()
        || (frame.reg_base as usize).checked_add(usize::from(frame.reg_count))
            != Some(state.registers.top())
    {
        return Ok(LiveJitStep::Skipped);
    }
    let func_id = frame.function;
    let entry_pc = frame.pc;
    if state.scalar_recording.is_some()
        || state.hessian_input.is_some()
        || !state.grad_reg_nodes.is_empty()
    {
        return Ok(LiveJitStep::Skipped);
    }
    let reg_base = frame.reg_base;
    let frame_reg_count = frame.reg_count;

    let Some(mut cache) = state.take_active_baseline_jit() else {
        return Ok(LiveJitStep::Skipped);
    };

    let mut clean_loop_exit = false;
    let mut fixed_exit = false;
    let mut joined_exits = 0;
    let mut bridge = None;
    let mut deferred_error: Option<InterpreterError> = None;
    #[cfg(feature = "dispatch_samples")]
    let mut physical = cache.native_returns.osr;
    let step_result = (|| -> InterpreterResult<LiveJitStep> {
        let allowance = live_allowance(state, max_instructions);
        let metered = allowance.is_some();
        cache.select_metering(metered);
        cache.prepare_osr_site(&state.module, func_id, site);
        let Some(loop_entry) = cache.installed_osr_loop(func_id, entry_pc, site) else {
            return Ok(LiveJitStep::Skipped);
        };
        let jit_slots = cache.slots.as_slice();
        let mut room = None;
        let mut has_room = |entry: &CompiledOsrLoop| {
            entry.admit_calls(&mut room, || {
                (state.call_stack.frame_room(), state.registers.frame_room())
            })
        };
        if loop_entry.frame_reg_count > frame_reg_count || !has_room(loop_entry) {
            return Ok(LiveJitStep::Skipped);
        }

        if loop_entry.has_runtime_ops
            && (state
                .registers
                .has_native_cell_in_window(reg_base, loop_entry.frame_reg_count)
                || state.config.typed_copy_limits.max_work == 0
                || state.current_exception.is_some()
                || state.has_active_local_borrows())
        {
            return Ok(LiveJitStep::Skipped);
        }
        if (loop_entry.has_inline_ref_deref
            || loop_entry.has_ref_calls
            || !loop_entry.direct_methods.is_empty())
            && (state.cbgr_deref_source.is_some()
                || metered
                || state.config.count_instructions)
        {
            return Ok(LiveJitStep::Skipped);
        }

        use crate::interpreter::dispatch_table::handlers::jit_views::{self, GuardedViews};

        let short = loop_entry;
        let before = state.global_instruction_count.saturating_sub(1);
        // Decide the budget and call-room constraints before resolving views.
        // An absent or ineligible chain needs only the ordinary head check.
        let mut loop_entry = short.for_budget(allowance, before, |chain| {
            if (chain.nested_frames > short.nested_frames
                || chain.nested_registers > short.nested_registers)
                && !has_room(chain)
            {
                return false;
            }
            if let OsrNormalExits::Guarded(gap) = &chain.exits {
                return !state.config.count_instructions
                    && (gap.branch.retired.is_none()
                        || state.config.typed_copy_limits.max_work != 0);
            }
            true
        });
        let mut stack_views = [JitArrayView::default(); MAX_JIT_VIEWS];
        let head = short.view_params.as_slice();
        let extended = !std::ptr::eq(loop_entry, short);
        if extended && matches!(loop_entry.exits, OsrNormalExits::Guarded(_)) {
            // Installation proved the two layouts identical. Validate every
            // owner once, even if a prior owner already ruled out the join.
            match jit_views::resolve_guarded_views(state, reg_base, head, &mut stack_views) {
                GuardedViews::Joined => {}
                GuardedViews::HeadOnly => loop_entry = short,
                GuardedViews::Rejected => return Ok(LiveJitStep::Skipped),
            }
        } else {
            if !jit_views::resolve_live_view_table(state, reg_base, head, &mut stack_views) {
                return Ok(LiveJitStep::Skipped);
            }
            if extended {
                let params = loop_entry.view_params.as_slice();
                let views = &mut stack_views[..params.len()];
                if !jit_views::resolve_chain_owners(state, reg_base, params, head.len(), views)
                    || !chain_views_disjoint(params, views)
                {
                    loop_entry = short;
                }
            }
        }

        let mut storage = EMPTY_WINDOW;
        let mut buf = register_window(&mut storage, loop_entry.window_words)?;
        for (idx, &(reg_idx, kind)) in loop_entry.live_in_scalars.iter().enumerate() {
            let val = state.registers.get(reg_base, Reg(reg_idx));
            let Some(raw) = unbox_slot_kind(val, kind) else {
                if idx >= short.live_in_scalars.len()
                    && matches!(loop_entry.exits, OsrNormalExits::Guarded(_))
                {
                    loop_entry = short;
                    buf = &mut buf[..usize::from(short.window_words)];
                    break;
                }
                return Ok(LiveJitStep::Skipped);
            };
            buf[usize::from(reg_idx)] = raw;
        }

        let mut fuel: u64 = if state.config.cancel_flag.is_some() || timeout_deadline.is_some() {
            65_536
        } else {
            NATIVE_FUEL
        };
        if let Some(available) = allowance {
            let segments = available / loop_entry.max_segment_steps;
            if segments == 0 {
                return Ok(LiveJitStep::Skipped);
            }
            fuel = fuel.min(segments - 1);
        } else if !fits_unmetered(before, loop_entry.max_segment_steps, true) {
            return Ok(LiveJitStep::Skipped);
        }

        let view_len = loop_entry.view_params.len();
        let mut retired = 0;
        let active_views = &mut stack_views[..view_len];
        let exit = if loop_entry.has_runtime_ops {
            run_bridged_window(
                loop_entry.entry_ptr,
                buf,
                active_views,
                fuel,
                &mut retired,
                state,
                reg_base,
                jit_slots,
                loop_entry.direct_methods.as_slice(),
                loop_entry.view_params.as_slice(),
                before,
                allowance,
                timeout_deadline,
                &mut bridge,
                #[cfg(feature = "dispatch_samples")]
                &mut physical,
            )?
        } else {
            run_counted_window(
                loop_entry.entry_ptr,
                buf,
                NativeViews::Fixed(active_views),
                fuel,
                &mut retired,
                #[cfg(feature = "dispatch_samples")]
                &mut physical,
            )?
        };
        let WindowExit { status, vbc_pc, .. } = exit;
        if !matches!(
            status,
            STATUS_DEOPT_TO_TIER0
                | STATUS_FUEL_EXHAUSTED
                | STATUS_DIVISION_BY_ZERO
                | STATUS_RUNTIME_ERROR
        ) {
            return Err(InterpreterError::InvalidBytecode {
                pc: vbc_pc as usize,
                message: format!("unexpected OSR JIT exit status {status}"),
            });
        }

        if metered {
            if retired == 0 && vbc_pc == entry_pc && status != STATUS_RUNTIME_ERROR {
                #[cfg(feature = "dispatch_samples")]
                cache
                    .osr_samples
                    .record(func_id, entry_pc, vbc_pc, osr_samples::Exit::EntryGuard);
                return Ok(LiveJitStep::EntryGuard);
            }
            state.global_instruction_count = before + retired;
        } else {
            state.global_instruction_count =
                state.global_instruction_count.saturating_add(exit.consumed(fuel));
        }

        let mut resumes = &loop_entry.resumes;
        if let OsrNormalExits::Guarded(rows) = &loop_entry.exits {
            let gap = &rows.branch;
            if vbc_pc < gap.side {
                // Prior bailouts use exactly the original write set.
                resumes = &short.resumes;
            } else {
                // There is no transfer inside the straight-line prefix.
                // Both the side exit and every subsequent transfer have
                // already passed the one optional private scalar drop.
                if let Some(slot) = gap.retired {
                    crate::interpreter::dispatch_table::handlers::cbgr::retire_register(
                        &mut state.registers,
                        reg_base,
                        slot,
                    );
                }
                if !metered {
                    state.global_instruction_count += u64::from(if vbc_pc == gap.side {
                        gap.prefix_steps
                    } else {
                        gap.joined_steps
                    });
                }
            }
        }
        clean_loop_exit = resumes.restore(
            vbc_pc,
            loop_entry.exits.for_status(status),
            state,
            reg_base,
            buf,
            active_views,
        )?;
        if status == STATUS_RUNTIME_ERROR {
            // The live counter below records RuntimeError as a deoptimization.
            // Attribute it to this OSR site before routing the fault to Tier 0.
            #[cfg(feature = "dispatch_samples")]
            cache.osr_samples.record(func_id, entry_pc, vbc_pc, osr_samples::Exit::Deoptimized);
            return Ok(defer_bridge_error(state, vbc_pc, &mut bridge, &mut deferred_error));
        }
        state.call_stack.set_pc(vbc_pc);
        joined_exits = loop_entry.joined_exits;
        fixed_exit = clean_loop_exit && !loop_entry.has_runtime_ops;
        #[cfg(feature = "dispatch_samples")]
        cache.osr_samples.record(
            func_id,
            entry_pc,
            vbc_pc,
            if clean_loop_exit {
                osr_samples::Exit::Clean
            } else {
                osr_samples::Exit::Deoptimized
            },
        );
        Ok(LiveJitStep::Deopted)
    })();

    if let Some(completed) = bridge {
        cache.runtime_bridge.merge(completed.stats);
    }
    cache.pending_runtime_error = deferred_error;
    match &step_result {
        Ok(LiveJitStep::Deopted) if clean_loop_exit => {
            cache.joined_osr_exits = cache.joined_osr_exits.saturating_add(u64::from(joined_exits));
            cache.exits.returned = cache.exits.returned.saturating_add(1);
        }
        Ok(LiveJitStep::Deopted | LiveJitStep::EntryGuard | LiveJitStep::RuntimeError { .. }) => {
            cache.exits.deoptimized = cache.exits.deoptimized.saturating_add(1);
        }
        Ok(LiveJitStep::ReturnedValue(_)) => {
            cache.exits.returned = cache.exits.returned.saturating_add(1);
        }
        Ok(LiveJitStep::OsrNormal) => unreachable!("classification follows restoration"),
        Ok(LiveJitStep::Skipped) | Err(_) => {}
    }
    #[cfg(feature = "dispatch_samples")]
    {
        cache.native_returns.osr = physical;
    }
    state.baseline_jit = Some(cache);
    match step_result {
        Ok(LiveJitStep::Deopted) if fixed_exit => Ok(LiveJitStep::OsrNormal),
        other => other,
    }
}

fn materialize_live_regs(
    state: &mut InterpreterState,
    reg_base: u32,
    frame_reg_count: u16,
    regs: &[i64],
    slot_kinds: &[ScalarSlotKind],
    active_views: &[JitArrayView],
) -> InterpreterResult<()> {
    for (i, &raw) in regs.iter().enumerate().take(usize::from(frame_reg_count)) {
        let kind = slot_kinds.get(i).copied().unwrap_or(ScalarSlotKind::Unknown);
        if let ScalarSlotKind::ArrayView {
            param_idx,
            source_field,
            ..
        } = kind
            && param_idx != verify::LOCAL_OWNED_VIEW_PARAM
        {
            if let Some((owner_view_idx, field_idx)) = source_field {
                // Restore the exact live field Value read by `GetF` on deopt so
                // Tier-0 resumes with the identical field object in register `i`.
                let parent = active_views[usize::from(owner_view_idx)];
                debug_assert!(!parent.data.is_null() && u64::from(field_idx) < parent.len);
                // SAFETY: `parent` was validated live for `parent.len` Value slots at entry.
                let field_val = unsafe {
                    parent
                        .data
                        .cast::<Value>()
                        .add(usize::from(field_idx))
                        .read_unaligned()
                };
                state.registers.set(reg_base, Reg(i as u16), field_val);
            } else if i != usize::from(param_idx) {
                let orig = state.registers.get(reg_base, Reg(param_idx));
                state.registers.set(reg_base, Reg(i as u16), orig);
            }
            continue;
        }
        if let ScalarSlotKind::RecordView { param_idx, .. } = kind {
            if i != usize::from(param_idx) {
                let orig = state.registers.get(reg_base, Reg(param_idx));
                state.registers.set(reg_base, Reg(i as u16), orig);
            }
            continue;
        }
        if matches!(
            kind,
            ScalarSlotKind::ArrayView {
                param_idx: verify::LOCAL_OWNED_VIEW_PARAM,
                ..
            }
        ) {
            state
                .registers
                .set(reg_base, Reg(i as u16), Value::from_bits(raw as u64));
            continue;
        }
        if !kind.is_live_value() {
            // Never clobber registers untouched or dead at this PC.
            continue;
        }
        restore_scalar(state, reg_base, Reg(i as u16), raw, kind)?;
    }
    Ok(())
}

/// Resume a deoptimized scalar frame from exact `(vbc_pc, regs)` inside the
/// portable Tier-0 interpreter, proving lossless deopt-to-interpreter continuity.
pub fn resume_in_tier0(
    module: Arc<VbcModule>,
    func_id: FunctionId,
    vbc_pc: u32,
    regs: &[i64],
) -> InterpreterResult<Value> {
    resume_typed_in_tier0(module, func_id, vbc_pc, regs, &[])
}

/// Resume a deoptimized scalar frame using exact per-slot [`ScalarSlotKind`]s
/// (`Int`, `Float`, `Bool`, `Unit`) so IEEE-754 doubles marshal losslessly into Tier-0.
pub fn resume_typed_in_tier0(
    module: Arc<VbcModule>,
    func_id: FunctionId,
    vbc_pc: u32,
    regs: &[i64],
    slot_kinds: &[ScalarSlotKind],
) -> InterpreterResult<Value> {
    let mut vm = Interpreter::new(module);
    let reg_count = vm
        .state
        .module
        .get_function(func_id)
        .ok_or(InterpreterError::FunctionNotFound(func_id))?
        .register_count;
    let reg_base = vm
        .state
        .registers
        .try_push_frame(reg_count)
        .map_err(crate::interpreter::RegisterFile::frame_overflow)?;
    vm.state
        .call_stack
        .push_frame(func_id, reg_count, reg_base, Reg(0))?;
    for (i, &val) in regs.iter().enumerate().take(usize::from(reg_count)) {
        let kind = slot_kinds.get(i).copied().unwrap_or(ScalarSlotKind::Int);
        let boxed = box_slot_value(val, kind)?;
        vm.state.registers.set(reg_base, Reg(i as u16), boxed);
    }
    vm.state.set_pc(vbc_pc);
    crate::interpreter::dispatch_loop_table(&mut vm.state)
}

/// Execute `func_id` via the Verum-owned baseline JIT when allowed and verified,
/// or fall back transparently to the portable Tier-0 interpreter.
pub fn execute_or_fallback(
    policy: JitPolicy,
    module: Arc<VbcModule>,
    func_id: FunctionId,
    facts: &TypedExecutionFacts,
    args: &[i64],
    fuel: u64,
) -> InterpreterResult<JitExecutionOutcome> {
    match CompiledScalarRegion::compile(policy, &module, func_id, facts) {
        Ok(compiled) => {
            let exit = compiled.execute(args, fuel)?;
            Ok(JitExecutionOutcome::Native {
                exit,
                compile_ns: compiled.compile_ns(),
                code_bytes: compiled.code_bytes(),
                mapped_bytes: compiled.mapped_bytes(),
            })
        }
        Err(reason) => {
            let value = execute_tier0_with_args(module, func_id, args)?;
            Ok(JitExecutionOutcome::PortableFallback {
                value,
                reason: format!("{reason}").into(),
            })
        }
    }
}

/// Helper to execute `func_id` with scalar integer arguments on Tier-0 interpreter.
pub fn execute_tier0_with_args(
    module: Arc<VbcModule>,
    func_id: FunctionId,
    args: &[i64],
) -> InterpreterResult<Value> {
    let mut vm = Interpreter::new(module);
    let reg_count = vm
        .state
        .module
        .get_function(func_id)
        .ok_or(InterpreterError::FunctionNotFound(func_id))?
        .register_count;
    let reg_base = vm
        .state
        .registers
        .try_push_frame(reg_count)
        .map_err(crate::interpreter::RegisterFile::frame_overflow)?;
    vm.state
        .call_stack
        .push_frame(func_id, reg_count, reg_base, Reg(0))?;
    for (i, &arg) in args.iter().enumerate() {
        vm.state
            .registers
            .set(reg_base, Reg(i as u16), Value::try_from_i64(arg)?);
    }
    crate::interpreter::dispatch_loop_table(&mut vm.state)
}

/// Convert a raw 64-bit native JIT return word back into a Verum [`Value`]
/// according to the function's verified [`ValueRep`].
pub fn native_result_to_value(raw: i64, rep: ValueRep) -> InterpreterResult<Value> {
    match rep {
        ValueRep::UnboxedF64 => Ok(Value::from_f64(f64::from_bits(raw as u64))),
        ValueRep::UnboxedBool => Ok(Value::from_bool(raw != 0)),
        ValueRep::UnboxedI64 => Ok(Value::try_from_i64(raw)?),
        _ => Ok(Value::unit()),
    }
}
