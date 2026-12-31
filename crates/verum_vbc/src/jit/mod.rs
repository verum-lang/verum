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

pub mod aarch64;
pub mod backend;
pub mod exec_mem;
#[cfg(feature = "dispatch_samples")]
mod osr_samples;
pub mod verify;
pub mod x86_64;

pub use backend::{
    host_native_arch, host_supports_native_jit, EmittedCode, NativeArch, PcMapEntry, X86CallingConv,
};
#[cfg(feature = "dispatch_samples")]
pub use osr_samples::{OsrExits, OsrSample, OsrSamples};

use crate::instruction::Reg;
use crate::interpreter::{Interpreter, InterpreterError, InterpreterResult, InterpreterState};
use crate::module::{FunctionId, VbcModule};
use crate::typed_facts::{TypedExecutionFacts, ValueRep};
use crate::value::Value;
use backend::{
    STATUS_DEOPT_TO_TIER0, STATUS_DIVISION_BY_ZERO, STATUS_FUEL_EXHAUSTED, STATUS_NORMAL_RETURN,
};
use exec_mem::{ExecCodeArena, ExecCodeBuffer, ExecMemError};
use std::sync::{Arc, Weak};
use std::time::Instant;
use verify::{
    CalleeResolution, JitRejectReason, MAX_JIT_VIEWS, ScalarSlotKind, VerifiedArrayViewParam,
    VerifiedNativeCall, VerifiedOsrLoop, VerifiedScalarRegion, verify_osr_loop_regions_with_callees,
    verify_scalar_region_with_callees,
};
use verum_common::{List, Map, Text};

/// Maximum call-graph compilation nesting depth for direct native scalar calls.
const MAX_CALLEE_COMPILE_DEPTH: usize = 4;

/// Inline stack window for zero-allocation native execution (`<= MAX_JIT_REGISTERS`).
const STACK_REG_WINDOW: usize = verify::MAX_JIT_REGISTERS as usize;

/// Inline stack window for zero-allocation argument unboxing (`<= 64` params).
const STACK_ARG_WINDOW: usize = 64;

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
    Rejected(JitRejectReason),
    ExecMem(ExecMemError),
}

impl std::fmt::Display for JitCompileError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::PolicyDisabled => write!(f, "baseline JIT disabled by JitPolicy::Disabled"),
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
    views: *const JitArrayView,
    retired: *mut u64,
) -> u32;

fn emit_host_region(
    region: &VerifiedScalarRegion,
    metered: bool,
) -> Result<EmittedCode, ExecMemError> {
    #[cfg(target_arch = "aarch64")]
    {
        Ok(aarch64::emit_region(region, metered))
    }
    #[cfg(target_arch = "x86_64")]
    {
        Ok(x86_64::emit_region(region, metered))
    }
    #[cfg(not(any(target_arch = "aarch64", target_arch = "x86_64")))]
    {
        let _ = (region, metered);
        Err(ExecMemError::UnsupportedTarget(
            format!("{}-{}", std::env::consts::ARCH, std::env::consts::OS).into(),
        ))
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
        let EmittedCode { code, pc_map, .. } =
            emit_host_region(&region, false).map_err(JitCompileError::ExecMem)?;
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
        execute_native_entry(
            self.buffer.as_ptr() as usize,
            self.region.param_count,
            self.region.register_count,
            args,
            &[],
            fuel,
            &mut 0,
        )
    }

    /// Execute a compiled region that reads/writes validated [`JitArrayView`] buffers.
    pub fn execute_with_views(
        &self,
        args: &[i64],
        views: &[JitArrayView],
        fuel: u64,
    ) -> Result<NativeExit, InterpreterError> {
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

/// Low-level zero-allocation native entry invocation shared by
/// [`CompiledScalarRegion`] and [`CompiledEntry`]. Uses an inline stack buffer
/// when `register_count <= STACK_REG_WINDOW` and only materializes a heap
/// `List<i64>` snapshot on a deopt exit.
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
    let reg_count = usize::from(register_count).max(args.len()).max(1);
    let retired_ptr = std::ptr::from_mut(retired);
    let mut rem_fuel = fuel;
    let mut out_val: i64 = 0;
    let mut deopt_pc: u32 = 0;
    let views_ptr = if views.is_empty() {
        std::ptr::null()
    } else {
        views.as_ptr()
    };

    #[cfg(any(target_arch = "aarch64", target_arch = "x86_64"))]
    let run_slice = |buf: &mut [i64],
                     rem_fuel: &mut u64,
                     out_val: &mut i64,
                     deopt_pc: &mut u32|
     -> u32 {
        // SAFETY: `entry_ptr` points to verified W^X-sealed native code matching
        // `JitEntryFn`, `buf` holds `reg_count` i64 slots covering every verified register,
        // and `views_ptr` covers every verified `view_idx` in the region.
        let entry: JitEntryFn = unsafe { std::mem::transmute(entry_ptr) };
        // SAFETY: the additional output uniquely borrows a live u64 for
        // this call. Unmetered code ignores it.
        unsafe { entry(buf.as_mut_ptr(), rem_fuel, out_val, deopt_pc, views_ptr, retired_ptr) }
    };
    #[cfg(not(any(target_arch = "aarch64", target_arch = "x86_64")))]
    let run_slice = |_buf: &mut [i64],
                     _rem_fuel: &mut u64,
                     _out_val: &mut i64,
                     _deopt_pc: &mut u32|
     -> u32 {
        let _ = (entry_ptr, views_ptr, retired_ptr);
        unreachable!("native JIT code is only mapped on aarch64 or x86_64");
    };

    if reg_count <= STACK_REG_WINDOW {
        let mut stack_regs = [0i64; STACK_REG_WINDOW];
        stack_regs[..args.len()].copy_from_slice(args);
        let status = run_slice(
            &mut stack_regs[..reg_count],
            &mut rem_fuel,
            &mut out_val,
            &mut deopt_pc,
        );
        match status {
            STATUS_NORMAL_RETURN => Ok(NativeExit::Returned {
                value: out_val,
                remaining_fuel: rem_fuel,
            }),
            STATUS_FUEL_EXHAUSTED => Ok(NativeExit::FuelExhausted {
                vbc_pc: deopt_pc,
                regs: List::from_iter(stack_regs[..reg_count].iter().copied()),
            }),
            STATUS_DIVISION_BY_ZERO => Ok(NativeExit::DivisionByZero {
                vbc_pc: deopt_pc,
                regs: List::from_iter(stack_regs[..reg_count].iter().copied()),
            }),
            STATUS_DEOPT_TO_TIER0 => Ok(NativeExit::DeoptToTier0 {
                vbc_pc: deopt_pc,
                regs: List::from_iter(stack_regs[..reg_count].iter().copied()),
                remaining_fuel: rem_fuel,
            }),
            other => Err(InterpreterError::InvalidBytecode {
                pc: deopt_pc as usize,
                message: format!("unexpected JIT exit status {other}"),
            }),
        }
    } else {
        let mut regs: List<i64> = List::from_elem(0i64, reg_count);
        for (i, &arg) in args.iter().enumerate() {
            regs[i] = arg;
        }
        let status = run_slice(regs.as_mut_slice(), &mut rem_fuel, &mut out_val, &mut deopt_pc);
        match status {
            STATUS_NORMAL_RETURN => Ok(NativeExit::Returned {
                value: out_val,
                remaining_fuel: rem_fuel,
            }),
            STATUS_FUEL_EXHAUSTED => Ok(NativeExit::FuelExhausted {
                vbc_pc: deopt_pc,
                regs,
            }),
            STATUS_DIVISION_BY_ZERO => Ok(NativeExit::DivisionByZero {
                vbc_pc: deopt_pc,
                regs,
            }),
            STATUS_DEOPT_TO_TIER0 => Ok(NativeExit::DeoptToTier0 {
                vbc_pc: deopt_pc,
                regs,
                remaining_fuel: rem_fuel,
            }),
            other => Err(InterpreterError::InvalidBytecode {
                pc: deopt_pc as usize,
                message: format!("unexpected JIT exit status {other}"),
            }),
        }
    }
}

/// Compact runtime metadata for one baseline-compiled function inside
/// [`JitCache`]. Drops the decoded `VerifiedInstruction` IR after codegen and
/// retains flow-sensitive slot maps ONLY for PCs that actually emit a deopt stub.
pub struct CompiledEntry {
    entry_ptr: usize,
    fast_entry_ptr: Option<usize>,
    code_bytes: usize,
    register_count: u16,
    param_reps: List<ValueRep>,
    view_params: List<VerifiedArrayViewParam>,
    return_rep: ValueRep,
    returns_unit: bool,
    /// True iff this function or any transitive native callee has a backedge.
    has_backedge: bool,
    /// Conservative upper bound on logical VBC instructions executed between
    /// consecutive backedge fuel checks (or across one full straight-line call).
    max_segment_steps: u64,
    /// Maximum additional guest frames elided by one native call chain.
    /// Parallel branches and sequential calls take the maximum, not a sum.
    nested_frames: u8,
    has_deopt_ops: bool,
    bytecode_digest: [u8; 32],
    deopt_slot_maps: Map<u32, List<ScalarSlotKind>>,
}

impl CompiledEntry {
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
    pub fn has_backedge(&self) -> bool {
        self.has_backedge
    }

    #[inline]
    pub fn has_deopt_ops(&self) -> bool {
        self.has_deopt_ops
    }

    #[inline]
    pub fn bytecode_digest(&self) -> [u8; 32] {
        self.bytecode_digest
    }

    #[inline]
    pub fn return_slot_kind(&self) -> ScalarSlotKind {
        if self.returns_unit {
            ScalarSlotKind::Unit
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
        execute_native_entry(
            self.entry_ptr,
            self.param_reps.len(),
            self.register_count,
            args,
            &[],
            fuel,
            &mut 0,
        )
    }

    pub fn execute_with_views(
        &self,
        args: &[i64],
        views: &[JitArrayView],
        fuel: u64,
    ) -> Result<NativeExit, InterpreterError> {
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

/// Compact runtime metadata for one verified mid-function OSR loop region
/// stored inside [`JitCache`].
pub struct CompiledOsrLoop {
    entry_pc: u32,
    exit_pcs: List<u32>,
    entry_ptr: usize,
    register_count: u16,
    view_params: List<VerifiedArrayViewParam>,
    live_in_scalars: List<(u16, ScalarSlotKind)>,
    written_regs: List<u16>,
    nested_frames: u8,
    max_segment_steps: u64,
    deopt_slot_maps: Map<u32, List<ScalarSlotKind>>,
}

impl CompiledOsrLoop {
    #[inline]
    fn slot_kinds_at_pc(&self, vbc_pc: u32) -> &[ScalarSlotKind] {
        self.deopt_slot_maps
            .get(&vbc_pc)
            .map(List::as_slice)
            .unwrap_or(&[])
    }
}

/// Each function owns exactly one routing decision. A native entry and an
/// OSR group cannot coexist: after a full-function deopt we resume in Tier 0.
/// Only functions with executable loops index the image's dense group list.
enum JitSlot {
    Unseen,
    Compiling,
    Compiled(Box<CompiledEntry>),
    CheckLoops,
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

/// Completed native transitions from the live VM, per image. Compiling a
/// function, invoking a standalone entry or declining a view counts neither.
/// A native-to-native call belongs to its outer frame.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct LiveFrameExits {
    pub returned: u64,
    pub deoptimized: u64,
}

/// Per-image W^X code cache owned by [`InterpreterState`] when opted into
/// `JitPolicy::AllowNative`.
///
/// Strictly pinned to one immutable [`Arc<VbcModule>`] via a [`Weak`] handle
/// (immune to cross-module cache aliasing and `Arc` ABA pointer reuse). Packs
/// all compiled functions densely into a shared [`ExecCodeArena`] and unmaps
/// every slab deterministically on `Drop` or image replacement.
pub struct JitCache {
    owner: Weak<VbcModule>,
    verified_functions: usize,
    arena: ExecCodeArena,
    slots: List<JitSlot>,
    loop_groups: List<List<CompiledOsrLoop>>,
    exits: LiveFrameExits,
    #[cfg(feature = "dispatch_samples")]
    osr_samples: OsrSamples,
    metered: Option<bool>,
}

impl JitCache {
    pub fn new(module: &Arc<VbcModule>, verified_functions: usize) -> Self {
        let mut slots = List::with_capacity(verified_functions);
        slots.resize_with(verified_functions, || JitSlot::Unseen);
        Self {
            owner: Arc::downgrade(module),
            verified_functions,
            arena: ExecCodeArena::new(),
            slots,
            loop_groups: List::new(),
            exits: LiveFrameExits::default(),
            #[cfg(feature = "dispatch_samples")]
            osr_samples: OsrSamples::default(),
            metered: None,
        }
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
            self.arena = ExecCodeArena::new();
        }
    }

    /// True iff `module` is the exact immutable `Arc<VbcModule>` this cache
    /// was constructed for.
    #[inline]
    pub fn is_bound_to(&self, module: &Arc<VbcModule>) -> bool {
        Weak::as_ptr(&self.owner) == Arc::as_ptr(module) && self.owner.strong_count() > 0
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

    pub fn arena_mapped_bytes(&self) -> usize {
        self.arena.total_mapped_bytes()
    }

    pub fn arena_slab_count(&self) -> usize {
        self.arena.slab_count()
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
        if !self.is_bound_to(module) {
            return false;
        }
        match self.slots.get(func_id.0 as usize) {
            Some(JitSlot::CheckLoops) => true,
            Some(JitSlot::Loops(group)) => self.loop_groups[*group].iter().any(|l| l.entry_pc == pc),
            _ => false,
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
        if !self.is_bound_to(module) {
            return None;
        }
        let idx = func_id.0 as usize;
        if matches!(self.slots.get(idx)?, JitSlot::CheckLoops) {
            self.compile_osr_slot(module.as_ref(), func_id);
        }
        match self.slots[idx] {
            JitSlot::Loops(group) => self.loop_groups[group].iter().find(|l| l.entry_pc == entry_pc),
            _ => None,
        }
    }

    fn compile_osr_slot(&mut self, module: &VbcModule, func_id: FunctionId) {
        let idx = func_id.0 as usize;
        debug_assert!(matches!(self.slots[idx], JitSlot::CheckLoops));
        let metered = *self.metered.get_or_insert(false);
        let mut nested_frames = 0u8;
        let verified_loops: List<VerifiedOsrLoop> = verify_osr_loop_regions_with_callees(
            module,
            func_id,
            &module.typed_facts,
            &mut |callee_id| {
                if let Some((kind, bits)) =
                    verify::classify_const_getter(module, callee_id, &module.typed_facts)
                {
                    return CalleeResolution::ConstGetter { bits, kind };
                }
                if metered {
                    return CalleeResolution::Unavailable;
                }
                match self.compile_callee(module, callee_id, 1, &mut nested_frames) {
                    CalleeResolution::Native(nc) => CalleeResolution::Native(nc),
                    _ => CalleeResolution::Unavailable,
                }
            },
        );
        let mut compiled: List<CompiledOsrLoop> = List::with_capacity(verified_loops.len());
        for osr in verified_loops {
            let Ok(emitted) = emit_host_region(&osr.region, metered) else {
                continue;
            };
            let Ok(ptr) = self.arena.allocate(emitted.code.as_slice()) else {
                continue;
            };
            let mut deopt_slot_maps: Map<u32, List<ScalarSlotKind>> =
                Map::with_capacity(emitted.deopt_pcs.len());
            for &pc in emitted.deopt_pcs.iter() {
                if let Some(&instr_idx) = osr.region.pc_to_index.get(&pc) {
                    deopt_slot_maps
                        .insert(pc, osr.region.instructions[instr_idx].in_slot_kinds.clone());
                }
            }
            let const_getter_steps: u64 = osr
                .region
                .instructions
                .iter()
                .filter(|item| {
                    matches!(item.instr, crate::instruction::Instruction::Call { .. })
                        && item.native_callee.is_none()
                        && item.const_bits.is_some()
                })
                .count() as u64
                * 2;
            let max_segment_steps = (osr.region.instructions.len() as u64)
                .saturating_add(const_getter_steps)
                .max(1);
            let loop_nested = if osr.region.has_calls { nested_frames } else { 0 };
            compiled.push(CompiledOsrLoop {
                entry_pc: osr.entry_pc,
                exit_pcs: osr.exit_pcs,
                entry_ptr: ptr.as_ptr() as usize,
                register_count: osr.region.register_count,
                view_params: osr.region.view_params,
                live_in_scalars: osr.live_in_scalars,
                written_regs: osr.written_regs,
                nested_frames: loop_nested,
                max_segment_steps,
                deopt_slot_maps,
            });
        }
        self.slots[idx] = if compiled.is_empty() {
            JitSlot::Interpreted
        } else {
            let group = self.loop_groups.len();
            self.loop_groups.push(compiled);
            JitSlot::Loops(group)
        };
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
        nested_frames: &mut u8,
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
                if entry.has_deopt_ops
                    || entry.returns_unit
                    || entry.view_params.len() > MAX_JIT_VIEWS
                    || entry.view_params.iter().any(|vp| vp.writable)
                {
                    return CalleeResolution::Unavailable;
                }
                // A precompiled child may have been admitted at a shallower
                // depth. Recheck its entire chain before linking this edge.
                if usize::from(entry.nested_frames) > MAX_CALLEE_COMPILE_DEPTH - depth {
                    return CalleeResolution::DepthExceeded;
                }
                *nested_frames = (*nested_frames).max(1 + entry.nested_frames);
                let mut callee_view_params = [None; MAX_JIT_VIEWS];
                for (i, &vp) in entry.view_params.iter().enumerate() {
                    callee_view_params[i] = Some(vp);
                }
                CalleeResolution::Native(VerifiedNativeCall {
                    entry_ptr: entry.entry_ptr(),
                    fast_entry_ptr: entry.fast_entry_ptr(),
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
        self.slots[idx] = JitSlot::Compiling;
        let metered = *self.metered.get_or_insert(false);
        let mut nested_frames = 0;
        let verified = verify::verify_resolved_region(
            module,
            func_id,
            &module.typed_facts,
            depth == 0,
            &mut |callee_id| {
                if depth >= MAX_CALLEE_COMPILE_DEPTH {
                    return CalleeResolution::DepthExceeded;
                }
                if callee_id.0 as usize >= self.verified_functions {
                    return CalleeResolution::Unavailable;
                }
                if let Some((kind, bits)) =
                    verify::classify_const_getter(module, callee_id, &module.typed_facts)
                {
                    // Eliminating the native frame does not eliminate the
                    // guest Call or its StackOverflow point.
                    nested_frames = nested_frames.max(1);
                    return CalleeResolution::ConstGetter { bits, kind };
                }
                if metered {
                    // A failing native call would resume at the caller's Call
                    // and replay the child's steps. Keep separate VM frames.
                    CalleeResolution::Unavailable
                } else {
                    self.compile_callee(module, callee_id, depth + 1, &mut nested_frames)
                }
            },
        );
        let region = match verified {
            Ok(r) => r,
            Err(JitRejectReason::CalleeDepthExceeded { .. }) => {
                // Depth cutoff is caller-context-dependent: leave slot Unseen so a
                // shallower call path or direct invocation can still compile it.
                self.slots[idx] = JitSlot::Unseen;
                return CompileSlotOutcome::DepthExceeded;
            }
            Err(_) => {
                self.slots[idx] = JitSlot::CheckLoops;
                return CompileSlotOutcome::Rejected;
            }
        };

        let Ok(emitted) = emit_host_region(&region, metered) else {
            self.slots[idx] = JitSlot::CheckLoops;
            return CompileSlotOutcome::Rejected;
        };
        let Ok(ptr) = self.arena.allocate(emitted.code.as_slice()) else {
            self.slots[idx] = JitSlot::CheckLoops;
            return CompileSlotOutcome::Rejected;
        };

        let mut deopt_slot_maps: Map<u32, List<ScalarSlotKind>> =
            Map::with_capacity(emitted.deopt_pcs.len());
        for &pc in emitted.deopt_pcs.iter() {
            if let Some(&instr_idx) = region.pc_to_index.get(&pc) {
                deopt_slot_maps.insert(pc, region.instructions[instr_idx].in_slot_kinds.clone());
            }
        }
        let transitive_backedge = region.has_backedge
            || region
                .instructions
                .iter()
                .any(|i| i.native_callee.is_some_and(|nc| nc.callee_has_backedge));
        let max_segment_steps = region
            .instructions
            .iter()
            .fold(region.instructions.len() as u64, |acc, instr| {
                match instr.native_callee {
                    Some(nc) => acc.saturating_add(nc.callee_max_segment_steps),
                    None if matches!(instr.instr, crate::instruction::Instruction::Call { .. })
                        && instr.const_bits.is_some() =>
                    {
                        acc.saturating_add(2)
                    }
                    None => acc,
                }
            })
            .max(1);

        let entry_ptr = ptr.as_ptr() as usize;
        let fast_entry_ptr = emitted
            .fast_entry_offset
            .map(|off| entry_ptr.wrapping_add(off));
        let entry = CompiledEntry {
            entry_ptr,
            fast_entry_ptr,
            code_bytes: emitted.code.len(),
            register_count: region.register_count,
            param_reps: region.param_reps,
            view_params: region.view_params,
            return_rep: region.return_rep,
            returns_unit: region.returns_unit,
            has_backedge: transitive_backedge,
            nested_frames,
            max_segment_steps,
            has_deopt_ops: region.has_deopt_ops,
            bytecode_digest: region.bytecode_digest,
            deopt_slot_maps,
        };
        self.slots[idx] = JitSlot::Compiled(Box::new(entry));
        CompileSlotOutcome::Compiled
    }
}

/// Outcome of attempting to run the live top frame through the opt-in baseline JIT.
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
}

fn unbox_arg(val: Value, rep: ValueRep) -> Option<i64> {
    match rep {
        ValueRep::UnboxedI64 => val.try_as_u64_bits().map(|bits| bits as i64),
        ValueRep::UnboxedF64 => val.is_float().then(|| val.as_f64().to_bits() as i64),
        ValueRep::UnboxedBool => val.is_bool().then(|| i64::from(val.as_bool())),
        _ => None,
    }
}

fn box_slot_value(raw: i64, kind: ScalarSlotKind) -> InterpreterResult<Value> {
    match kind {
        ScalarSlotKind::Float => Ok(Value::from_f64(f64::from_bits(raw as u64))),
        ScalarSlotKind::Bool => Ok(Value::from_bool(raw != 0)),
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

    enum DirectOutcome {
        Fallback,
        Returned {
            boxed: Value,
            consumed: u64,
        },
        WritableDeopt {
            reg_count: u16,
            vbc_pc: u32,
            regs: List<i64>,
            slot_kinds: List<ScalarSlotKind>,
            active_views: [JitArrayView; MAX_JIT_VIEWS],
            view_len: usize,
            consumed: u64,
        },
    }

    let outcome = (|| -> DirectOutcome {
        cache.select_metering(false);
        let Some(entry) = cache.get_or_compile(&state.module, func_id) else {
            return DirectOutcome::Fallback;
        };
        if entry.has_deopt_ops
            || entry.param_reps().len() != total_args
            || !state
                .call_stack
                .can_push_frames(1 + usize::from(entry.nested_frames))
            || usize::from(entry.register_count()) > max_reg_room
        {
            return DirectOutcome::Fallback;
        }

        let param_reps = entry.param_reps();
        let view_params = entry.view_params();
        let has_writable_view = view_params.iter().any(|vp| vp.writable);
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
            return DirectOutcome::Fallback;
        }
        let active_views = &stack_views[..view_params.len()];
        let is_view_param = |p_idx: usize| -> bool {
            view_params.iter().any(|vp| {
                !matches!(vp.kind, verify::ViewKind::RecordFieldArray { .. })
                    && usize::from(vp.param_idx) == p_idx
            })
        };

        const DIRECT_FUEL: u64 = 10_000_000;
        let mut retired = 0u64;
        let mut run = |unboxed: &[i64]| {
            execute_native_entry(
                entry.entry_ptr,
                param_reps.len(),
                entry.register_count,
                unboxed,
                active_views,
                DIRECT_FUEL,
                &mut retired,
            )
        };
        let exit = if param_reps.len() <= STACK_ARG_WINDOW {
            let mut stack_args = [0i64; STACK_ARG_WINDOW];
            for (idx, &rep) in param_reps.iter().enumerate() {
                if is_view_param(idx) {
                    stack_args[idx] = 0;
                    continue;
                }
                let val = read_arg(&state.registers, idx);
                let Some(raw) = unbox_arg(val, rep) else {
                    return DirectOutcome::Fallback;
                };
                stack_args[idx] = raw;
            }
            let Ok(ex) = run(&stack_args[..param_reps.len()]) else {
                return DirectOutcome::Fallback;
            };
            ex
        } else {
            let mut heap_args: List<i64> = List::with_capacity(param_reps.len());
            for (idx, &rep) in param_reps.iter().enumerate() {
                if is_view_param(idx) {
                    heap_args.push(0);
                    continue;
                }
                let val = read_arg(&state.registers, idx);
                let Some(raw) = unbox_arg(val, rep) else {
                    return DirectOutcome::Fallback;
                };
                heap_args.push(raw);
            }
            let Ok(ex) = run(heap_args.as_slice()) else {
                return DirectOutcome::Fallback;
            };
            ex
        };

        match exit {
            NativeExit::Returned {
                value,
                remaining_fuel,
            } => {
                let Ok(boxed) = box_return_value(value, entry) else {
                    return DirectOutcome::Fallback;
                };
                DirectOutcome::Returned {
                    boxed,
                    consumed: DIRECT_FUEL.saturating_sub(remaining_fuel),
                }
            }
            NativeExit::DeoptToTier0 {
                vbc_pc,
                regs,
                remaining_fuel,
            } if has_writable_view => DirectOutcome::WritableDeopt {
                reg_count: entry.register_count(),
                vbc_pc,
                regs,
                slot_kinds: List::from_iter(entry.slot_kinds_at_pc(vbc_pc).iter().copied()),
                active_views: stack_views,
                view_len: view_params.len(),
                consumed: DIRECT_FUEL.saturating_sub(remaining_fuel),
            },
            NativeExit::FuelExhausted { vbc_pc, regs } if has_writable_view => {
                DirectOutcome::WritableDeopt {
                    reg_count: entry.register_count(),
                    vbc_pc,
                    regs,
                    slot_kinds: List::from_iter(entry.slot_kinds_at_pc(vbc_pc).iter().copied()),
                    active_views: stack_views,
                    view_len: view_params.len(),
                    consumed: DIRECT_FUEL,
                }
            }
            NativeExit::DivisionByZero { vbc_pc, regs } if has_writable_view => {
                DirectOutcome::WritableDeopt {
                    reg_count: entry.register_count(),
                    vbc_pc,
                    regs,
                    slot_kinds: List::from_iter(entry.slot_kinds_at_pc(vbc_pc).iter().copied()),
                    active_views: stack_views,
                    view_len: view_params.len(),
                    consumed: 0,
                }
            }
            NativeExit::DeoptToTier0 { .. }
            | NativeExit::FuelExhausted { .. }
            | NativeExit::DivisionByZero { .. } => DirectOutcome::Fallback,
        }
    })();

    match outcome {
        DirectOutcome::Returned { boxed, consumed } => {
            cache.exits.returned = cache.exits.returned.saturating_add(1);
            state.baseline_jit = Some(cache);
            state.global_instruction_count = state.global_instruction_count.saturating_add(consumed);
            state.set_reg(dst, boxed);
            Ok(true)
        }
        DirectOutcome::WritableDeopt {
            reg_count,
            vbc_pc,
            regs,
            slot_kinds,
            active_views,
            view_len,
            consumed,
        } => {
            // Lazily materialize the callee frame at exact `(vbc_pc, regs)` so any
            // heap writes performed before the deopt are preserved without replay.
            let new_base = state.call_stack.push_frame(func_id, reg_count, resume_pc, dst)?;
            if let Err(new_top) = state.registers.try_push_frame(reg_count) {
                let _ = state.call_stack.pop_frame();
                state.baseline_jit = Some(cache);
                return Err(InterpreterError::StackOverflow {
                    depth: new_top,
                    max_depth: new_top,
                });
            }
            for idx in 0..total_args {
                let val = read_arg(&state.registers, idx);
                state.registers.set(new_base, Reg(idx as u16), val);
            }
            if let Some(frame) = state.call_stack.current_mut() {
                frame.parameter_convention_checked = true;
            }
            state.record_call();
            let res = materialize_live_regs(
                state,
                new_base,
                reg_count,
                &regs,
                slot_kinds.as_slice(),
                &active_views[..view_len],
            );
            state.call_stack.set_pc(vbc_pc);
            state.global_instruction_count = state.global_instruction_count.saturating_add(consumed);
            cache.exits.deoptimized = cache.exits.deoptimized.saturating_add(1);
            state.baseline_jit = Some(cache);
            res?;
            Ok(true)
        }
        DirectOutcome::Fallback => {
            state.baseline_jit = Some(cache);
            Ok(false)
        }
    }
}

/// Attempt to execute the freshly validated top frame `(func_id, pc == 0)` via
/// the Verum-owned baseline JIT, materializing registers/PC back onto the live
/// [`InterpreterState`] losslessly on any deopt exit.
pub(crate) fn try_execute_live_frame(
    state: &mut InterpreterState,
    func_id: FunctionId,
    max_instructions: u64,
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

    let step_result = (|| -> InterpreterResult<LiveJitStep> {
        let poll = crate::interpreter::dispatch_table::live_jit_poll_window(state);
        let metered = max_instructions != 0 || poll.is_some();
        cache.select_metering(metered);
        let Some(entry) = cache.get_or_compile(&state.module, func_id) else {
            return Ok(LiveJitStep::Skipped);
        };
        // Let Tier 0 report overflow at the actual Call, after any earlier
        // branch or failure. A skipped native entry has made no writes.
        if entry.register_count() > frame_reg_count
            || !state.call_stack.can_push_frames(usize::from(entry.nested_frames))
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
        let active_views = &stack_views[..view_params.len()];
        let is_view_param = |p_idx: usize| -> bool {
            view_params.iter().any(|vp| {
                !matches!(vp.kind, verify::ViewKind::RecordFieldArray { .. })
                    && usize::from(vp.param_idx) == p_idx
            })
        };

        let mut fuel: u64 = if state.config.cancel_flag.is_some() || timeout_deadline.is_some() {
            65_536
        } else {
            10_000_000
        };
        let before = state.global_instruction_count.saturating_sub(1);
        if metered {
            // Each paid backedge permits one more segment. Even with zero
            // fuel the first segment may execute through its final branch.
            let available = if max_instructions == 0 {
                u64::MAX
            } else {
                max_instructions.saturating_sub(before)
            }.min(poll.unwrap_or(u64::MAX));
            let segments = available / entry.max_segment_steps;
            if segments == 0 {
                return Ok(LiveJitStep::Skipped);
            }
            fuel = fuel.min(segments - 1);
        }

        let mut retired = 0;
        let mut run = |args: &[i64]| {
            execute_native_entry(
                entry.entry_ptr,
                param_reps.len(),
                entry.register_count,
                args,
                active_views,
                fuel,
                &mut retired,
            )
        };
        let exit = if param_reps.len() <= STACK_ARG_WINDOW {
            let mut stack_args = [0i64; STACK_ARG_WINDOW];
            for (idx, &rep) in param_reps.iter().enumerate() {
                if is_view_param(idx) {
                    stack_args[idx] = 0;
                    continue;
                }
                let val = state.registers.get(reg_base, Reg(idx as u16));
                let Some(raw) = unbox_arg(val, rep) else {
                    return Ok(LiveJitStep::Skipped);
                };
                stack_args[idx] = raw;
            }
            run(&stack_args[..param_reps.len()])?
        } else {
            let mut heap_args: List<i64> = List::with_capacity(param_reps.len());
            for (idx, &rep) in param_reps.iter().enumerate() {
                if is_view_param(idx) {
                    heap_args.push(0);
                    continue;
                }
                let val = state.registers.get(reg_base, Reg(idx as u16));
                let Some(raw) = unbox_arg(val, rep) else {
                    return Ok(LiveJitStep::Skipped);
                };
                heap_args.push(raw);
            }
            run(heap_args.as_slice())?
        };

        if metered {
            if retired == 0 && matches!(
                &exit,
                NativeExit::DeoptToTier0 { vbc_pc: 0, .. }
                    | NativeExit::DivisionByZero { vbc_pc: 0, .. }
            ) {
                // No native effects or writes. Keep the original parameter
                // carriers, first-step charge and any completed poll.
                return Ok(LiveJitStep::EntryGuard);
            }
            // Undo the speculative first charge. A deopt resumes before the
            // unexecuted command. An exhausted backedge resumes at its target.
            state.global_instruction_count = before + retired;
        } else {
            let consumed = match &exit {
                NativeExit::Returned { remaining_fuel, .. }
                | NativeExit::DeoptToTier0 { remaining_fuel, .. } => {
                    fuel.saturating_sub(*remaining_fuel)
                }
                NativeExit::FuelExhausted { .. } => fuel,
                NativeExit::DivisionByZero { .. } => 0,
            };
            state.global_instruction_count = state.global_instruction_count.saturating_add(consumed);
        }
        match exit {
            NativeExit::Returned { value, .. } => {
                let boxed = box_return_value(value, entry)?;
                Ok(LiveJitStep::ReturnedValue(boxed))
            }
            NativeExit::DeoptToTier0 { vbc_pc, regs, .. }
            | NativeExit::FuelExhausted { vbc_pc, regs }
            | NativeExit::DivisionByZero { vbc_pc, regs } => {
                materialize_live_regs(
                    state,
                    reg_base,
                    frame_reg_count,
                    &regs,
                    entry.slot_kinds_at_pc(vbc_pc),
                    active_views,
                )?;
                state.call_stack.set_pc(vbc_pc);
                Ok(LiveJitStep::Deopted)
            }
        }
    })();

    // Account once per completed transition, outside the native loop and
    // only after boxing or register materialization succeeded.
    match &step_result {
        Ok(LiveJitStep::ReturnedValue(_)) => {
            cache.exits.returned = cache.exits.returned.saturating_add(1);
        }
        Ok(LiveJitStep::Deopted | LiveJitStep::EntryGuard) => {
            cache.exits.deoptimized = cache.exits.deoptimized.saturating_add(1);
        }
        Ok(LiveJitStep::Skipped) | Err(_) => {}
    }
    state.baseline_jit = Some(cache);
    step_result
}

fn unbox_slot_kind(val: Value, kind: ScalarSlotKind) -> Option<i64> {
    match kind {
        ScalarSlotKind::Int => val.try_as_u64_bits().map(|bits| bits as i64),
        ScalarSlotKind::Float => val.is_float().then(|| val.as_f64().to_bits() as i64),
        ScalarSlotKind::Bool => val.is_bool().then(|| i64::from(val.as_bool())),
        ScalarSlotKind::Unit => val.is_unit().then_some(0),
        _ => None,
    }
}

fn run_native_window(
    entry_ptr: usize,
    buf: &mut [i64],
    views: &[JitArrayView],
    fuel: u64,
    retired: &mut u64,
) -> (u32, u32, u64) {
    #[allow(unused_mut)]
    let mut rem_fuel = fuel;
    let mut out_val: i64 = 0;
    #[allow(unused_mut)]
    let mut deopt_pc: u32 = 0;
    let views_ptr = if views.is_empty() {
        std::ptr::null()
    } else {
        views.as_ptr()
    };
    let retired_ptr = std::ptr::from_mut(retired);
    #[cfg(any(target_arch = "aarch64", target_arch = "x86_64"))]
    let status = {
        let entry: JitEntryFn = unsafe { std::mem::transmute(entry_ptr) };
        unsafe { entry(buf.as_mut_ptr(), &mut rem_fuel, &mut out_val, &mut deopt_pc, views_ptr, retired_ptr) }
    };
    #[cfg(not(any(target_arch = "aarch64", target_arch = "x86_64")))]
    let status = {
        let _ = (entry_ptr, buf, views_ptr, retired_ptr, &mut out_val);
        STATUS_DEOPT_TO_TIER0
    };
    (status, deopt_pc, rem_fuel)
}

/// Attempt mid-function on-stack replacement (OSR) for a verified pure
/// numeric/array loop header at `(func_id, entry_pc)`.
pub(crate) fn try_execute_live_osr_loop(
    state: &mut InterpreterState,
    func_id: FunctionId,
    entry_pc: u32,
    max_instructions: u64,
    timeout_deadline: Option<Instant>,
) -> InterpreterResult<LiveJitStep> {
    let Some(frame) = state.call_stack.current() else {
        return Ok(LiveJitStep::Skipped);
    };
    if frame.operand_end != u32::MAX || state.pending_call_witness.is_some() {
        return Ok(LiveJitStep::Skipped);
    }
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
    let step_result = (|| -> InterpreterResult<LiveJitStep> {
        let poll = crate::interpreter::dispatch_table::live_jit_poll_window(state);
        let metered = max_instructions != 0 || poll.is_some();
        cache.select_metering(metered);
        let Some(loop_entry) = cache.get_or_compile_osr_loop(&state.module, func_id, entry_pc)
        else {
            return Ok(LiveJitStep::Skipped);
        };
        if loop_entry.register_count > frame_reg_count
            || !state.call_stack.can_push_frames(usize::from(loop_entry.nested_frames))
        {
            return Ok(LiveJitStep::Skipped);
        }

        let view_params = loop_entry.view_params.as_slice();
        let mut stack_views = [JitArrayView::default(); MAX_JIT_VIEWS];
        if !crate::interpreter::dispatch_table::handlers::jit_views::resolve_live_view_table(
            state,
            reg_base,
            view_params,
            &mut stack_views,
        ) {
            return Ok(LiveJitStep::Skipped);
        }
        let active_views = &stack_views[..view_params.len()];

        let mut fuel: u64 = if state.config.cancel_flag.is_some() || timeout_deadline.is_some() {
            65_536
        } else {
            10_000_000
        };
        let before = state.global_instruction_count.saturating_sub(1);
        if metered {
            let available = if max_instructions == 0 {
                u64::MAX
            } else {
                max_instructions.saturating_sub(before)
            }
            .min(poll.unwrap_or(u64::MAX));
            let segments = available / loop_entry.max_segment_steps;
            if segments == 0 {
                return Ok(LiveJitStep::Skipped);
            }
            fuel = fuel.min(segments - 1);
        }

        let reg_count = usize::from(loop_entry.register_count).max(1);
        let mut stack_regs = [0i64; STACK_REG_WINDOW];
        let mut heap_regs: List<i64>;
        let buf: &mut [i64] = if reg_count <= STACK_REG_WINDOW {
            &mut stack_regs[..reg_count]
        } else {
            heap_regs = List::from_elem(0i64, reg_count);
            heap_regs.as_mut_slice()
        };

        // Strictly validate and unbox every live-in scalar register.
        for &(reg_idx, kind) in loop_entry.live_in_scalars.iter() {
            let val = state.registers.get(reg_base, Reg(reg_idx));
            let Some(raw) = unbox_slot_kind(val, kind) else {
                return Ok(LiveJitStep::Skipped);
            };
            buf[usize::from(reg_idx)] = raw;
        }

        let mut retired = 0u64;
        let (status, vbc_pc, rem_fuel) =
            run_native_window(loop_entry.entry_ptr, buf, active_views, fuel, &mut retired);
        if !matches!(
            status,
            STATUS_DEOPT_TO_TIER0 | STATUS_FUEL_EXHAUSTED | STATUS_DIVISION_BY_ZERO
        ) {
            return Err(InterpreterError::InvalidBytecode {
                pc: vbc_pc as usize,
                message: format!("unexpected OSR JIT exit status {status}"),
            });
        }

        if metered {
            if retired == 0 && vbc_pc == entry_pc {
                #[cfg(feature = "dispatch_samples")]
                cache
                    .osr_samples
                    .record(func_id, entry_pc, vbc_pc, osr_samples::Exit::EntryGuard);
                return Ok(LiveJitStep::EntryGuard);
            }
            state.global_instruction_count = before + retired;
        } else {
            let consumed = match status {
                STATUS_DEOPT_TO_TIER0 => fuel.saturating_sub(rem_fuel),
                STATUS_FUEL_EXHAUSTED => fuel,
                _ => 0,
            };
            state.global_instruction_count = state.global_instruction_count.saturating_add(consumed);
        }

        // Materialize ONLY registers written inside the loop, leaving all other
        // outer-frame locals, references, and heap owners completely untouched.
        let slot_kinds = loop_entry.slot_kinds_at_pc(vbc_pc);
        for &wr in loop_entry.written_regs.iter() {
            let i = usize::from(wr);
            let kind = slot_kinds.get(i).copied().unwrap_or(ScalarSlotKind::Unknown);
            if let ScalarSlotKind::ArrayView {
                param_idx,
                source_field,
                ..
            } = kind
            {
                if let Some((owner_view_idx, field_idx)) = source_field {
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
                    state.registers.set(reg_base, Reg(wr), field_val);
                } else if wr != param_idx {
                    let orig = state.registers.get(reg_base, Reg(param_idx));
                    state.registers.set(reg_base, Reg(wr), orig);
                }
                continue;
            }
            if let ScalarSlotKind::RecordView { param_idx, .. } = kind {
                if wr != param_idx {
                    let orig = state.registers.get(reg_base, Reg(param_idx));
                    state.registers.set(reg_base, Reg(wr), orig);
                }
                continue;
            }
            if !kind.is_live_value() {
                continue;
            }
            restore_scalar(state, reg_base, Reg(wr), buf[i], kind)?;
        }
        state.call_stack.set_pc(vbc_pc);
        clean_loop_exit = status == STATUS_DEOPT_TO_TIER0 && loop_entry.exit_pcs.contains(&vbc_pc);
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

    match &step_result {
        Ok(LiveJitStep::Deopted) if clean_loop_exit => {
            cache.exits.returned = cache.exits.returned.saturating_add(1);
        }
        Ok(LiveJitStep::Deopted | LiveJitStep::EntryGuard) => {
            cache.exits.deoptimized = cache.exits.deoptimized.saturating_add(1);
        }
        Ok(LiveJitStep::ReturnedValue(_)) => {
            cache.exits.returned = cache.exits.returned.saturating_add(1);
        }
        Ok(LiveJitStep::Skipped) | Err(_) => {}
    }
    state.baseline_jit = Some(cache);
    step_result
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
        .map_err(|used| InterpreterError::StackOverflow {
            depth: used,
            max_depth: used,
        })?;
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
        .map_err(|used| InterpreterError::StackOverflow {
            depth: used,
            max_depth: used,
        })?;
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
