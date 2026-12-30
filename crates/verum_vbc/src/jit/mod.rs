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
pub mod exec_mem;
pub mod verify;

use crate::instruction::Reg;
use crate::interpreter::{Interpreter, InterpreterError, InterpreterResult, InterpreterState};
use crate::module::{FunctionId, VbcModule};
use crate::typed_facts::{TypedExecutionFacts, ValueRep};
use crate::value::Value;
use aarch64::{
    EmittedAArch64, PcMapEntry, STATUS_DEOPT_TO_TIER0, STATUS_DIVISION_BY_ZERO,
    STATUS_FUEL_EXHAUSTED, STATUS_NORMAL_RETURN, emit_aarch64,
};
use exec_mem::{ExecCodeBuffer, ExecMemError};
use std::sync::Arc;
use std::time::Instant;
use verify::{
    JitRejectReason, ScalarSlotKind, VerifiedNativeCall, VerifiedScalarRegion,
    verify_scalar_region_with_callees,
};
use verum_common::{List, Text};

/// Maximum call-graph compilation nesting depth for direct native scalar calls.
const MAX_CALLEE_COMPILE_DEPTH: usize = 4;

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

type JitEntryFn = unsafe extern "C" fn(
    regs: *mut i64,
    fuel: *mut u64,
    out_val: *mut i64,
    deopt_pc: *mut u32,
) -> u32;

impl CompiledScalarRegion {
    /// Verify `func_id` against `facts`, emit AArch64 machine code, and map it
    /// into a W^X executable buffer (only when `policy == JitPolicy::AllowNative`).
    pub fn compile(
        policy: JitPolicy,
        module: &VbcModule,
        func_id: FunctionId,
        facts: &TypedExecutionFacts,
    ) -> Result<Self, JitCompileError> {
        Self::compile_with_callees(policy, module, func_id, facts, false, &mut |_| None)
    }

    /// Compile with optional verified direct scalar callee resolution.
    pub fn compile_with_callees(
        policy: JitPolicy,
        module: &VbcModule,
        func_id: FunctionId,
        facts: &TypedExecutionFacts,
        allow_entry_cold_deopt: bool,
        resolve_callee: &mut dyn FnMut(FunctionId) -> Option<VerifiedNativeCall>,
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
        let EmittedAArch64 { code, pc_map } = emit_aarch64(&region);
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
        if args.len() != self.region.param_count {
            return Err(InterpreterError::InvalidOperand {
                message: format!(
                    "JIT arity mismatch: expected {}, got {}",
                    self.region.param_count,
                    args.len()
                ),
            });
        }
        let reg_count = usize::from(self.region.register_count)
            .max(args.len())
            .max(1);
        let mut regs: List<i64> = List::from_elem(0i64, reg_count);
        for (i, &arg) in args.iter().enumerate() {
            regs[i] = arg;
        }
        let mut rem_fuel = fuel;
        let mut out_val: i64 = 0;
        let mut deopt_pc: u32 = 0;

        #[cfg(target_arch = "aarch64")]
        let status = {
            // SAFETY: `self.buffer` holds verified AArch64 code matching `JitEntryFn`
            // ABI, sealed RX with flushed icache, and `regs` has `reg_count` valid
            // i64 slots covering every verified register access.
            let entry: JitEntryFn = unsafe { std::mem::transmute(self.buffer.as_ptr()) };
            unsafe { entry(regs.as_mut_ptr(), &mut rem_fuel, &mut out_val, &mut deopt_pc) }
        };
        #[cfg(not(target_arch = "aarch64"))]
        let status: u32 = {
            let _ = (&mut rem_fuel, &mut out_val, &mut deopt_pc);
            unreachable!("ExecCodeBuffer::from_bytes only succeeds on aarch64");
        };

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

enum JitSlot {
    Unseen,
    Compiling,
    Compiled(Box<CompiledScalarRegion>),
    Rejected,
}

/// Per-image W^X code cache owned by [`InterpreterState`] when opted into
/// `JitPolicy::AllowNative`. Dropping `JitCache` (or replacing the image)
/// deterministically unmaps every compiled region.
pub struct JitCache {
    verified_functions: usize,
    slots: List<JitSlot>,
}

impl JitCache {
    pub fn new(verified_functions: usize) -> Self {
        let mut slots = List::with_capacity(verified_functions);
        for _ in 0..verified_functions {
            slots.push(JitSlot::Unseen);
        }
        Self {
            verified_functions,
            slots,
        }
    }

    pub fn verified_functions(&self) -> usize {
        self.verified_functions
    }

    /// Lazily verify and compile `func_id` (and up to `MAX_CALLEE_COMPILE_DEPTH`
    /// levels of verified pure-scalar callees), caching the result permanently
    /// for this image.
    pub fn get_or_compile(
        &mut self,
        module: &VbcModule,
        func_id: FunctionId,
    ) -> Option<&CompiledScalarRegion> {
        let idx = func_id.0 as usize;
        if idx >= self.verified_functions {
            return None;
        }
        if matches!(self.slots[idx], JitSlot::Unseen) {
            self.compile_slot(module, func_id, 0);
        }
        match &self.slots[idx] {
            JitSlot::Compiled(region) => Some(region.as_ref()),
            _ => None,
        }
    }

    fn compile_callee(
        &mut self,
        module: &VbcModule,
        callee_id: FunctionId,
        depth: usize,
    ) -> Option<VerifiedNativeCall> {
        if depth > MAX_CALLEE_COMPILE_DEPTH {
            return None;
        }
        let idx = callee_id.0 as usize;
        if idx >= self.verified_functions {
            return None;
        }
        if matches!(self.slots[idx], JitSlot::Unseen) {
            self.compile_slot(module, callee_id, depth);
        }
        match &self.slots[idx] {
            JitSlot::Compiled(region) => {
                let r = region.region();
                if r.has_deopt_ops || r.returns_unit {
                    return None;
                }
                Some(VerifiedNativeCall {
                    entry_ptr: region.entry_ptr(),
                    callee_reg_count: r.register_count,
                    callee_return_kind: r.return_slot_kind(),
                })
            }
            _ => None,
        }
    }

    fn compile_slot(&mut self, module: &VbcModule, func_id: FunctionId, depth: usize) {
        let idx = func_id.0 as usize;
        if idx >= self.verified_functions || !matches!(self.slots[idx], JitSlot::Unseen) {
            return;
        }
        self.slots[idx] = JitSlot::Compiling;
        let compiled = CompiledScalarRegion::compile_with_callees(
            JitPolicy::AllowNative,
            module,
            func_id,
            &module.typed_facts,
            depth == 0,
            &mut |callee_id| self.compile_callee(module, callee_id, depth + 1),
        );
        self.slots[idx] = match compiled {
            Ok(region) => JitSlot::Compiled(Box::new(region)),
            Err(_) => JitSlot::Rejected,
        };
    }
}

/// Outcome of attempting to run the live top frame through the opt-in baseline JIT.
pub(crate) enum LiveJitStep {
    /// Function not eligible or argument unboxing bailed — proceed with Tier-0.
    Skipped,
    /// Native execution completed the function and produced its return `Value`.
    ReturnedValue(Value),
    /// Native execution exited early (`FuelExhausted`, `DivisionByZero`, or
    /// `DeoptToTier0`) after materializing all live scalar registers and exact
    /// `vbc_pc` onto the active Tier-0 frame.
    Deopted,
}

fn unbox_arg(val: Value, rep: ValueRep) -> Option<i64> {
    match rep {
        ValueRep::UnboxedI64 => (val.is_int() && !val.is_boxed_i128()).then(|| val.as_i64()),
        ValueRep::UnboxedF64 => val.is_float().then(|| val.as_f64().to_bits() as i64),
        ValueRep::UnboxedBool => val.is_bool().then(|| i64::from(val.as_bool())),
        _ => None,
    }
}

fn box_slot_value(raw: i64, kind: ScalarSlotKind) -> InterpreterResult<Value> {
    match kind {
        ScalarSlotKind::Float => Ok(Value::from_f64(f64::from_bits(raw as u64))),
        ScalarSlotKind::Bool => Ok(Value::from_bool(raw != 0)),
        ScalarSlotKind::Unit => Ok(Value::unit()),
        ScalarSlotKind::Int | ScalarSlotKind::Unknown | ScalarSlotKind::Dead => {
            Ok(Value::try_from_i64(raw)?)
        }
    }
}

fn box_return_value(raw: i64, region: &VerifiedScalarRegion) -> InterpreterResult<Value> {
    if region.returns_unit {
        return Ok(Value::unit());
    }
    match region.return_rep {
        ValueRep::UnboxedI64 => Ok(Value::try_from_i64(raw)?),
        ValueRep::UnboxedF64 => Ok(Value::from_f64(f64::from_bits(raw as u64))),
        ValueRep::UnboxedBool => Ok(Value::from_bool(raw != 0)),
        _ => Ok(Value::unit()),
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
    if frame.operand_end != u32::MAX {
        return Ok(LiveJitStep::Skipped);
    }
    let reg_base = frame.reg_base;
    let frame_reg_count = frame.reg_count;

    // Temporarily move `baseline_jit` out of `state` to avoid aliasing borrows
    // while reading `state.module` and `state.registers`.
    let Some(mut cache) = state.baseline_jit.take() else {
        return Ok(LiveJitStep::Skipped);
    };

    let step_result = (|| -> InterpreterResult<LiveJitStep> {
        let Some(compiled) = cache.get_or_compile(&state.module, func_id) else {
            return Ok(LiveJitStep::Skipped);
        };
        let region = compiled.region();
        if region.register_count > frame_reg_count {
            return Ok(LiveJitStep::Skipped);
        }

        // Unbox live argument registers according to verified `TypedExecutionFacts`.
        let mut args: List<i64> = List::with_capacity(region.param_count);
        for (idx, &rep) in region.param_reps.iter().enumerate() {
            let val = state.registers.get(reg_base, Reg(idx as u16));
            let Some(raw) = unbox_arg(val, rep) else {
                return Ok(LiveJitStep::Skipped);
            };
            args.push(raw);
        }

        // Compute conservative backedge fuel respecting `max_instructions`,
        // cooperative cancellation, and wall-clock timeout.
        let mut fuel: u64 = if state.config.cancel_flag.is_some() || timeout_deadline.is_some() {
            65_536
        } else {
            10_000_000
        };
        if max_instructions > 0 {
            let remaining = max_instructions.saturating_sub(state.global_instruction_count);
            let per_iter = (region.instructions.len() as u64).max(1);
            let capped = remaining / per_iter;
            if capped == 0 {
                return Ok(LiveJitStep::Skipped);
            }
            fuel = fuel.min(capped);
        }

        match compiled.execute(args.as_slice(), fuel)? {
            NativeExit::Returned {
                value,
                remaining_fuel,
            } => {
                state.global_instruction_count = state
                    .global_instruction_count
                    .saturating_add(fuel.saturating_sub(remaining_fuel));
                let boxed = box_return_value(value, region)?;
                Ok(LiveJitStep::ReturnedValue(boxed))
            }
            NativeExit::DeoptToTier0 {
                vbc_pc,
                regs,
                remaining_fuel,
            } => {
                state.global_instruction_count = state
                    .global_instruction_count
                    .saturating_add(fuel.saturating_sub(remaining_fuel));
                materialize_live_regs(
                    state,
                    reg_base,
                    frame_reg_count,
                    &regs,
                    region.slot_kinds_at_pc(vbc_pc),
                )?;
                state.call_stack.set_pc(vbc_pc);
                Ok(LiveJitStep::Deopted)
            }
            NativeExit::FuelExhausted { vbc_pc, regs } => {
                state.global_instruction_count = state.global_instruction_count.saturating_add(fuel);
                materialize_live_regs(
                    state,
                    reg_base,
                    frame_reg_count,
                    &regs,
                    region.slot_kinds_at_pc(vbc_pc),
                )?;
                state.call_stack.set_pc(vbc_pc);
                Ok(LiveJitStep::Deopted)
            }
            NativeExit::DivisionByZero { vbc_pc, regs } => {
                materialize_live_regs(
                    state,
                    reg_base,
                    frame_reg_count,
                    &regs,
                    region.slot_kinds_at_pc(vbc_pc),
                )?;
                state.call_stack.set_pc(vbc_pc);
                Ok(LiveJitStep::Deopted)
            }
        }
    })();

    state.baseline_jit = Some(cache);
    step_result
}

fn materialize_live_regs(
    state: &mut InterpreterState,
    reg_base: u32,
    frame_reg_count: u16,
    regs: &[i64],
    slot_kinds: &[ScalarSlotKind],
) -> InterpreterResult<()> {
    for (i, &raw) in regs.iter().enumerate().take(usize::from(frame_reg_count)) {
        let kind = slot_kinds.get(i).copied().unwrap_or(ScalarSlotKind::Unknown);
        if !kind.is_live_value() {
            // Never clobber registers untouched or dead at this PC.
            continue;
        }
        let boxed = box_slot_value(raw, kind)?;
        state.registers.set(reg_base, Reg(i as u16), boxed);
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
