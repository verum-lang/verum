#![allow(missing_docs)]
//! Compact, Verum-owned verified baseline JIT prototype (T6607).
//!
//! Design boundaries (matching T6607 acceptance criteria):
//! - Zero external compiler/JIT dependencies (no Cranelift, no embedded LLVM).
//! - Default-OFF (`JitPolicy::Disabled`); explicit opt-in required.
//! - Consumes ONLY verified [`TypedExecutionFacts`] + canonical VBC bytecode
//!   decoding via [`verify_scalar_region`].
//! - Explicit inputs, exits, backedge fuel budget, exact recoverable VBC PC
//!   maps, W^X host permission enforcement, deterministic `munmap` on `Drop`,
//!   and portable Tier-0 interpreter fallback on rejection or denied permission.

pub mod aarch64;
pub mod exec_mem;
pub mod verify;

use crate::instruction::Reg;
use crate::interpreter::{Interpreter, InterpreterError, InterpreterResult};
use crate::module::{FunctionId, VbcModule};
use crate::typed_facts::{TypedExecutionFacts, ValueRep};
use crate::value::Value;
use aarch64::{
    EmittedAArch64, PcMapEntry, STATUS_DIVISION_BY_ZERO, STATUS_FUEL_EXHAUSTED,
    STATUS_NORMAL_RETURN, emit_aarch64,
};
use exec_mem::{ExecCodeBuffer, ExecMemError};
use std::sync::Arc;
use std::time::Instant;
use verify::{JitRejectReason, ScalarSlotKind, VerifiedScalarRegion, verify_scalar_region};
use verum_common::{List, Text};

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
    Returned {
        value: i64,
        remaining_fuel: u64,
    },
    /// Backedge fuel hit zero at exact recoverable `vbc_pc` with full live
    /// register snapshot ready for Tier-0 resumption.
    FuelExhausted {
        vbc_pc: u32,
        regs: List<i64>,
    },
    /// Division or remainder by zero at exact recoverable `vbc_pc`.
    DivisionByZero {
        vbc_pc: u32,
        regs: List<i64>,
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
        if policy != JitPolicy::AllowNative {
            return Err(JitCompileError::PolicyDisabled);
        }
        let t0 = Instant::now();
        let region = verify_scalar_region(module, func_id, facts)
            .map_err(JitCompileError::Rejected)?;
        let EmittedAArch64 { code, pc_map } = emit_aarch64(&region);
        let buffer = ExecCodeBuffer::from_bytes(code.as_slice())
            .map_err(JitCompileError::ExecMem)?;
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
        let reg_count = usize::from(self.region.register_count).max(args.len()).max(1);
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
            other => Err(InterpreterError::InvalidBytecode {
                pc: deopt_pc as usize,
                message: format!("unexpected JIT exit status {other}"),
            }),
        }
    }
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
/// (`Int`, `Float`, `Bool`) so IEEE-754 doubles marshal losslessly into Tier-0.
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
        let boxed = match kind {
            ScalarSlotKind::Float => Value::from_f64(f64::from_bits(val as u64)),
            ScalarSlotKind::Bool => Value::from_bool(val != 0),
            ScalarSlotKind::Int | ScalarSlotKind::Unknown => Value::try_from_i64(val)?,
        };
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
    for (i, &arg) in args.iter().enumerate().take(usize::from(reg_count)) {
        vm.state
            .registers
            .set(reg_base, Reg(i as u16), Value::try_from_i64(arg)?);
    }
    crate::interpreter::dispatch_loop_table(&mut vm.state)
}

/// Convert a native scalar exit value back into a VBC [`Value`] using `return_rep`.
pub fn native_result_to_value(val: i64, rep: ValueRep) -> InterpreterResult<Value> {
    match rep {
        ValueRep::UnboxedBool => Ok(Value::from_bool(val != 0)),
        ValueRep::UnboxedF64 => Ok(Value::from_f64(f64::from_bits(val as u64))),
        _ => Ok(Value::try_from_i64(val)?),
    }
}
