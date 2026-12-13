//! `Opcode::TimeExtended` (0xF0) — the time-clock family's honest home
//! (T0852).  These arms lived in `ffi_extended.rs` as
//! `SystemSubOpcode::Time*` squatters; the operations have nothing to
//! do with FFI.
//!
//! Wire: standard extended envelope `[0xF0][sub_op][len][operands]`
//! via `dispatch_enveloped`.

use super::super::DispatchResult;
use super::super::super::error::InterpreterResult;
use super::super::super::state::InterpreterState;
use super::bytecode_io::read_reg;
use super::envelope::dispatch_enveloped;
use super::method_dispatch::{monotonic_nanos_shared, realtime_nanos_shared};
use crate::instruction::{Opcode, TimeSubOpcode};
use crate::interpreter::error::InterpreterError;
use crate::value::Value;

pub(in super::super) fn handle_time_extended(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    dispatch_enveloped(state, time_extended_body)
}

/// The configured target and the physical execution CPU must both support
/// the operation. A standalone VM without cross-target settings runs locally.
pub(super) fn rdtscp(state: &mut InterpreterState) -> InterpreterResult<Value> {
    if state.module.header.version_minor < crate::format::RDTSCP_VERSION {
        return Err(InterpreterError::InvalidOperand {
            message: "RDTSCP requires VBC 2.141".into(),
        });
    }
    if state.config.target_capabilities.as_ref()
        .is_some_and(|target| !crate::target::is_x86_64_target(&target.triple))
    {
        return Err(InterpreterError::Panic {
            message: "RDTSCP requires an x86_64 target".into(),
        });
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        Err(InterpreterError::Panic {
            message: "RDTSCP requires an x86_64 execution CPU".into(),
        })
    }
    #[cfg(target_arch = "x86_64")]
    {
        let supported = crate::target::supports_rdtscp(|leaf| {
            // SAFETY: CPUID is part of the x86_64 baseline. Earlier Rust
            // toolchains still declare this architecture intrinsic unsafe.
            #[allow(unused_unsafe)]
            let registers = unsafe { core::arch::x86_64::__cpuid(leaf) };
            (registers.eax, registers.edx)
        });
        if !supported {
            return Err(InterpreterError::Panic {
                message: "execution CPU does not support RDTSCP".into(),
            });
        }
        let mut auxiliary = 0u32;
        // SAFETY: CPUID confirmed RDTSCP and the output points to a live u32.
        let timestamp = unsafe { core::arch::x86_64::__rdtscp(&mut auxiliary) };
        state.alloc_tuple(&[Value::from_i64(timestamp as i64), Value::from_i64(i64::from(auxiliary))])
    }
}

fn time_extended_body(
    state: &mut InterpreterState,
    sub_op_byte: u8,
) -> InterpreterResult<DispatchResult> {
    match TimeSubOpcode::from_byte(sub_op_byte) {
        Some(TimeSubOpcode::Rdtscp) => {
            let dst = super::bytecode_io::read_operand(state, crate::encoding::decode_rdtscp)?;
            if state.call_stack.current().is_none_or(|frame| dst.0 >= frame.reg_count) {
                return Err(InterpreterError::InvalidOperand {
                    message: "invalid RDTSCP destination register".into(),
                });
            }
            let pair = rdtscp(state)?;
            state.set_reg(dst, pair);
            Ok(DispatchResult::Continue)
        }
        Some(TimeSubOpcode::MonotonicNanos) => {
            let dst = read_reg(state)?;
            state.set_reg(dst, Value::from_i64(monotonic_nanos_shared()));
            Ok(DispatchResult::Continue)
        }
        Some(TimeSubOpcode::RealtimeNanos) => {
            let dst = read_reg(state)?;
            state.set_reg(dst, Value::from_i64(realtime_nanos_shared()));
            Ok(DispatchResult::Continue)
        }
        Some(TimeSubOpcode::MonotonicRawNanos) => {
            // Same as MonotonicNanos for the interpreter (no NTP
            // distinction at Tier 0).
            let dst = read_reg(state)?;
            state.set_reg(dst, Value::from_i64(monotonic_nanos_shared()));
            Ok(DispatchResult::Continue)
        }
        Some(TimeSubOpcode::SleepNanos) => {
            let nanos_reg = read_reg(state)?;
            // BOXED-INT-OPERAND-1: the duration can arrive boxed
            // (`ns as UInt64`) — the canonical maybe-boxed reader, or
            // the sleep silently no-ops on box bits.
            let nanos = state.get_reg(nanos_reg).as_integer_compatible();
            if nanos > 0 {
                std::thread::sleep(std::time::Duration::from_nanos(nanos as u64));
            }
            Ok(DispatchResult::Continue)
        }
        Some(TimeSubOpcode::ThreadCpuNanos) | Some(TimeSubOpcode::ProcessCpuNanos) => {
            // Tier-0 approximates cpu-time clocks with the monotonic
            // clock (single-threaded interpreter).
            let dst = read_reg(state)?;
            state.set_reg(dst, Value::from_i64(monotonic_nanos_shared()));
            Ok(DispatchResult::Continue)
        }
        Some(TimeSubOpcode::SleepMillis) => {
            let ms_reg = read_reg(state)?;
            let ms = state.get_reg(ms_reg).as_integer_compatible();
            if ms > 0 {
                std::thread::sleep(std::time::Duration::from_millis(ms as u64));
            }
            Ok(DispatchResult::Continue)
        }
        None => Err(InterpreterError::NotImplemented {
            feature: "time_extended sub-opcode",
            opcode: Some(Opcode::TimeExtended),
        }),
    }
}
