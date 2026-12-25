//! Forward tape recording for the interpreter's reverse-mode autodiff.
//!
//! This is the single place where forward arithmetic reaches the gradient
//! tape. Arithmetic handlers call [`record_binop`] / [`record_unop`]
//! unconditionally; both open with one test of `state.grad_recording` and
//! return immediately when no gradient scope is active. That test is the only
//! cost the ordinary interpreter path pays — a single, perfectly predicted
//! branch on a `bool` that already shares a cache line with the hot
//! interpreter state. Every byte of real recording work lives in `#[cold]`
//! out-of-line functions, so the common path spends no registers and no
//! instruction-cache footprint on autodiff.
//!
//! Keeping the logic here (rather than copying it into each handler) means a
//! new differentiable opcode is wired by adding one call plus, if the VJP rule
//! needs a saved activation, one arm to the tables in
//! [`saved_for_unop`] / [`saved_for_binop`].

use super::autodiff::{GradMode, SavedValue, ScopeId, TapeOp, TensorId};
use super::error::{InterpreterError, InterpreterResult};
use super::state::InterpreterState;
use super::tensor::{DType, TensorHandle};
use crate::instruction::Reg;

/// Recording policy is independent of whether a numerical tape is open.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum RecordingPolicy {
    #[default]
    Enabled,
    Disabled,
    Inference,
}

/// The stack follows its executing task. Tokens remain unique across tasks on the VM.
#[derive(Debug, Default)]
pub(crate) struct RecordingGuards(Vec<(u32, RecordingPolicy)>);

impl RecordingGuards {
    pub(crate) fn policy(&self) -> RecordingPolicy {
        self.0.last().map(|(_, mode)| *mode).unwrap_or_default()
    }

    pub(crate) fn enter(&mut self, sequence: &mut u32, mode: RecordingPolicy) -> InterpreterResult<u32> {
        if self.0.len() >= crate::instruction::MAX_RECORDING_GUARDS {
            return Err(guard_error("gradient recording guard nesting limit exceeded"));
        }
        let token = sequence.checked_add(1).ok_or_else(|| guard_error("gradient recording guard tokens exhausted"))?;
        let effective = if self.policy() == RecordingPolicy::Inference { RecordingPolicy::Inference } else { mode };
        self.0.push((token, effective));
        *sequence = token;
        Ok(token)
    }

    pub(crate) fn exit(&mut self, token: u32) -> InterpreterResult<()> {
        if self.0.last().map(|(id, _)| *id) != Some(token) {
            return Err(guard_error("gradient recording guard is not the active innermost guard"));
        }
        self.0.pop();
        Ok(())
    }

    pub(crate) fn unwind(&mut self, watermark: u32) {
        while self.0.last().is_some_and(|(id, _)| *id > watermark) { self.0.pop(); }
    }
}

pub(crate) fn guard_error(reason: &str) -> InterpreterError {
    InterpreterError::InvalidOperand { message: reason.into() }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum ScalarRecording {    Forward { depth: usize },
    Reverse { depth: usize, scope: u32 },
    Hessian { depth: usize, scope: u32 },
}

impl ScalarRecording {
    fn depth(self) -> usize {
        match self {
            Self::Forward { depth } | Self::Reverse { depth, .. } | Self::Hessian { depth, .. } => depth,
        }
    }
}

/// Scalars enter the tape as rank-0 tensors so they reuse the one reverse
/// engine and its VJP rules rather than needing a parallel scalar engine.
fn scalar_node_value(v: f64) -> Option<TensorHandle> {
    TensorHandle::full(&[], DType::F64, v)
}

fn forward_error(reason: &str) -> InterpreterError {
    InterpreterError::UnsupportedRuntimeOperation {
        operation: "forward-mode differentiation".into(),
        reason: reason.into(),
    }
}

pub(crate) fn reverse_error(reason: &str) -> InterpreterError {
    InterpreterError::UnsupportedRuntimeOperation {
        operation: "reverse-mode differentiation".into(),
        reason: reason.into(),
    }
}

/// Seed the input register's identity before the user's callable runs.
pub(crate) fn begin_forward(
    state: &mut InterpreterState, primal: Reg, seed: Reg,
) -> InterpreterResult<ScopeId> {
    if state.grad_guards.policy() != RecordingPolicy::Enabled {
        return Err(guard_error("numerical differentiation is disabled in this recording scope"));
    }
    if state.grad_tape.current_scope().is_some() {
        return Err(forward_error("nested gradient recordings require higher-order differentiation"));
    }
    let value = state.get_reg(primal).try_as_f64().ok_or_else(|| forward_error("expected a Float primal"))?;
    let direction = state.get_reg(seed).try_as_f64().ok_or_else(|| forward_error("expected a Float tangent"))?;
    let input = scalar_node_value(value).ok_or_else(|| forward_error("cannot allocate the primal"))?;
    let tangent = scalar_node_value(direction).ok_or_else(|| forward_error("cannot allocate the tangent"))?;
    let id = state.grad_tape.begin_scope(GradMode::Forward).ok_or_else(|| forward_error("gradient scope limit exceeded"))?;
    let Some(node) = state.grad_tape.track_tensor(input) else {
        state.grad_tape.end_scope();
        return Err(forward_error("cannot record the primal"));
    };
    if state.grad_tape.set_input_tangent(node, tangent).is_none() {
        state.grad_tape.end_scope();
        return Err(forward_error("cannot seed the recorded primal"));
    }
    state.scalar_recording = Some(ScalarRecording::Forward { depth: state.call_stack.depth() });
    state.grad_reg_nodes.clear();
    state.grad_pending_return = None;
    state.grad_unsupported = None;
    bind(state, primal, node, value);
    state.grad_recording = true;
    Ok(id)
}

/// Evaluate the reached output once. A constant can equal the input numerically
/// and still have no recorded dependency on it.
pub(crate) fn finish_forward(
    state: &mut InterpreterState, scope: i64, primal: Reg,
) -> InterpreterResult<f64> {
    let current = state.grad_tape.current_scope();
    if state.scalar_recording != Some(ScalarRecording::Forward { depth: state.call_stack.depth() }) ||
        !current.is_some_and(|s| s.mode == GradMode::Forward && i64::from(s.id.0) == scope) {
        return Err(forward_error("expected the matching live forward scope"));
    }
    let result = (|| {
        let value = state.get_reg(primal).try_as_f64().ok_or_else(|| forward_error("expected a Float output"))?;
        if let Some(operation) = state.grad_unsupported {
            return Err(forward_error(operation));
        }
        let Some(&(output, stamp)) = state.grad_reg_nodes.get(&slot_of(state, primal)) else { return Ok(0.0); };
        if stamp != value.to_bits() { return Ok(0.0); }
        state.grad_tape.backward().ok_or_else(|| forward_error("missing a forward differentiation rule"))?;
        match state.grad_tape.get_tangent(output) {
            Some(tangent) => tangent.get_scalar_f64()
                .ok_or_else(|| forward_error("expected a scalar Float tangent for this output")),
            None => Ok(0.0),
        }
    })();
    discard_recording(state);
    result
}

fn discard_recording(state: &mut InterpreterState) {
    state.grad_tape.end_scope();
    clear_recording(state);
}

fn clear_recording(state: &mut InterpreterState) {
    state.grad_recording = false;
    state.scalar_recording = None;
    state.hessian_input = None;
    state.hessian_dependencies.clear();
    state.grad_reg_nodes.clear();
    state.grad_pending_return = None;
    state.grad_unsupported = None;
}

/// Discard a failed callback's recording when execution leaves its owning frame.
pub(crate) fn unwind_recording(state: &mut InterpreterState, remaining_depth: usize) {
    if state.scalar_recording.is_some_and(|scope| scope.depth() > remaining_depth) {
        discard_recording(state);
    }
}

pub(crate) fn check_recording_return(state: &mut InterpreterState) -> InterpreterResult<()> {
    if let Some(scope) = state.scalar_recording.filter(|scope| scope.depth() == state.call_stack.depth()) {
        discard_recording(state);
        return Err(match scope {
            ScalarRecording::Forward { .. } => forward_error("forward scope left its owning frame before completion"),
            ScalarRecording::Reverse { .. } => reverse_error("reverse scope left its owning frame before completion"),
            ScalarRecording::Hessian { .. } => reverse_error("Hessian scope left its owning frame before completion"),
        });
    }
    Ok(())
}

/// A checked register reference and its source must name the same physical
/// slot, including when a task's logical frames have been paged apart.
#[inline]
fn slot_of(state: &InterpreterState, reg: Reg) -> u32 {
    state.registers.physical_slot(state.reg_base() + u32::from(reg.0))
}

/// Resolves the tape node a register currently holds, creating a leaf node if
/// the register is not tracked.
///
/// A stamp also guards against a changed value. Definitions and transfers
/// clear stale origins explicitly because unrelated values can have equal bits.
fn node_for(state: &mut InterpreterState, reg: Reg, value: f64) -> Option<TensorId> {
    let slot = slot_of(state, reg);
    let bits = value.to_bits();

    if let Some((node, stamp)) = state.grad_reg_nodes.get(&slot) {
        if *stamp == bits {
            return Some(*node);
        }
    }

    let node = state.grad_tape.track_tensor(scalar_node_value(value)?)?;
    state.grad_reg_nodes.insert(slot, (node, bits));
    Some(node)
}

/// Binds a register to the tape node its value was just produced by.
fn bind(state: &mut InterpreterState, reg: Reg, node: TensorId, value: f64) {
    let slot = slot_of(state, reg);
    state.grad_reg_nodes.insert(slot, (node, value.to_bits()));
}

/// Activations a binary rule needs saved, per `compute_vjp`.
fn saved_for_binop(op: TapeOp, av: f64, bv: f64, result: f64) -> Option<Vec<SavedValue>> {
    let scalars: &[f64] = match op {
        // dx = dout * y, dy = dout * x
        TapeOp::Mul => &[av, bv],
        // dx = dout / y, dy = -dout * x / y^2
        TapeOp::Div => &[av, bv],
        // needs x, y and x^y
        TapeOp::Pow => &[av, bv, result],
        // Add/Sub route the cotangent through unchanged.
        _ => &[],
    };
    let mut saved = Vec::with_capacity(scalars.len());
    for s in scalars {
        saved.push(SavedValue::Tensor(scalar_node_value(*s)?));
    }
    Some(saved)
}

/// The single activation a unary rule needs saved, per `compute_vjp`.
///
/// The rules differ in what they want: some consume the output they just
/// produced (`exp`, `tanh`), some the input (`log`, `abs`), and the
/// trigonometric pair wants the *other* function of the input.
fn saved_for_unop(op: TapeOp, xv: f64, result: f64) -> Option<Option<SavedValue>> {
    let scalar = match op {
        TapeOp::Neg => None,
        TapeOp::Exp | TapeOp::Sqrt | TapeOp::Tanh | TapeOp::Sigmoid => Some(result),
        TapeOp::Log | TapeOp::Abs | TapeOp::Atanh => Some(xv),
        TapeOp::Sin => Some(xv.cos()),
        TapeOp::Cos => Some(xv.sin()),
        TapeOp::Tan => Some(1.0 + result * result),
        TapeOp::Sinh => Some(xv.cosh()),
        TapeOp::Cosh => Some(xv.sinh()),
        // Anything reaching here is not on the recorded-op list.
        _ => return None,
    };
    match scalar {
        None => Some(None),
        Some(s) => Some(Some(SavedValue::Tensor(scalar_node_value(s)?))),
    }
}

const SCALAR_TAPE_STORAGE: &str = "scalar gradient tape storage exhausted";
const SCALAR_TAPE_OPERATIONS: &str = "scalar gradient tape operation limit exceeded";

/// Records a binary float operation when a gradient scope is active.
#[inline(always)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn record_binop(
    state: &mut InterpreterState,
    op: TapeOp,
    dst: Reg,
    a: Reg,
    b: Reg,
    av: f64,
    bv: f64,
    result: f64,
) {
    if !state.grad_recording {
        return;
    }
    if state.grad_guards.policy() != RecordingPolicy::Enabled {
        clear_register(state, dst);
        return;
    }
    if let Err(reason) = record_binop_cold(state, op, dst, a, b, av, bv, result) {
        note_unsupported_cold(state, reason);
    }
}

#[cold]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn record_binop_cold(
    state: &mut InterpreterState,
    op: TapeOp,
    dst: Reg,
    a: Reg,
    b: Reg,
    av: f64,
    bv: f64,
    result: f64,
) -> Result<(), &'static str> {
    let lhs = node_for(state, a, av).ok_or(SCALAR_TAPE_STORAGE)?;
    let rhs = node_for(state, b, bv).ok_or(SCALAR_TAPE_STORAGE)?;
    if state.hessian_input.is_some() {
        if !(state.hessian_dependencies.contains(&lhs) || state.hessian_dependencies.contains(&rhs))
        {
            clear_register(state, dst);
            return Ok(());
        }
        if !super::dense_hessian::supports_second_order(op, av, bv, result) {
            return Err("no second-order rule for the reached scalar operation at this point");
        }
    }
    let tensor = scalar_node_value(result).ok_or("cannot allocate the scalar gradient output")?;
    let out = state.grad_tape.track_tensor(tensor).ok_or(SCALAR_TAPE_STORAGE)?;
    let saved = saved_for_binop(op, av, bv, result).ok_or("cannot save the binary gradient activations")?;
    state.grad_tape.record_op(op, &[lhs, rhs], out, saved).ok_or(SCALAR_TAPE_OPERATIONS)?;
    if state.hessian_input.is_some() {
        state.hessian_dependencies.insert(out);
    }
    bind(state, dst, out, result);
    Ok(())
}

/// Records a unary float operation when a gradient scope is active.
#[inline(always)]
pub(crate) fn record_unop(
    state: &mut InterpreterState,
    op: TapeOp,
    dst: Reg,
    src: Reg,
    xv: f64,
    result: f64,
) {
    if !state.grad_recording {
        return;
    }
    if state.grad_guards.policy() != RecordingPolicy::Enabled {
        clear_register(state, dst);
        return;
    }
    if let Err(reason) = record_unop_cold(state, op, dst, src, xv, result) {
        note_unsupported_cold(state, reason);
    }
}

#[cold]
#[inline(never)]
fn record_unop_cold(
    state: &mut InterpreterState,
    op: TapeOp,
    dst: Reg,
    src: Reg,
    xv: f64,
    result: f64,
) -> Result<(), &'static str> {
    let input = node_for(state, src, xv).ok_or(SCALAR_TAPE_STORAGE)?;
    if state.hessian_input.is_some() {
        if !(state.hessian_dependencies.contains(&input)) {
            clear_register(state, dst);
            return Ok(());
        }
        if !super::dense_hessian::supports_second_order(op, xv, 0.0, result) {
            return Err("no second-order rule for the reached scalar operation at this point");
        }
    }
    let tensor = scalar_node_value(result).ok_or("cannot allocate the scalar gradient output")?;
    let out = state.grad_tape.track_tensor(tensor).ok_or(SCALAR_TAPE_STORAGE)?;
    let saved = saved_for_unop(op, xv, result).ok_or("cannot save the unary gradient activation")?;
    state.grad_tape.record_op(op, &[input], out, saved.into_iter().collect()).ok_or(SCALAR_TAPE_OPERATIONS)?;
    if state.hessian_input.is_some() {
        state.hessian_dependencies.insert(out);
    }
    bind(state, dst, out, result);
    Ok(())
}

/// Notes that a float operation with no VJP rule ran inside a gradient scope.
///
/// Such an operation breaks the chain: its result would otherwise re-enter the
/// tape as a fresh leaf and contribute a silent zero to the gradient. Recording
/// the name identifies the unsupported operation when the scope closes.
#[inline(always)]
pub(crate) fn note_unsupported(state: &mut InterpreterState, what: &'static str) {
    if !state.grad_recording || state.grad_guards.policy() != RecordingPolicy::Enabled {
        return;
    }
    note_unsupported_cold(state, what);
}

#[cold]
#[inline(never)]
fn note_unsupported_cold(state: &mut InterpreterState, what: &'static str) {
    if state.grad_unsupported.is_none() {
        state.grad_unsupported = Some(what);
    }
}

// ============================================================================
// Frame boundaries
// ============================================================================
//
// A call copies argument values into fresh callee slots and a return copies the
// result back into a caller slot. Both cross into slots the callee/caller never
// bound, so without carrying the binding across, a differentiated function's
// own parameter would look untracked and re-enter the tape as a leaf — which
// silently disconnects the gradient from `wrt` and yields exactly the 0.0 this
// wiring exists to eliminate.

/// An escaped cell retains the numeric value after frame pop, but carries
/// no tape identity. Diagnose the loss before a later implicit scalar read
/// can present the detached value as an independent argument. The register
/// reference already encodes a physical slot, including on paged stacks.
#[inline]
pub(crate) fn note_reference_escape(state: &mut InterpreterState, slot: u32, value: crate::value::Value) {
    if state.grad_recording && value.is_float()
        && state.grad_reg_nodes.get(&slot).is_some_and(|(_, stamp)| *stamp == value.as_f64().to_bits())
    {
        note_unsupported(state, "returned Float reference loses tape provenance");
    }
}

/// Carries a tape binding from a caller argument register into the callee slot
/// it was copied to.
#[inline(always)]
pub(crate) fn propagate_arg(
    state: &mut InterpreterState,
    caller_base: u32,
    src: Reg,
    callee_base: u32,
    dst: Reg,
) {
    if !state.grad_recording { return; }
    let source = state.registers.physical_slot(caller_base + u32::from(src.0));
    propagate_arg_from_slot(
        state,
        Some(source),
        callee_base + u32::from(dst.0),
    );
}

/// Transfers a physical source into a logical frame destination, clearing the
/// destination when the source has no recorded origin.
/// A heap/reference address is never interpreted as a register identity.
#[inline(always)]
pub(crate) fn propagate_arg_from_slot(
    state: &mut InterpreterState,
    source: Option<u32>,
    destination: u32,
) {
    if !state.grad_recording {
        return;
    }
    propagate_arg_cold(state, source, state.registers.physical_slot(destination));
}

/// Capture the source before a replacing instruction can overwrite an alias.
#[inline]
pub(crate) fn register_origin(state: &InterpreterState, src: Reg) -> Option<(TensorId, u64)> {
    if !state.grad_recording { return None; }
    let value = state.get_reg(src).try_as_f64()?;
    state.grad_reg_nodes.get(&slot_of(state, src)).copied().filter(|(_, stamp)| *stamp == value.to_bits())
}

#[inline]
pub(crate) fn store_register_origin(state: &mut InterpreterState, physical: u32, origin: Option<(TensorId, u64)>) {
    if state.grad_recording { set_slot_node(state, physical, origin); }
}

#[cold]
#[inline(never)]
fn propagate_arg_cold(
    state: &mut InterpreterState,
    source: Option<u32>,
    destination: u32,
) {
    let node = source.and_then(|slot| state.grad_reg_nodes.get(&slot).copied());
    set_slot_node(state, destination, node);
}

fn set_slot_node(
    state: &mut InterpreterState,
    destination: u32,
    node: Option<(TensorId, u64)>,
) {
    match node {
        Some(entry) => {
            state.grad_reg_nodes.insert(destination, entry);
        }
        None => {
            state.grad_reg_nodes.remove(&destination);
        }
    }
}

/// An independent definition replaces any prior binding at its destination.
#[inline(always)]
pub(crate) fn clear_register(state: &mut InterpreterState, dst: Reg) {
    if state.grad_recording {
        propagate_arg_cold(state, None, slot_of(state, dst));
    }
}

/// Carries a tape binding along a register-to-register move within one frame.
///
/// A move copies the value but not the binding, so without this the
/// destination would look untracked and the gradient chain would end there.
#[inline(always)]
pub(crate) fn propagate_move(state: &mut InterpreterState, src: Reg, dst: Reg) {
    if !state.grad_recording {
        return;
    }
    propagate_move_cold(state, src, dst);
}

/// A typed copy can duplicate an aggregate into new storage. Only an
/// immediate floating result carries the source register's scalar tape node.
#[inline(always)]
pub(crate) fn propagate_typed_copy(state: &mut InterpreterState, src: Reg, dst: Reg) {
    if state.grad_recording {
        let destination = slot_of(state, dst);
        let source = state.get_reg(dst).try_as_f64().map(|_| slot_of(state, src));
        propagate_arg_cold(state, source, destination);
    }
}

#[cold]
#[inline(never)]
fn propagate_move_cold(state: &mut InterpreterState, src: Reg, dst: Reg) {
    let from = slot_of(state, src);
    let to = slot_of(state, dst);
    let entry = state.grad_reg_nodes.get(&from).copied();
    set_slot_node(state, to, entry);
}

/// Rewrites bindings for a tail call, which shuffles arguments down to the
/// start of the *same* frame.
///
/// The whole set is snapshotted before anything is written, so an earlier
/// argument cannot clobber a later one's binding mid-shuffle. Slots whose
/// source was unbound are cleared rather than left stale.
#[inline(always)]
pub(crate) fn propagate_tail_args(
    state: &mut InterpreterState,
    base: u32,
    start: Reg,
    count: u16,
) {
    if !state.grad_recording {
        return;
    }
    propagate_tail_args_cold(state, base, start, count);
}

#[cold]
#[inline(never)]
fn propagate_tail_args_cold(state: &mut InterpreterState, base: u32, start: Reg, count: u16) {
    let snapshot: Vec<Option<(TensorId, u64)>> = (0..count)
        .map(|i| {
            state
                .grad_reg_nodes
                .get(&state.registers.physical_slot(base + u32::from(start.0) + u32::from(i)))
                .copied()
        })
        .collect();

    for (i, entry) in snapshot.into_iter().enumerate() {
        let slot = state.registers.physical_slot(base + i as u32);
        match entry {
            Some(e) => {
                state.grad_reg_nodes.insert(slot, e);
            }
            None => {
                state.grad_reg_nodes.remove(&slot);
            }
        }
    }
}

/// Captures the binding of a returned value before its frame is popped.
#[inline(always)]
pub(crate) fn capture_return(state: &mut InterpreterState, src: Reg) {
    if !state.grad_recording {
        return;
    }
    capture_return_cold(state, src);
}

#[cold]
#[inline(never)]
fn capture_return_cold(state: &mut InterpreterState, src: Reg) {
    let slot = slot_of(state, src);
    state.grad_pending_return = state.grad_reg_nodes.get(&slot).copied();
}

/// Re-attaches a captured return binding in the caller's frame.
///
/// The stamp is re-checked against the value actually written, so a binding
/// left over from an unrelated return can never be applied.
#[inline(always)]
pub(crate) fn restore_return(
    state: &mut InterpreterState,
    caller_base: u32,
    return_reg: Reg,
    value_bits: u64,
) {
    if !state.grad_recording {
        return;
    }
    restore_return_cold(state, caller_base, return_reg, value_bits);
}

#[cold]
#[inline(never)]
fn restore_return_cold(
    state: &mut InterpreterState,
    caller_base: u32,
    return_reg: Reg,
    value_bits: u64,
) {
    let node = state.grad_pending_return.take().filter(|(_, stamp)| *stamp == value_bits);
    let destination = state.registers.physical_slot(caller_base + u32::from(return_reg.0));
    set_slot_node(state, destination, node);
}

/// Opens a recording scope, seeding one leaf node per `wrt` register.
///
/// Called by `GradBegin`. Keeping this here rather than in the handler keeps
/// every register-to-node decision in one module.
pub(crate) fn begin_recording(
    state: &mut InterpreterState, scope: u32, mode: GradMode, wrt_regs: &[Reg],
) -> InterpreterResult<()> {
    if state.grad_guards.policy() != RecordingPolicy::Enabled {
        return Err(guard_error("numerical differentiation is disabled in this recording scope"));
    }
    if state.grad_tape.current_scope().is_some() {
        return Err(reverse_error("nested gradient recordings require higher-order differentiation"));
    }
    clear_recording(state);
    state.grad_tape.begin_scope(mode).ok_or_else(|| reverse_error("gradient scope limit exceeded"))?;
    let mut wrt = Vec::with_capacity(wrt_regs.len());
    let result = (|| {
        for &reg in wrt_regs {
            let value = state.get_reg(reg).try_as_f64().ok_or_else(|| reverse_error("expected a Float primal"))?;
            let tensor = scalar_node_value(value).ok_or_else(|| reverse_error("cannot allocate the primal"))?;
            let node = state.grad_tape.track_tensor(tensor).ok_or_else(|| reverse_error("cannot record the primal"))?;
            bind(state, reg, node, value);
            wrt.push(node);
        }
        state.grad_tape.set_wrt(wrt).ok_or_else(|| reverse_error("cannot seed the recorded primals"))
    })();
    if result.is_err() {
        discard_recording(state);
        return result;
    }
    state.scalar_recording = Some(ScalarRecording::Reverse { depth: state.call_stack.depth(), scope });
    state.grad_recording = true;
    Ok(())
}

/// Closes the recording scope and retains the tape for a later pullback.
///
/// Returns the handle the pullback passes back to reach this tape. Called by
/// `GradEnd`.
pub(crate) fn finish_recording(
    state: &mut InterpreterState, scope: u32, output_reg: Reg, destinations: usize,
) -> InterpreterResult<u32> {
    if state.scalar_recording != Some(ScalarRecording::Reverse { depth: state.call_stack.depth(), scope }) {
        return Err(reverse_error("expected the matching live reverse scope"));
    }
    let result = (|| {
        let value = state.get_reg(output_reg).try_as_f64().ok_or_else(|| reverse_error("expected a Float output"))?;
        if let Some(operation) = state.grad_unsupported { return Err(reverse_error(operation)); }
        if destinations != 0 && state.grad_tape.current_scope().is_none_or(|active| active.wrt.len() != destinations) {
            return Err(reverse_error("expected one gradient destination per recorded input"));
        }
        let output = state.grad_reg_nodes.get(&slot_of(state, output_reg))
            .filter(|(_, stamp)| *stamp == value.to_bits())
            .map(|(node, _)| *node);
        state.grad_tape.finish_scope(output).ok_or_else(|| reverse_error("cannot retain the recorded scope"))
    })();
    if result.is_ok() { clear_recording(state); } else { discard_recording(state); }
    result
}

/// Maps a float METHOD NAME to its tape operation — the name-keyed twin of
/// [`unary_float_tape_op`], for the receiver-method path.
///
/// T1235: `x * x` lowers to a `BinaryF` opcode and `float_arith.rs` records
/// it, so `grad(x*x)` is correct. `x.exp()` lowers to a `CallM` that
/// `method_dispatch` answers directly with `v.exp()`, reaching no opcode and
/// recording nothing — so the adjoint of a node that was never taped is zero,
/// and `grad(exp)` returned exactly 0.0 rather than a wrong number.
///
/// ONLY names whose semantics match a rule here. Deliberately absent:
///   `log`   takes a BASE argument in the intercept (`v.log(base)`) — binary,
///           not the natural log; `ln` is the unary one and maps to `Log`.
///   `log2`, `log10`, `tan`, `asin`, `acos`, `atan`, `cbrt`, `signum`,
///           `floor`, `ceil`, `round`, `trunc`, `fract`
///           have no VJP rule in `saved_for_unop`, and inventing one here
///           would put a wrong derivative where a missing one is at least
///           visible.
pub(crate) fn unary_float_tape_op_by_name(name: &str) -> Option<TapeOp> {
    Some(match name {
        "sqrt" => TapeOp::Sqrt,
        "exp" => TapeOp::Exp,
        "ln" => TapeOp::Log,
        "sin" => TapeOp::Sin,
        "cos" => TapeOp::Cos,
        "tan" => TapeOp::Tan,
        "abs" => TapeOp::Abs,
        // The FREE-FUNCTION half (T1235b). These four have no arm in
        // `method_dispatch.rs` at all — `x.tanh()` falls through the
        // method intercept into the stdlib body and is answered by
        // `calls.rs::try_dispatch_intrinsic_named`, which now tapes
        // through this same table. They were missing from the first
        // version because the table was built from what the METHOD
        // intercept handles, and these are exactly the names it does
        // not; the acceptance caught it — 57/6 unchanged, the same six
        // tanh tests.
        "tanh" => TapeOp::Tanh,
        "sinh" => TapeOp::Sinh,
        "cosh" => TapeOp::Cosh,
        "atanh" => TapeOp::Atanh,
        _ => return None,
    })
}

/// Maps a float unary sub-opcode (see `handlers::float_arith`) to its tape
/// operation, or `None` when no VJP rule covers it.
pub(crate) fn unary_float_tape_op(sub_op: u8) -> Option<TapeOp> {
    Some(match sub_op {
        0 => TapeOp::Neg,
        1 => TapeOp::Abs,
        2 => TapeOp::Sqrt,
        3 => TapeOp::Exp,
        4 => TapeOp::Log,
        5 => TapeOp::Sin,
        6 => TapeOp::Cos,
        7 => TapeOp::Tan,
        14 => TapeOp::Sinh,
        15 => TapeOp::Cosh,
        16 => TapeOp::Tanh,
        19 => TapeOp::Atanh,
        _ => return None,
    })
}

#[cfg(test)]
#[path = "../../tests/interpreter/argument_tape_boundary.rs"]
mod call_boundary_tests;

/// Identity and extent of the initialized slots borrowed by a Hessian callback.
#[derive(Clone, Copy, Debug)]
pub(crate) struct HessianInput {
    pub owner: usize,
    pub generation: u32,
    pub epoch: u16,
    pub data: usize,
    pub len: usize,
}

pub(crate) fn begin_hessian(
    state: &mut InterpreterState,
    input: HessianInput,
    coordinates: &[f64],
) -> InterpreterResult<u32> {
    if state.grad_guards.policy() != RecordingPolicy::Enabled {
        return Err(guard_error(
            "numerical differentiation is disabled in this recording scope",
        ));
    }
    if state.scalar_recording.is_some() || state.grad_tape.current_scope().is_some() {
        return Err(reverse_error(
            "nested numerical recording is unsupported for a vector Hessian",
        ));
    }
    let scope = state
        .grad_tape
        .begin_scope(GradMode::Reverse)
        .ok_or_else(|| reverse_error("Hessian scope limit exceeded"))?;
    let seeded = (|| {
        let mut ids = verum_common::List::with_capacity(coordinates.len());
        for &coordinate in coordinates {
            let tensor = scalar_node_value(coordinate)
                .ok_or_else(|| reverse_error("cannot allocate a Hessian coordinate"))?;
            let id = state
                .grad_tape
                .track_tensor(tensor)
                .ok_or_else(|| reverse_error(SCALAR_TAPE_STORAGE))?;
            state.hessian_dependencies.insert(id);
            ids.push(id);
        }
        state
            .grad_tape
            .set_wrt(ids.into())
            .ok_or_else(|| reverse_error("cannot seed the Hessian coordinates"))
    })();
    if let Err(error) = seeded {
        discard_recording(state);
        return Err(error);
    }
    state.scalar_recording = Some(ScalarRecording::Hessian {
        depth: state.call_stack.depth(),
        scope: scope.0,
    });
    state.hessian_input = Some(input);
    state.grad_reg_nodes.clear();
    state.grad_pending_return = None;
    state.grad_unsupported = None;
    state.grad_recording = true;
    Ok(scope.0)
}

pub(crate) fn bind_hessian_coordinate(
    state: &mut InterpreterState,
    dst: Reg,
    index: usize,
    value: f64,
) -> InterpreterResult<()> {
    let scope = state
        .grad_tape
        .current_scope()
        .ok_or_else(|| reverse_error("missing Hessian scope for coordinate"))?;
    let id = *scope
        .wrt
        .get(index)
        .ok_or_else(|| reverse_error("invalid Hessian coordinate index"))?;
    let captured = scope
        .tensors
        .get(&id)
        .and_then(|v| v.get_scalar_f64())
        .ok_or_else(|| reverse_error("missing Hessian coordinate value"))?;
    if captured.to_bits() != value.to_bits() {
        return Err(reverse_error(
            "the recorded Hessian input changed during its callback",
        ));
    }
    if state.grad_guards.policy() == RecordingPolicy::Enabled {
        bind(state, dst, id, value);
    }
    Ok(())
}

pub(crate) fn finish_hessian(
    state: &mut InterpreterState,
    scope: i64,
    output: Reg,
    direction: Option<&[f64]>,
) -> InterpreterResult<verum_common::List<f64>> {
    let token = u32::try_from(scope).map_err(|_| reverse_error("invalid Hessian scope handle"))?;
    if state.scalar_recording
        != Some(ScalarRecording::Hessian {
            depth: state.call_stack.depth(),
            scope: token,
        })
    {
        return Err(reverse_error("expected the matching live Hessian scope"));
    }
    let result = (|| {
        if let Some(reason) = state.grad_unsupported {
            return Err(reverse_error(reason));
        }
        let value = state
            .get_reg(output)
            .try_as_f64()
            .ok_or_else(|| reverse_error("expected a Float Hessian output"))?;
        if !value.is_finite() {
            return Err(reverse_error("expected a finite Hessian output"));
        }
        let output = state
            .grad_reg_nodes
            .get(&slot_of(state, output))
            .filter(|(_, stamp)| *stamp == value.to_bits())
            .map(|(id, _)| *id);
        let tape = state
            .grad_tape
            .current_scope()
            .filter(|s| s.id.0 == token)
            .ok_or_else(|| reverse_error("missing Hessian recording"))?;
        match direction {
            Some(d) => super::dense_hessian::differentiate(tape, output, Some(d)),
            None => super::dense_hessian::dense_hessian(tape, output),
        }
        .map_err(reverse_error)
    })();
    discard_recording(state);
    result
}

fn hessian_operand_depends(state: &InterpreterState, reg: Reg) -> bool {
    let Some(value) = state.get_reg(reg).try_as_f64() else {
        return false;
    };
    let Some(&(id, stamp)) = state.grad_reg_nodes.get(&slot_of(state, reg)) else {
        return false;
    };
    if stamp != value.to_bits() {
        return false;
    }
    let Some(scope) = state.grad_tape.current_scope() else {
        return false;
    };
    state.hessian_dependencies.contains(&id) && !scope.stopped.contains(&id)
}

pub(crate) fn require_hessian_scalar_rule(state: &mut InterpreterState, reg: Reg) {
    if state.hessian_input.is_some()
        && state.grad_guards.policy() == RecordingPolicy::Enabled
        && hessian_operand_depends(state, reg)
    {
        note_unsupported_cold(
            state,
            "no second-order rule for the reached scalar operation",
        );
    }
}

pub(crate) fn reject_hessian_store(state: &mut InterpreterState, reg: Reg) {
    if state.hessian_input.is_some()
        && state.grad_guards.policy() == RecordingPolicy::Enabled
        && hessian_operand_depends(state, reg)
    {
        note_unsupported_cold(
            state,
            "cannot carry a differentiated Float through this storage operation",
        );
    }
}

pub(crate) fn hessian_watermark(state: &InterpreterState) -> Option<u32> {
    match state.scalar_recording {
        Some(ScalarRecording::Hessian { scope, .. }) => Some(scope),
        _ => None,
    }
}

pub(crate) fn restore_hessian(state: &mut InterpreterState, watermark: Option<u32>) {
    if let Some(current) = hessian_watermark(state) {
        if Some(current) != watermark {
            discard_recording(state);
        }
    }
}
