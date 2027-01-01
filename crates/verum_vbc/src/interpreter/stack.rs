//! Call stack management.
//!
//! The call stack tracks the execution context for nested function calls.
//! Each call creates a new [`CallFrame`] that stores:
//! - Function being executed
//! - Program counter (instruction offset)
//! - Register base offset
//! - Return information
//!
//! # Stack Limits
//!
//! The default stack limit is 1024 frames, which is sufficient for most
//! programs while preventing stack overflow attacks.

use super::error::{InterpreterError, InterpreterResult};
use crate::instruction::Reg;
use crate::module::FunctionId;
use crate::types::{TypeId, TypeRef};
use verum_common::Maybe;
use std::sync::Arc;

/// Exact small argument keys for both method and generic call sites.
/// The outer Option distinguishes an absent frame from an empty table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ConcreteArguments {
    Empty,
    One(TypeId),
    Two([TypeId; 2]),
}

impl ConcreteArguments {
    pub(super) fn from_witnesses(args: &[TypeRef]) -> Maybe<Self> {
        use TypeRef::Concrete;
        match args {
            [] => Some(Self::Empty),
            [Concrete(a)] => Some(Self::One(*a)),
            [Concrete(a), Concrete(b)] => Some(Self::Two([*a, *b])),
            _ => None,
        }
    }
}

/// One-off bindings stay owned by the frame. A plan can instead lend its
/// immutable arguments across calls, including recursive uses of that plan.
/// Neither representation borrows a live caller or a cache slot.
#[derive(Debug)]
pub enum WitnessTable {
    /// A resolved argument vector belonging to one invocation.
    Owned(Box<[TypeRef]>),
    /// Immutable arguments held independently of the producing frame.
    Shared(Arc<[TypeRef]>),
}

impl<const N: usize> From<[TypeRef; N]> for WitnessTable {
    fn from(args: [TypeRef; N]) -> Self {
        Self::Owned(verum_common::Heap::new(args))
    }
}

impl std::ops::Deref for WitnessTable {
    type Target = [TypeRef];

    fn deref(&self) -> &Self::Target {
        match self {
            Self::Owned(args) => args,
            Self::Shared(args) => args,
        }
    }
}

/// Default maximum call stack depth.
pub const DEFAULT_MAX_DEPTH: usize = 1024;

/// Single call frame on the stack.
///
/// Each frame represents a function invocation with its own:
/// - Instruction pointer (pc)
/// - Register window (base offset)
/// - Return destination
#[derive(Debug, Clone, Copy)]
pub struct CallFrame {
    /// Function being executed.
    pub function: FunctionId,

    /// Program counter (byte offset into bytecode).
    pub pc: u32,

    /// The actual caller/callee ABI was checked before this frame executed.
    pub(crate) parameter_convention_checked: bool,

    // The three padding bytes in the frame hold a monotone, lossy set of
    // receiver slots borrowed by method dispatch. A collision can only
    // disable retirement. Reassigning a register never clears this history.
    borrowed_receivers: [u8; 3],

    /// Exclusive operand limit while executing a length-prefixed instruction.
    pub(crate) operand_end: u32,

    /// Base offset in register file.
    pub reg_base: u32,

    /// Number of registers in this frame.
    pub reg_count: u16,

    /// Return address (caller's pc to resume at).
    pub return_pc: u32,

    /// Register to store return value in caller's frame.
    pub return_reg: Reg,

    /// Caller's register base (for storing return value).
    pub caller_base: u32,
}

impl CallFrame {
    /// Creates a new call frame.
    pub fn new(
        function: FunctionId,
        reg_base: u32,
        reg_count: u16,
        return_pc: u32,
        return_reg: Reg,
        caller_base: u32,
    ) -> Self {
        Self {
            function,
            pc: 0,
            parameter_convention_checked: false,
            borrowed_receivers: [0; 3],
            operand_end: u32::MAX,
            reg_base,
            reg_count,
            return_pc,
            return_reg,
            caller_base,
        }
    }

    #[inline]
    fn borrow_receiver(&mut self, register: Reg) {
        let bit = usize::from(register.0) % (8 * self.borrowed_receivers.len());
        self.borrowed_receivers[bit / 8] |= 1 << (bit % 8);
    }

    #[inline]
    pub(super) fn receiver_may_be_borrowed(&self, register: Reg) -> bool {
        let bit = usize::from(register.0) % (8 * self.borrowed_receivers.len());
        self.borrowed_receivers[bit / 8] & (1 << (bit % 8)) != 0
    }
}

/// Call stack for managing function invocations.
///
/// The call stack is a LIFO structure that tracks the execution context
/// for nested function calls. It provides:
/// - Push/pop for call/return
/// - Access to current and parent frames
/// - Stack depth limiting
#[derive(Debug)]
pub struct CallStack {
    /// Stack of call frames.
    frames: Vec<CallFrame>,

    /// Exact supplement for the entry frame. Terminal cleanup must
    /// distinguish different receivers even when the inline bits collide.
    /// Keep it off the copied frame and allocate only on an actual borrow.
    root_receivers: verum_common::List<u64>,

    /// Maximum allowed depth.
    max_depth: usize,

    /// Generic witnesses delivered by `CallG` call sites (#44-B), keyed
    /// by the DEPTH of the frame they belong to (`frames.len()` at push
    /// time). Kept out of `CallFrame` so the frame stays `Copy` — the
    /// overwhelming majority of frames carry no witnesses. `pop_frame`
    /// drops entries above the new depth, so lookups never see a stale
    /// table from a dead frame.
    generic_witnesses: verum_common::List<(usize, WitnessTable)>,
    /// Nursery scopes travel with this task's call frames across scheduler turns.
    nursery_scopes: verum_common::List<(usize, u64)>,
}

impl Default for CallStack {
    fn default() -> Self {
        Self::new()
    }
}

impl CallStack {
    /// Creates a new call stack with default maximum depth.
    pub fn new() -> Self {
        Self::with_max_depth(DEFAULT_MAX_DEPTH)
    }

    /// Creates a new call stack with the specified maximum depth.
    pub fn with_max_depth(max_depth: usize) -> Self {
        Self {
            frames: Vec::with_capacity(32),
            root_receivers: verum_common::List::new(),
            max_depth,
            generic_witnesses: verum_common::List::new(),
            nursery_scopes: Default::default(),
        }
    }

    #[inline]
    pub(super) fn can_push(&self) -> bool {
        self.frames.len() < self.max_depth
    }

    #[inline]
    pub(crate) fn can_push_frames(&self, count: usize) -> bool {
        count <= self.frame_room()
    }

    #[inline]
    pub(crate) fn frame_room(&self) -> usize {
        self.max_depth.saturating_sub(self.frames.len())
    }

    /// Pushes a new call frame.
    ///
    /// Returns the register base for the new frame.
    pub fn push_frame(
        &mut self,
        function: FunctionId,
        reg_count: u16,
        return_pc: u32,
        return_reg: Reg,
    ) -> InterpreterResult<u32> {
        if !self.can_push() {
            return Err(InterpreterError::StackOverflow {
                depth: self.frames.len(),
                max_depth: self.max_depth,
            });
        }

        // Calculate new base (after previous frame's registers)
        let (reg_base, caller_base) = if let Some(current) = self.frames.last() {
            (
                current.reg_base + current.reg_count as u32,
                current.reg_base,
            )
        } else {
            (0, 0)
        };

        let frame = CallFrame::new(
            function,
            reg_base,
            reg_count,
            return_pc,
            return_reg,
            caller_base,
        );

        self.frames.push(frame);
        Ok(reg_base)
    }

    /// Pops the current call frame.
    ///
    /// Returns the popped frame.
    pub fn pop_frame(&mut self) -> InterpreterResult<CallFrame> {
        let popped = self.frames.pop().ok_or(InterpreterError::StackUnderflow)?;
        if self.frames.is_empty() {
            self.root_receivers.clear();
        }
        // #44-B: drop witness tables owned by frames at or above the
        // popped depth (single choke point — every unwind path pops
        // through here).
        while self
            .generic_witnesses
            .last()
            .is_some_and(|(d, _)| *d > self.frames.len())
        {
            self.generic_witnesses.pop();
        }
        while self.nursery_scopes.last().is_some_and(|(depth, _)| *depth > self.frames.len()) {
            self.nursery_scopes.pop();
        }
        Ok(popped)
    }

    /// Stage a grant for an uninterrupted owner lifetime. A root must have
    /// issued the exact loan through dispatch first. A bucket hit alone is
    /// insufficient and no reservation may grow the root history. For a
    /// nested frame, reject new aliases with other preflighted registers.
    /// Holding this borrow locks the frame until commit. Dropping it records
    /// nothing. The caller must also discharge the root forwarding history.
    #[inline]
    pub(super) fn stage_owner_receiver(&mut self, register: Reg) -> Option<impl FnOnce() + '_> {
        let root = self.frames.len() == 1;
        if root && !self.current_receiver_may_be_borrowed(register) {
            return None;
        }
        let frame = self.frames.last_mut()?;
        let width = 8 * frame.borrowed_receivers.len();
        let slot = usize::from(register.0);
        if register.0 >= frame.reg_count
            || (!frame.receiver_may_be_borrowed(register)
                && (root || slot >= width || slot + width < usize::from(frame.reg_count)))
        {
            return None;
        }
        Some(move || frame.borrow_receiver(register))
    }

    /// Mark every grant, including a second grant in the same inline bucket.
    /// Neither a subsequent write nor the end of a loop revokes an alias.
    #[inline]
    pub(super) fn borrow_receiver(&mut self, register: Reg) -> InterpreterResult<()> {
        let root = self.frames.len() == 1;
        let frame = self.frames.last_mut().ok_or(InterpreterError::StackUnderflow)?;
        frame.borrow_receiver(register);
        // Tail calls may change the register count in either direction.
        // Keep even the first 24 slots exact across a later wider window.
        if root {
            let bit = usize::from(register.0);
            let word = bit / 64;
            if word >= self.root_receivers.len() {
                self.root_receivers.resize(word + 1, 0);
            }
            self.root_receivers[word] |= 1u64 << (bit % 64);
        }
        Ok(())
    }

    #[inline]
    pub(super) fn current_receiver_may_be_borrowed(&self, register: Reg) -> bool {
        self.receiver_may_be_borrowed_at(self.frames.len(), register)
    }

    /// A return value belongs to its caller. While the producer is still
    /// running, consult that frame's history, including the exact root bits.
    #[inline]
    pub(super) fn parent_receiver_may_be_borrowed(&self, register: Reg) -> bool {
        self.receiver_may_be_borrowed_at(self.frames.len().saturating_sub(1), register)
    }

    #[inline]
    fn receiver_may_be_borrowed_at(&self, depth: usize, register: Reg) -> bool {
        let Some(frame) = self.frames.get(depth.wrapping_sub(1)) else { return true };
        if register.0 >= frame.reg_count {
            return true;
        }
        if depth != 1 {
            return frame.receiver_may_be_borrowed(register);
        }
        let bit = usize::from(register.0);
        self.root_receivers.get(bit / 64).is_some_and(|word| word & (1u64 << (bit % 64)) != 0)
    }

    pub(crate) fn enter_nursery(&mut self, id: u64) {
        self.nursery_scopes.push((self.frames.len(), id));
    }

    pub(crate) fn current_nursery(&self) -> Option<u64> {
        self.nursery_scopes.last().map(|(_, id)| *id)
    }

    pub(crate) fn current_frame_nursery(&self) -> Option<u64> {
        self.nursery_scopes.last().filter(|(depth, _)| *depth == self.frames.len()).map(|(_, id)| *id)
    }

    pub(crate) fn exit_nursery(&mut self, id: u64) -> bool {
        if self.current_frame_nursery() != Some(id) {
            return false;
        }
        self.nursery_scopes.pop();
        true
    }

    /// Attach a `CallG`-delivered generic-witness table to the CURRENT
    /// (just-pushed) frame (#44-B). Consumed by `LoadT` on a
    /// `TypeRef::Generic` payload via [`Self::current_generic_witnesses`].
    pub fn set_generic_witnesses(&mut self, args: Box<[TypeRef]>) {
        self.attach_witnesses(WitnessTable::Owned(args));
    }

    pub(super) fn attach_witnesses(&mut self, args: WitnessTable) {
        self.generic_witnesses.push((self.frames.len(), args));
    }

    /// Remove evidence owned by the current frame before replacing its target.
    /// Witnesses on suspended parent frames retain their original owners.
    pub(crate) fn clear_current_generic_witnesses(&mut self) {
        while self.generic_witnesses.last().is_some_and(|(depth, _)| *depth == self.frames.len()) {
            self.generic_witnesses.pop();
        }
    }

    /// The generic-witness table of the CURRENT frame, if its call site
    /// delivered one via `CallG`.
    pub fn current_generic_witnesses(&self) -> Option<&[crate::types::TypeRef]> {
        self.current_witness_table().map(|table| &**table)
    }

    pub(super) fn current_witness_table(&self) -> Option<&WitnessTable> {
        self.generic_witnesses
            .last()
            .filter(|(d, _)| *d == self.frames.len())
            .map(|(_, table)| table)
    }

    /// Returns the current (topmost) frame.
    #[inline]
    pub fn current(&self) -> Option<&CallFrame> {
        self.frames.last()
    }

    /// Resolve the current frame's function name from the module's
    /// string table. Used by error-enrichment paths that turn bare
    /// `NullPointer` into `NullPointerAt { site, ... }` so developers
    /// can map a runtime fault back to the source function.
    pub fn current_function_name(&self, module: &crate::module::VbcModule) -> Option<String> {
        let frame = self.frames.last()?;
        let func = module.get_function(frame.function)?;
        module.get_string(func.name).map(|s| s.to_string())
    }

    /// Render the top-N frame function names (innermost first) — the
    /// typed-error counterpart of a native backtrace, used by
    /// error-enrichment paths so a Panic names its interpreter call
    /// chain (FATREF-DISPATCH-ROUTE-1 diagnosis pattern).
    pub fn frame_names(&self, module: &crate::module::VbcModule, max: usize) -> String {
        self.frames
            .iter()
            .rev()
            .take(max)
            .map(|f| {
                module
                    .get_function(f.function)
                    .and_then(|func| module.get_string(func.name))
                    .unwrap_or("?")
                    .to_string()
            })
            .collect::<Vec<_>>()
            .join(" <- ")
    }

    /// Returns a mutable reference to the current frame.
    #[inline]
    pub fn current_mut(&mut self) -> Option<&mut CallFrame> {
        self.frames.last_mut()
    }

    /// Returns the parent frame (one level up).
    #[inline]
    pub fn parent(&self) -> Option<&CallFrame> {
        if self.frames.len() >= 2 {
            self.frames.get(self.frames.len() - 2)
        } else {
            None
        }
    }

    /// Returns the frame at the specified depth (0 = bottom, len-1 = top).
    pub fn at(&self, depth: usize) -> Option<&CallFrame> {
        self.frames.get(depth)
    }

    pub(super) fn at_mut(&mut self, depth: usize) -> Option<&mut CallFrame> {
        self.frames.get_mut(depth)
    }

    /// Returns the current stack depth.
    #[inline]
    pub fn depth(&self) -> usize {
        self.frames.len()
    }

    /// Returns true if the stack is empty.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.frames.is_empty()
    }

    /// Clears all frames.
    pub fn clear(&mut self) {
        self.frames.clear();
        self.root_receivers.clear();
        self.generic_witnesses.clear();
        self.nursery_scopes.clear();
    }

    /// Returns an iterator over frames from bottom to top.
    pub fn iter(&self) -> impl Iterator<Item = &CallFrame> {
        self.frames.iter()
    }

    /// Returns an iterator over frames from top to bottom.
    pub fn iter_rev(&self) -> impl Iterator<Item = &CallFrame> {
        self.frames.iter().rev()
    }

    /// Generates a stack trace as a vector of (function_id, pc) pairs.
    pub fn stack_trace(&self) -> Vec<(FunctionId, u32)> {
        self.frames
            .iter()
            .rev()
            .map(|f| (f.function, f.pc))
            .collect()
    }

    /// Returns the current register base.
    #[inline]
    pub fn reg_base(&self) -> u32 {
        self.frames.last().map(|f| f.reg_base).unwrap_or(0)
    }

    /// Advances the program counter of the current frame.
    #[inline]
    pub fn advance_pc(&mut self, delta: u32) {
        if let Some(frame) = self.frames.last_mut() {
            frame.pc += delta;
        }
    }

    /// Sets the program counter of the current frame.
    #[inline]
    pub fn set_pc(&mut self, pc: u32) {
        if let Some(frame) = self.frames.last_mut() {
            frame.pc = pc;
        }
    }

    /// Gets the program counter of the current frame.
    #[inline]
    pub fn pc(&self) -> u32 {
        self.frames.last().map(|f| f.pc).unwrap_or(0)
    }
}

#[cfg(test)]
#[path = "../../tests/interpreter/receiver_history.rs"]
mod receiver_history;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_call_stack_creation() {
        let stack = CallStack::new();
        assert!(stack.is_empty());
        assert_eq!(stack.depth(), 0);
    }

    #[test]
    fn test_push_pop_frame() {
        let mut stack = CallStack::new();

        // Push first frame
        let base1 = stack.push_frame(FunctionId(0), 16, 0, Reg(0)).unwrap();
        assert_eq!(base1, 0);
        assert_eq!(stack.depth(), 1);
        assert!(!stack.is_empty());

        // Push second frame
        let base2 = stack.push_frame(FunctionId(1), 8, 10, Reg(5)).unwrap();
        assert_eq!(base2, 16);
        assert_eq!(stack.depth(), 2);

        // Check current frame
        let current = stack.current().unwrap();
        assert_eq!(current.function, FunctionId(1));
        assert_eq!(current.reg_base, 16);
        assert_eq!(current.reg_count, 8);

        // Pop frame
        let popped = stack.pop_frame().unwrap();
        assert_eq!(popped.function, FunctionId(1));
        assert_eq!(stack.depth(), 1);

        // Pop last frame
        let popped = stack.pop_frame().unwrap();
        assert_eq!(popped.function, FunctionId(0));
        assert!(stack.is_empty());
    }

    #[test]
    fn test_stack_overflow() {
        let mut stack = CallStack::with_max_depth(3);

        stack.push_frame(FunctionId(0), 4, 0, Reg(0)).unwrap();
        stack.push_frame(FunctionId(1), 4, 0, Reg(0)).unwrap();
        stack.push_frame(FunctionId(2), 4, 0, Reg(0)).unwrap();

        // Fourth push should fail
        let result = stack.push_frame(FunctionId(3), 4, 0, Reg(0));
        assert!(matches!(
            result,
            Err(InterpreterError::StackOverflow { .. })
        ));
    }

    #[test]
    fn test_stack_underflow() {
        let mut stack = CallStack::new();
        let result = stack.pop_frame();
        assert!(matches!(result, Err(InterpreterError::StackUnderflow)));
    }

    #[test]
    fn test_parent_frame() {
        let mut stack = CallStack::new();

        // No parent for first frame
        stack.push_frame(FunctionId(0), 16, 0, Reg(0)).unwrap();
        assert!(stack.parent().is_none());

        // Parent exists after second push
        stack.push_frame(FunctionId(1), 8, 10, Reg(5)).unwrap();
        let parent = stack.parent().unwrap();
        assert_eq!(parent.function, FunctionId(0));
    }

    #[test]
    fn test_stack_trace() {
        let mut stack = CallStack::new();

        stack.push_frame(FunctionId(0), 4, 0, Reg(0)).unwrap();
        stack.current_mut().unwrap().pc = 100;

        stack.push_frame(FunctionId(1), 4, 0, Reg(0)).unwrap();
        stack.current_mut().unwrap().pc = 200;

        stack.push_frame(FunctionId(2), 4, 0, Reg(0)).unwrap();
        stack.current_mut().unwrap().pc = 300;

        let trace = stack.stack_trace();
        assert_eq!(trace.len(), 3);
        assert_eq!(trace[0], (FunctionId(2), 300)); // Top
        assert_eq!(trace[1], (FunctionId(1), 200));
        assert_eq!(trace[2], (FunctionId(0), 100)); // Bottom
    }

    #[test]
    fn test_pc_operations() {
        let mut stack = CallStack::new();
        stack.push_frame(FunctionId(0), 16, 0, Reg(0)).unwrap();

        assert_eq!(stack.pc(), 0);

        stack.advance_pc(5);
        assert_eq!(stack.pc(), 5);

        stack.set_pc(100);
        assert_eq!(stack.pc(), 100);

        stack.advance_pc(10);
        assert_eq!(stack.pc(), 110);
    }

    #[test]
    fn test_frame_at() {
        let mut stack = CallStack::new();

        stack.push_frame(FunctionId(0), 4, 0, Reg(0)).unwrap();
        stack.push_frame(FunctionId(1), 4, 0, Reg(0)).unwrap();
        stack.push_frame(FunctionId(2), 4, 0, Reg(0)).unwrap();

        assert_eq!(stack.at(0).unwrap().function, FunctionId(0));
        assert_eq!(stack.at(1).unwrap().function, FunctionId(1));
        assert_eq!(stack.at(2).unwrap().function, FunctionId(2));
        assert!(stack.at(3).is_none());
    }

    #[test]
    fn test_clear() {
        let mut stack = CallStack::new();
        stack.push_frame(FunctionId(0), 4, 0, Reg(0)).unwrap();
        stack.push_frame(FunctionId(1), 4, 0, Reg(0)).unwrap();

        assert_eq!(stack.depth(), 2);

        stack.clear();
        assert!(stack.is_empty());
        assert_eq!(stack.depth(), 0);
    }

    #[test]
    fn test_iterators() {
        let mut stack = CallStack::new();

        for i in 0..5 {
            stack.push_frame(FunctionId(i), 4, 0, Reg(0)).unwrap();
        }

        // Forward iterator (bottom to top)
        let forward: Vec<_> = stack.iter().map(|f| f.function.0).collect();
        assert_eq!(forward, vec![0, 1, 2, 3, 4]);

        // Reverse iterator (top to bottom)
        let reverse: Vec<_> = stack.iter_rev().map(|f| f.function.0).collect();
        assert_eq!(reverse, vec![4, 3, 2, 1, 0]);
    }

    #[test]
    fn test_return_info() {
        let mut stack = CallStack::new();

        // Push caller
        stack.push_frame(FunctionId(0), 16, 0, Reg(0)).unwrap();
        stack.current_mut().unwrap().pc = 50; // Position in caller

        // Push callee with return info
        stack.push_frame(FunctionId(1), 8, 50, Reg(10)).unwrap();

        let callee = stack.current().unwrap();
        assert_eq!(callee.return_pc, 50);
        assert_eq!(callee.return_reg, Reg(10));
        assert_eq!(callee.caller_base, 0);
    }
}
