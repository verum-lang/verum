//! Direct placement for ordinary integer values. All ownership, borrow and
//! type decisions have already been made by the normal expression lowering.
//! Only compiler-private staging slots may disappear. Named slots, their
//! cleanup and every source-mapped instruction retain the normal lowering.

use super::{FunctionInfo, RegisterKind, ResultDemand, VbcCodegen};
use crate::instruction::{Instruction, Reg};
use crate::types::{TypeId, TypeRef};
use verum_ast::{Block, Expr, ExprKind};
use verum_common::Maybe;

const INT: TypeRef = TypeRef::Concrete(TypeId::INT);

impl VbcCodegen {
    /// A plain call reads its argument range into a different frame. Only
    /// already adjacent, immutable, by-value bindings are live throughout
    /// evaluation. Any emitted operand (including a borrow, copy, conversion
    /// or later mutation) keeps the existing snapshot/staging protocol.
    pub(super) fn direct_integer_arguments(
        &self,
        function: &FunctionInfo,
        arguments: &[Expr],
        values: &[Reg],
        start: usize,
    ) -> Maybe<Reg> {
        let first = *values.first()?;
        if self.config.source_map
            || start != self.ctx.instructions.len()
            || !function.has_source_body
            || function.foreign_declaration.is_some()
            || function.intrinsic_name.is_some()
            || function.parent_type_name.is_some()
            || function.takes_self_mut_ref
            || function.is_async
            || function.is_generator
            || !function.type_param_ids.is_empty()
            || function.param_count != arguments.len()
            || arguments.len() != values.len()
            || values.len() > usize::from(u8::MAX)
        {
            return None;
        }
        let parameters = self.ctx.semantic_fn_params.get(&function.id)?;
        for (i, (argument, &reg)) in arguments.iter().zip(values).enumerate() {
            let binding = self.ctx.lookup_var(Self::named_place_binding(argument)?)?;
            if first.0.checked_add(i as u16)? != reg.0
                || binding.reg != reg
                || !matches!(binding.kind, RegisterKind::Local | RegisterKind::Parameter)
                || binding.is_mutable
                || !binding.is_initialized
                || binding.declared_uninit
                || binding.is_cell
                || binding.pattern_alias.is_some()
                || self.ctx.is_raw_pointer(reg)
                || self.ctx.registers.is_referent_pinned(reg)
                || parameters.get(i)?.as_ref() != Some(&INT)
                || self.ctx.registers.value_uses.captured_declaration(binding) != Some(INT)
            {
                return None;
            }
        }
        Some(first)
    }

    fn integer_temporary(&self, reg: Reg) -> bool {
        !self.config.source_map
            && !self.ctx.is_raw_pointer(reg)
            && !self.ctx.registers.is_referent_pinned(reg)
            && self.ctx.registers.value_uses.fact(reg).is_none()
    }

    /// A declaration-free block cannot recycle a local holding this value.
    /// Binary arithmetic allocates its own temporary, as does the join of
    /// an if expression. Never extend an operand, alias or binding this way.
    pub(super) fn keeps_integer_result(
        &self,
        block: &Block,
        reg: Reg,
        demand: ResultDemand,
    ) -> bool {
        matches!(demand, ResultDemand::Branch(..) | ResultDemand::CallableReturn)
            && block.stmts.is_empty()
            && !self.ctx.has_pending_defers()
            && self.ctx.registers.scope_declaration_count() == 0
            && self.integer_temporary(reg)
            && self.ctx.declared_result_types.get(&block.span) == Some(&Some(INT))
            && block.expr.as_deref().is_some_and(|expr| {
                matches!(Self::normalized_place(expr).kind, ExprKind::If { .. })
                    || (matches!(Self::normalized_place(expr).kind, ExprKind::Binary { .. })
                        && matches!(self.ctx.instructions.last(), Some(Instruction::BinaryI { dst, .. }) if *dst == reg))
            })
    }

    /// At a branch join the destination was reserved before either arm.
    /// At a let it is the freshly allocated binding. In both cases only the
    /// immediately preceding producer can target it. A jump to the pending
    /// copy, a named source or an alias prevents forwarding. Neither opcode
    /// creates a source binding fact. Calls already clear array facts, while
    /// integer arithmetic invalidates the fact for its destination.
    pub(super) fn place_integer_result(&mut self, src: Reg, dst: Reg, call: bool) -> bool {
        let end = self.ctx.instructions.len();
        if !self.integer_temporary(src) || self.ctx.has_label_in_instruction_range(end, end) {
            return false;
        }
        let output = match self.ctx.instructions.last_mut() {
            Some(Instruction::Call { dst: out, args, .. })
                if call
                    && *out == src
                    && dst.0 >= args.start.0.saturating_add(u16::from(args.count)) =>
            {
                out
            }
            Some(Instruction::BinaryI { dst: out, a, b, .. })
                if !call && *out == src && dst != *a && dst != *b =>
            {
                out
            }
            _ => return false,
        };
        *output = dst;
        self.ctx.array_result_facts.forget(dst);
        self.ctx.free_temp(src);
        true
    }

    pub(super) fn assign_branch_result(&mut self, block: Maybe<&Block>, src: Reg, dst: Reg) {
        if block.is_some_and(|block| {
            block.stmts.is_empty()
                && self.ctx.declared_result_types.get(&block.span) == Some(&Some(INT))
                && block.expr.as_deref().is_some_and(|expr| {
                    matches!(Self::normalized_place(expr).kind, ExprKind::Binary { .. })
                })
        }) && self.place_integer_result(src, dst, false)
        {
            return;
        }
        self.ctx.emit(Instruction::Mov { dst, src });
    }
}
