//! A consuming array loop owns its unvisited suffix and the current element.
use super::{ActiveIteration, CodegenOptionExt, CodegenResult, IterationCursor, PatternBindingMode, ResultDemand, VbcCodegen};
use crate::codegen::value_uses::LocalUnwind;
use crate::instruction::{CompareOp, Instruction, LayoutProperty, Reg, UnaryIntOp};
use crate::types::TypeRef;
use verum_ast::{Expr, Pattern, PatternKind};

impl VbcCodegen {
    pub(super) fn begin_owned_array_iteration(
        &mut self, label: Option<&str>, pattern: &Pattern, iter: &Expr, array: &TypeRef, item: &TypeRef,
    ) -> CodegenResult<ActiveIteration> {
        let source = self.compile_expr(iter)?.or_internal("array loop source has no value")?;
        let received = self.receive_owned_place(iter, source, Some(array), ResultDemand::Used)?;
        self.ctx.enter_scope();
        let owner = self.iteration_owner("$for_array", received, array);
        if received != source { self.ctx.free_temp(source); }
        self.ctx.free_temp(received);
        let array_unwind = self.begin_initialized_unwind([owner].into_iter().collect());
        let cursor = self.ctx.alloc_temp();
        let index = self.ctx.alloc_temp();
        let element = self.ctx.alloc_temp();
        self.ctx.emit(Instruction::IterNew { dst: cursor, iterable: owner });
        self.ctx.emit(Instruction::LoadSmallI { dst: index, value: -1 });
        let control = self.ctx.enter_loop(label.map(str::to_owned), None);
        self.ctx.define_label(&control.continue_label);
        let available = self.ctx.alloc_temp();
        self.ctx.emit(Instruction::IterNext { dst: element, has_next: available, iter: cursor });
        self.ctx.emit_forward_jump(&control.break_label, |offset| Instruction::JmpNot { cond: available, offset });
        self.ctx.free_temp(available);
        self.ctx.emit(Instruction::UnaryI { op: UnaryIntOp::Inc, dst: index, src: index });

        // Packed numeric elements have no independent owner or vacant-slot encoding.
        // A boxed slot hands its value to this iteration before any user code runs.
        let retained = self.ctx.new_label("array_element_received");
        let packed = crate::type_layout::query_with(item, LayoutProperty::PackedArrayFormat, |id| self.type_by_id(id));
        if packed.is_none() {
            let format = self.ctx.alloc_temp();
            let zero = self.ctx.alloc_temp();
            self.ctx.emit(Instruction::TypeLayout { dst: format, type_ref: item.clone(),
                property: LayoutProperty::PackedArrayFormat });
            self.ctx.emit(Instruction::LoadSmallI { dst: zero, value: 0 });
            self.ctx.emit_forward_jump(&retained, |offset| Instruction::JmpCmp {
                op: CompareOp::Ne, a: format, b: zero, offset,
            });
            self.ctx.free_temp(zero);
            self.ctx.free_temp(format);
        }
        if packed.is_none_or(|format| format == 0) {
            let vacant = self.ctx.alloc_temp();
            self.ctx.emit(Instruction::LoadUnit { dst: vacant });
            self.ctx.emit(Instruction::SetE { arr: owner, idx: index, value: vacant });
            self.ctx.free_temp(vacant);
        }
        self.ctx.define_label(&retained);

        self.ctx.enter_scope();
        let item_unwind = self.bind_owned_iteration_item(pattern, element, item)?;
        Ok(ActiveIteration {
            control, element,
            cursor: IterationCursor::OwnedArray { cursor, index, array_unwind, item_unwind },
        })
    }

    pub(super) fn bind_owned_iteration_item(
        &mut self, pattern: &Pattern, element: Reg, item: &TypeRef,
    ) -> CodegenResult<Option<LocalUnwind>> {
        if matches!(pattern.kind, PatternKind::Ident { by_ref: false, subpattern: None, .. }) {
            self.bind_typed_pattern(pattern, element, item, None)?;
        } else {
            let current = self.iteration_owner("$for_item", element, item);
            self.compile_pattern_bind_mode(pattern, current, &PatternBindingMode::Observed, Some(item))?;
            self.bind_pattern_declaration(pattern, item, None);
            self.record_owned_pattern_fields(pattern, current, item, true, &verum_common::Map::new());
        }
        Ok(self.begin_local_unwind(0))
    }

    fn iteration_owner(&mut self, prefix: &str, value: Reg, declaration: &TypeRef) -> Reg {
        let name = self.ctx.new_label(prefix);
        let owner = self.ctx.define_var(&name, false);
        let discipline = self.value_resource_discipline(declaration);
        self.ctx.registers.value_uses.set_type(owner, declaration.clone(), discipline);
        self.ctx.emit_transferring_value(owner, value);
        owner
    }

    // A destructured binder borrows its current shell until an owning operand
    // transfers the declared component. Only the shell and real locals retire.
    pub(super) fn finish_iteration_owner_scope(&mut self, unwind: Option<LocalUnwind>) {
        let owners = self.scope_unwind_owners();
        let (_, defers) = self.ctx.exit_scope(false);
        for instruction in defers.into_iter().flatten() { self.ctx.emit(instruction); }
        for (reg, ty) in &owners { self.emit_local_drop(*reg, Some(ty)); }
        if let Some(region) = unwind { self.end_local_unwind(region, owners); }
    }
}
