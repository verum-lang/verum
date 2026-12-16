//! Declared element meaning, independent of the producer's physical storage.
use super::VbcCodegen;
use crate::encoding::encode_reg;
use crate::instruction::{Instruction, MemSubOpcode, Reg};
use crate::types::{TypeId, TypeKind, TypeRef};
use verum_common::{List, Maybe, Set};

impl VbcCodegen {
    /// A fixed byte literal has a packed backing. A call or a path with the
    /// same declared result can instead return a List-backed value.
    fn byte_literal_extent(ty: &TypeRef, expr: &verum_ast::Expr) -> Maybe<u64> {
        match (ty, &expr.kind) {
            (TypeRef::Array { element, length }, verum_ast::ExprKind::Array(_))
                if **element == TypeRef::Concrete(TypeId::U8) => Some(*length),
            _ => None,
        }
    }

    pub(super) fn compile_constant_value(
        &mut self,
        ty: &TypeRef,
        expr: &verum_ast::Expr,
    ) -> super::CodegenResult<Maybe<Reg>> {
        use verum_ast::{ArrayExpr, ExprKind};
        let Some(length) = Self::byte_literal_extent(ty, expr) else {
            return self.compile_expr(expr);
        };
        let count = Self::checked_packed_count(length, 1, expr.span)?;
        let ExprKind::Array(array) = &expr.kind else { unreachable!() };
        let actual = match array {
            ArrayExpr::List(items) => Some(items.len()),
            ArrayExpr::Repeat { count, .. } => self.checked_array_count(count, 1)?,
        };
        if actual != Some(count) {
            return Err(super::CodegenError::with_span(
                super::error::CodegenErrorKind::InvalidLiteral(
                    "byte array constant must match its declared extent".into(),
                ),
                expr.span,
            ));
        }
        let size = self.ctx.alloc_temp();
        self.ctx.emit(Instruction::LoadI { dst: size, value: count as i64 });
        let packed = crate::array_storage::PackedElement { width: 1, float: false };
        let result = self.emit_packed_array_alloc(packed, size, array)?;
        self.ctx.free_temp(size);
        Ok(Some(result))
    }

    /// Bind the projection to the same source initializer that established
    /// its storage. An unrelated declaration or an erased result is insufficient.
    pub(super) fn byte_constant_source(
        &self,
        name: &str,
    ) -> Maybe<(crate::module::FunctionId, usize)> {
        let binding = self.scoped_constant_binding(name, self.current_count_module_scope(), None, true)?;
        let (expr, _, _) = self.constant_initializers.get(&binding.id)?;
        let length = Self::byte_literal_extent(binding.return_type.as_ref()?, expr)?;
        Some((binding.id, usize::try_from(length).ok()?))
    }

    /// Packed locals, constants and field literals share one initializer.
    /// Evaluate the repeat seed exactly once, including for zero-length arrays.
    pub(super) fn emit_packed_array_alloc(
        &mut self,
        packed: crate::array_storage::PackedElement,
        count: Reg,
        literal: &verum_ast::ArrayExpr,
    ) -> super::CodegenResult<Reg> {
        use super::error::CodegenOptionExt;
        use crate::array_storage::ArrayResultFact;
        use verum_ast::ArrayExpr;

        let result = self.ctx.alloc_temp();
        match literal {
            ArrayExpr::Repeat { value, .. } => {
                // The extent is evaluated before the seed. Only an unexposed
                // temporary keeps its integer value across a call in the seed.
                let extent = self.ctx.array_result_facts.get(count);
                let seed = self.compile_expr(value)?.or_internal("packed array seed has no value")?;
                if let Some(fact @ ArrayResultFact::Integer(_)) = extent
                    && self.ctx.array_result_facts.get(count).is_none()
                    && !self.ctx.registers.is_local_register(count)
                    && !self.ctx.registers.is_referent_pinned(count)
                {
                    self.ctx.array_result_facts.record_selected_result(count, fact);
                }
                self.emit_packed_broadcast(result, count, seed, packed.format())?;
                self.ctx.free_temp(seed);
            }
            ArrayExpr::List(elements) => {
                self.emit_zeroed_packed_allocation(result, count, packed);
                // This fresh buffer is private to the initializer. Element
                // expressions can call arbitrary code, but cannot replace it.
                let storage = self.ctx.array_result_facts.get(result);
                let width = (packed.width != 1).then_some(packed.width as u8);
                for (position, element) in elements.iter().enumerate() {
                    let value = self.compile_expr(element)?.or_internal("packed array element has no value")?;
                    let index = self.ctx.alloc_temp();
                    self.ctx.emit(Instruction::LoadI { dst: index, value: position as i64 });
                    self.emit_packed_store(result, index, value, width);
                    self.ctx.free_temp(index);
                    self.ctx.free_temp(value);
                }
                if let Some(fact @ ArrayResultFact::Packed { .. }) = storage {
                    self.ctx.array_result_facts.record_selected_result(result, fact);
                }
            }
        }
        Ok(result)
    }

    pub(super) fn emit_zeroed_packed_allocation(
        &mut self,
        dst: Reg,
        count: Reg,
        packed: crate::array_storage::PackedElement,
    ) {
        let zero = self.ctx.alloc_temp();
        self.ctx.emit(Instruction::LoadI { dst: zero, value: 0 });
        let format = (packed.width != 1).then_some(packed.format());
        self.emit_packed_allocation(dst, count, zero, format);
        self.ctx.free_temp(zero);
    }

    /// Packed allocations put a typed element format before the initial value.
    pub(super) fn emit_packed_allocation(&mut self, dst: Reg, count: Reg, init: Reg, format: Maybe<u8>) {
        let mut operands = List::with_capacity(7).into();
        encode_reg(dst, &mut operands);
        encode_reg(count, &mut operands);
        let opcode = match format {
            Some(format) => { operands.push(format); MemSubOpcode::NewTypedArray }
            None => MemSubOpcode::NewByteArray,
        };
        encode_reg(init, &mut operands);
        self.ctx.emit(Instruction::MemExtended { sub_op: opcode.to_byte(), operands });
    }

    /// Packed stores put the optional element width after all three registers.
    pub(super) fn emit_packed_store(&mut self, array: Reg, index: Reg, value: Reg, width: Maybe<u8>) {
        let mut operands = List::with_capacity(7).into();
        for reg in [array, index, value] { encode_reg(reg, &mut operands); }
        let opcode = match width {
            Some(width) => { operands.push(width); MemSubOpcode::TypedArrayStore }
            None => MemSubOpcode::ByteArrayStore,
        };
        self.ctx.emit(Instruction::MemExtended { sub_op: opcode.to_byte(), operands });
    }

    /// NewTypedArray accepts integer bits. A float store encodes the scalar
    /// through its declared width, including binary32 rounding and signed zero.
    pub(super) fn emit_packed_broadcast(&mut self, dst: Reg, count: Reg, value: Reg, format: u8) -> super::CodegenResult<()> {
        if format & 0x80 == 0 {
            self.emit_packed_allocation(dst, count, value, (format != 1).then_some(format));
            return Ok(());
        }
        let index = self.ctx.alloc_temp();
        let more = self.ctx.alloc_temp();
        self.ctx.emit(Instruction::LoadI { dst: index, value: 0 });
        self.emit_packed_allocation(dst, count, index, Some(format));
        // The generated loop has no calls or external entries. Every path,
        // including the zero-length exit, retains the allocation just emitted.
        // It writes only the fresh payload and the two private loop registers.
        // Ordinary control flow continues to discard unproved storage facts.
        let mut invariant = std::mem::take(&mut self.ctx.array_result_facts);
        invariant.forget(index);
        invariant.forget(more);
        let next = self.ctx.new_label("broadcast_lane");
        let done = self.ctx.new_label("broadcast_end");
        self.ctx.define_label(&next);
        self.ctx.emit(Instruction::CmpI { dst: more, a: index, b: count, op: crate::instruction::CompareOp::Lt });
        self.ctx.emit_forward_jump(&done, |offset| Instruction::JmpNot { cond: more, offset });
        self.emit_packed_store(dst, index, value, Some(format & 0x7f));
        self.ctx.emit(Instruction::UnaryI { dst: index, src: index, op: crate::instruction::UnaryIntOp::Inc });
        self.ctx.emit_backward_jump(&next, |offset| Instruction::Jmp { offset })?;
        self.ctx.define_label(&done);
        self.ctx.array_result_facts = invariant;
        self.ctx.free_temp(more);
        self.ctx.free_temp(index);
        Ok(())
    }

    pub(super) fn emit_fixed_array_extent(
        &mut self, extent: crate::types::ArrayExtent, span: verum_ast::Span,
    ) -> super::CodegenResult<(Reg, Maybe<usize>)> {
        use crate::types::ArrayExtent;
        let count = self.ctx.alloc_temp();
        let known = match extent {
            ArrayExtent::Known(n) => {
                let n = Self::checked_packed_count(n, 1, span)?;
                self.ctx.emit(Instruction::LoadI { dst: count, value: n as i64 });
                Some(n)
            }
            ArrayExtent::Parameter(id) => {
                self.ctx.emit(Instruction::LoadT { dst: count, type_ref: TypeRef::Generic(id) });
                None
            }
        };
        Ok((count, known))
    }

    /// An array initializer owns its initialized elements in a fresh List. Once the exact
    /// length is established, scalar arrays get their packed representation;
    /// other elements move with the spine and keep their original ownership.
    pub(super) fn finish_fixed_array_elements(
        &mut self, list: Reg, element: &TypeRef, extent: crate::types::ArrayExtent,
        span: verum_ast::Span,
    ) -> super::CodegenResult<Reg> {
        use crate::instruction::{CompareOp, LayoutProperty};
        let (count, _) = self.emit_fixed_array_extent(extent, span)?;
        let length = self.ctx.alloc_temp();
        let matched = self.ctx.alloc_temp();
        self.ctx.emit(Instruction::Len { dst: length, arr: list, type_hint: 0 });
        self.ctx.emit(Instruction::CmpI { op: CompareOp::Eq, dst: matched, a: length, b: count });
        let checked = self.ctx.new_label("fixed_comprehension_length");
        self.ctx.emit_forward_jump(&checked, |offset| Instruction::JmpIf { cond: matched, offset });
        let message_id = self.intern_string("fixed array initializer produced an incorrect number of elements");
        self.ctx.emit(Instruction::Panic { message_id });
        self.ctx.define_label(&checked);
        self.ctx.free_temp(length);

        let result = self.ctx.alloc_temp();
        if element.is_generic() {
            let format = self.ctx.alloc_temp();
            let candidate = self.ctx.alloc_temp();
            self.ctx.emit(Instruction::TypeLayout {
                dst: format, type_ref: element.clone(), property: LayoutProperty::PackedArrayFormat,
            });
            let ready = self.ctx.new_label("fixed_comprehension_result");
            // The integer and floating-point encodings have different stores.
            for packed in [1u8, 2, 4, 8, 0x84, 0x88] {
                let next = self.ctx.new_label("next_array_format");
                self.ctx.emit(Instruction::LoadI { dst: candidate, value: i64::from(packed) });
                self.ctx.emit(Instruction::CmpI { op: CompareOp::Eq, dst: matched, a: format, b: candidate });
                self.ctx.emit_forward_jump(&next, |offset| Instruction::JmpNot { cond: matched, offset });
                self.pack_comprehension_elements(list, result, count, packed)?;
                self.ctx.emit_forward_jump(&ready, |offset| Instruction::Jmp { offset });
                self.ctx.define_label(&next);
            }
            self.ctx.emit(Instruction::Mov { dst: result, src: list });
            self.ctx.define_label(&ready);
            self.ctx.free_temp(candidate);
            self.ctx.free_temp(format);
        } else if let Some(packed) = crate::array_storage::PackedElement::for_declaration(
            element, |id| self.type_by_id(id),
        ) {
            self.pack_comprehension_elements(list, result, count, packed.format())?;
        } else {
            self.ctx.emit(Instruction::Mov { dst: result, src: list });
        }
        for reg in [matched, count, list] { self.ctx.free_temp(reg); }
        Ok(result)
    }

    /// Every element in this fresh spine is a scalar of the selected format.
    /// Moving its bits into the fixed buffer calls no user methods.
    fn pack_comprehension_elements(
        &mut self, list: Reg, result: Reg, count: Reg, format: u8,
    ) -> super::CodegenResult<()> {
        use crate::instruction::{CompareOp, UnaryIntOp};
        let index = self.ctx.alloc_temp();
        self.ctx.emit(Instruction::LoadI { dst: index, value: 0 });
        self.emit_packed_allocation(result, count, index, (format != 1).then_some(format));
        let next = self.ctx.new_label("pack_comprehension_element");
        let done = self.ctx.new_label("packed_comprehension");
        let more = self.ctx.alloc_temp();
        let value = self.ctx.alloc_temp();
        self.ctx.define_label(&next);
        self.ctx.emit(Instruction::CmpI { op: CompareOp::Lt, dst: more, a: index, b: count });
        self.ctx.emit_forward_jump(&done, |offset| Instruction::JmpNot { cond: more, offset });
        self.ctx.emit(Instruction::GetE { dst: value, arr: list, idx: index });
        self.emit_packed_store(result, index, value, (format != 1).then_some(format & 0x7f));
        self.ctx.emit(Instruction::UnaryI { op: UnaryIntOp::Inc, dst: index, src: index });
        self.ctx.emit_backward_jump(&next, |offset| Instruction::Jmp { offset })?;
        self.ctx.define_label(&done);
        self.ctx.emit(Instruction::DropRef { src: list });
        for reg in [value, more, index] { self.ctx.free_temp(reg); }
        Ok(())
    }

    /// Only canonical signed IDs, including exact declaration-owned aliases,
    /// authorize normalization. A same-spelled record or generic parameter does
    /// not become a signed scalar merely because its storage has that width.
    pub(super) fn array_element_signed_bits(&self, element: &TypeRef) -> Maybe<u8> {
        let mut current = element;
        let mut seen = Set::new();
        loop {
            let TypeRef::Concrete(id) = current else {
                return None;
            };
            match *id {
                TypeId::I8 => return Some(8),
                TypeId::I16 => return Some(16),
                TypeId::I32 => return Some(32),
                _ => {}
            }
            if !seen.insert(*id) {
                return None;
            }
            let descriptor = self.type_by_id(*id)?;
            if descriptor.kind != TypeKind::Alias {
                return None;
            }
            current = descriptor.alias_target.as_ref()?;
        }
    }

    /// Packed reads zero-extend. Normalize using semantic element authority;
    /// this is also idempotent for already signed boxed List elements.
    pub(super) fn emit_signed_array_element(&mut self, value: Reg, bits: Maybe<u8>) {
        let Some(bits) = bits else { return };
        self.ctx.emit(crate::intrinsics::expand::sign_extend_integer(value, bits));
    }
}

#[cfg(test)]
#[path = "../../tests/codegen/array_element_semantics.rs"]
mod tests;
