use super::{
    ActiveIteration, CodegenError, CodegenErrorKind, CodegenOptionExt, CodegenResult,
    FactoryReceiver, Instruction, Reg,
    ResultDemand, VbcCodegen,
};
use crate::types::TypeRef;
use verum_ast::{ComprehensionClause, ComprehensionClauseKind, Expr, ExprKind, Ident, Span};
use verum_common::well_known_types::WellKnownType;
use verum_common::{List, Text};

enum ClauseExit {
    For(ActiveIteration),
    If(Text),
    Let(Option<crate::codegen::value_uses::LocalUnwind>),
}

impl VbcCodegen {
    fn record_comprehension_type<const N: usize>(
        &mut self,
        span: Span,
        collection: WellKnownType,
        arguments: [Option<TypeRef>; N],
    ) {
        // Resolve the declaration owning this literal carrier. A shadowing
        // user type called List, Map or Set cannot supply its identity.
        let ty = self.source_collection_id(collection).and_then(|base| {
            Some(TypeRef::Instantiated {
                base,
                args: arguments.into_iter().collect::<Option<_>>()?,
            })
        });
        self.ctx.declared_result_types.insert(span, ty);
    }

    fn comprehension_operand(&mut self, expr: &Expr) -> CodegenResult<(Reg, Option<TypeRef>)> {
        let start = self.ctx.instructions.len();
        let reg = self
            .compile_expr(expr)?
            .or_internal("comprehension operand has no value")?;
        let ty = self.copy_source_type(expr, reg, start, self.ctx.instructions.len());
        Ok((reg, ty))
    }

    /// Open each clause once in source order, emit the result, then close its
    /// surrounding scopes in reverse. Nesting uses the compiler's work list.
    fn emit_eager_clauses(
        &mut self,
        clauses: &[ComprehensionClause],
        append: impl FnOnce(&mut Self) -> CodegenResult<()>,
    ) -> CodegenResult<()> {
        let mut exits = List::with_capacity(clauses.len());
        for clause in clauses {
            let exit = match &clause.kind {
                ComprehensionClauseKind::For { pattern, iter } => {
                    ClauseExit::For(self.begin_iteration(None, pattern, iter)?)
                }
                ComprehensionClauseKind::If(condition) => {
                    let reg = self
                        .compile_expr(condition)?
                        .or_internal("comprehension filter has no value")?;
                    let after = self.ctx.new_label("comprehension_skip");
                    self.ctx
                        .emit_forward_jump(&after, |offset| Instruction::JmpNot {
                            cond: reg,
                            offset,
                        });
                    self.ctx.free_temp(reg);
                    ClauseExit::If(after.into())
                }
                ComprehensionClauseKind::Let { pattern, ty, value } => {
                    self.ctx.enter_scope();
                    self.compile_let(pattern, ty.as_ref(), Some(value), None)?;
                    ClauseExit::Let(self.begin_local_unwind(0))
                }
            };
            exits.push(exit);
        }
        append(self)?;
        for exit in exits.into_iter().rev() {
            match exit {
                ClauseExit::For(iteration) => self.finish_iteration(iteration)?,
                ClauseExit::If(after) => self.ctx.define_label(&after),
                ClauseExit::Let(unwind) => {
                    self.finish_value_scope(None, unwind, |_, _| {});
                }
            }
        }
        Ok(())
    }

    pub(super) fn compile_comprehension(
        &mut self,
        value: &Expr,
        clauses: &[ComprehensionClause],
        expected: Option<&TypeRef>,
        span: Span,
    ) -> CodegenResult<Option<Reg>> {
        let result = self.ctx.alloc_temp();
        self.ctx.emit(Instruction::NewList {
            dst: result,
            capacity_hint: 0,
        });
        let fixed = expected.and_then(TypeRef::fixed_array_parts);
        let element = expected.and_then(|ty| self.array_literal_element(ty));
        self.emit_eager_clauses(clauses, |cg| {
            let ty = cg.push_array_element(result, value, element)?;
            cg.record_comprehension_type(span, WellKnownType::List, [ty]);
            Ok(())
        })?;
        if let Some((ty, extent)) = fixed {
            let packed = self.finish_fixed_array_elements(result, ty, extent, span)?;
            self.ctx
                .declared_result_types
                .insert(span, expected.cloned());
            return Ok(Some(packed));
        }
        Ok(Some(result))
    }

    fn new_source_collection(&mut self, owner: &TypeRef, span: Span) -> CodegenResult<Reg> {
        let (factory, receiver) = self
            .declared_static_receiver_method(owner, "new", 0)?
            .ok_or_else(|| CodegenError::with_span(CodegenErrorKind::InvalidSourceSignature(
                "source collection has no declared constructor".into(),
            ), span))?;
        self.compile_static_call_on(
            &factory.clone(),
            &List::new(),
            &List::new(),
            Some(FactoryReceiver::ExplicitSelf(&receiver)),
        )?
        .or_internal("collection constructor has no result")
    }

    fn insert_source_entry(
        &mut self,
        binding: &str,
        items: &[&Expr],
        span: Span,
        checked_owner: Option<&TypeRef>,
    ) -> CodegenResult<()> {
        let args: List<_> = items.iter().map(|item| (*item).clone()).collect();
        if let Some(owner) = checked_owner
            && !matches!(
                self.declared_receiver_call(owner, "insert", args.as_slice(), &[], 0)?,
                Some(super::index_projection::DeclaredReceiverMethod::Function(..)
                    | super::index_projection::DeclaredReceiverMethod::Application(_))
            )
        {
            return Err(CodegenError::with_span(CodegenErrorKind::InvalidSourceSignature(
                "the declared map has no applicable insert method".into(),
            ), span));
        }
        let call = Expr::new(
            ExprKind::MethodCall {
                receiver: Box::new(Expr::ident(Ident::new(binding, span))),
                method: Ident::new("insert", span),
                type_args: List::new(),
                args,
            },
            span,
        );
        if let Some(discarded) = self.compile_expr_with_demand(&call, ResultDemand::Discarded)? {
            self.ctx.free_temp(discarded);
        }
        Ok(())
    }

    /// Install the checked unit after initialization. Empty means evidence
    /// is required but no map literal was certified by the checker.
    pub fn set_checked_map_literals(&mut self, sites: verum_common::Map<Span, verum_ast::Type>) {
        self.checked_map_literals = Some(sites);
    }

    /// Resolve in the final declaration pool. A source-level name, a reserved
    /// numeric ID or an inferred pair of payloads cannot establish the layout.
    pub(in crate::codegen) fn checked_map_owner(&self, span: Span) -> CodegenResult<TypeRef> {
        use verum_ast::ty::TypeKind;
        let invalid = || CodegenError::with_span(CodegenErrorKind::InvalidSourceSignature(
            "map literal requires a checked application of the declared Map<K, V>".into(),
        ), span);
        let witness = self.checked_map_literals.as_ref()
            .and_then(|sites| sites.get(&span))
            .filter(|site| site.span == span && !span.is_empty())
            .ok_or_else(invalid)?;
        let TypeKind::Generic { base, args } = &witness.kind else { return Err(invalid()) };
        let TypeKind::Path(path) = &base.kind else { return Err(invalid()) };
        let mut name = Text::new();
        for segment in &path.segments {
            let verum_ast::ty::PathSegment::Name(ident) = segment else { return Err(invalid()) };
            if !name.is_empty() {
                name.push('.');
            }
            name.push_str(ident.as_str());
        }
        let (module, leaf) = name.rsplit_once('.').ok_or_else(invalid)?;
        if WellKnownType::from_declaration(leaf, module) != Some(WellKnownType::Map)
            || args.len() != 2
            || !args.iter().all(|arg| matches!(arg, verum_ast::ty::GenericArg::Type(_)))
        {
            return Err(invalid());
        }
        let owner = self.ast_type_to_type_ref(witness)?;
        let TypeRef::Instantiated { base, args } = &owner else { return Err(invalid()) };
        let ty = self.type_by_id(*base).ok_or_else(invalid)?;
        let declaration = ty.source_declaration.as_ref().ok_or_else(invalid)?;
        if self.type_declaration_identity(ty).as_deref() != Some(name.as_str())
            || ty.kind != crate::types::TypeKind::Record
            || !matches!(declaration.body, verum_ast::TypeDeclBody::Record(_))
            || declaration.generics.len() != 2
            || args.len() != 2
        {
            return Err(invalid());
        }
        Ok(owner)
    }

    pub(super) fn compile_checked_map_literal(
        &mut self,
        entries: &List<(Expr, Expr)>,
        span: Span,
    ) -> CodegenResult<Option<Reg>> {
        let owner = self.checked_map_owner(span)?;
        let instance = self.new_source_collection(&owner, span)?;
        let binding = self.ctx.new_label("$collection");
        self.ctx.enter_scope();
        let slot = self.ctx.define_var(&binding, true);
        self.ctx.emit_transferring_value(slot, instance);
        self.ctx.free_temp(instance);
        self.publish_resolved_binding_type(&binding, &owner);
        let unwind = self.begin_initialized_unwind([slot].into_iter().collect());
        for (key, value) in entries {
            self.insert_source_entry(&binding, &[key, value], span, Some(&owner))?;
        }
        self.end_local_unwind(unwind, [(slot, owner.clone())].into_iter().collect());
        let result = self.ctx.alloc_temp();
        self.ctx.emit_transferring_value(result, slot);
        self.finish_value_scope(Some(slot), None, |_, _| {});
        self.ctx.declared_result_types.insert(span, Some(owner));
        Ok(Some(result))
    }

    /// A source collection owns its representation, including replacement and destruction.
    /// Its type arguments become available inside the clause bindings. Emit the constructor
    /// separately so it runs exactly once, even when every item is filtered out.
    fn collect_source_entries(
        &mut self,
        base: crate::types::TypeId,
        items: &[&Expr],
        clauses: &[ComprehensionClause],
        span: Span,
    ) -> CodegenResult<Option<Reg>> {
        let expected = self
            .ctx
            .expected_value_type
            .as_ref()
            .filter(|_| self.ctx.expected_value_span == Some(span))
            .and_then(|ty| self.expand_declared_alias(ty.clone()))
            .filter(|ty| ty.base_type_id() == Some(base));
        let init = self.ctx.new_label("collection_init");
        let fill = self.ctx.new_label("collection_fill");
        let done = self.ctx.new_label("collection_done");
        let binding = self.ctx.new_label("$collection");
        self.ctx.enter_scope();
        let slot = self.ctx.define_var(&binding, true);
        self.ctx
            .emit_forward_jump(&init, |offset| Instruction::Jmp { offset });
        self.ctx.define_label(&fill);
        let unwind = self.begin_initialized_unwind([slot].into_iter().collect());
        let mut selected = None;
        self.emit_eager_clauses(clauses, |cg| {
            let args = match &expected {
                Some(TypeRef::Instantiated { args, .. }) => args.clone(),
                _ => items
                    .iter()
                    .map(|item| cg.source_expression_declaration(item, None, 0))
                    .collect::<Option<_>>()
                    .or_internal("collection entry has no source type")?,
            };
            let owner = TypeRef::Instantiated { base, args };
            cg.publish_resolved_binding_type(&binding, &owner);
            cg.insert_source_entry(&binding, items, span, None)?;
            selected = Some(owner);
            Ok(())
        })?;
        let owner = selected.or_internal("missing collection entry declaration")?;
        self.end_local_unwind(unwind, [(slot, owner.clone())].into_iter().collect());
        self.ctx
            .emit_forward_jump(&done, |offset| Instruction::Jmp { offset });
        self.ctx.define_label(&init);
        let instance = self.new_source_collection(&owner, span)?;
        self.ctx.emit_transferring_value(slot, instance);
        self.ctx.free_temp(instance);
        self.ctx
            .emit_backward_jump(&fill, |offset| Instruction::Jmp { offset })?;
        self.ctx.define_label(&done);
        let result = self.ctx.alloc_temp();
        self.ctx.emit_transferring_value(result, slot);
        self.finish_value_scope(Some(slot), None, |_, _| {});
        self.ctx.declared_result_types.insert(span, Some(owner));
        Ok(Some(result))
    }

    pub(super) fn compile_map_comprehension(
        &mut self,
        key: &Expr,
        value: &Expr,
        clauses: &[ComprehensionClause],
        span: Span,
    ) -> CodegenResult<Option<Reg>> {
        if let Some(base) = self.source_collection_id(WellKnownType::Map) {
            return self.collect_source_entries(base, &[key, value], clauses, span);
        }
        let result = self.ctx.alloc_temp();
        self.ctx.emit(Instruction::NewMap {
            dst: result,
            capacity_hint: 0,
        });
        self.emit_eager_clauses(clauses, |cg| {
            let (key_value, key_ty) = cg.comprehension_operand(key)?;
            let key_slot = cg.ctx.alloc_temp();
            cg.emit_declared_value_store(key, key_value, key_ty.as_ref(), |src| {
                Instruction::Mov { dst: key_slot, src }
            })?;
            cg.ctx.free_temp(key_value);
            let (value_reg, value_ty) = cg.comprehension_operand(value)?;
            cg.emit_declared_value_store(value, value_reg, value_ty.as_ref(), |val| {
                Instruction::MapSet {
                    map: result,
                    key: key_slot,
                    val,
                }
            })?;
            cg.ctx.free_temp(value_reg);
            cg.ctx.free_temp(key_slot);
            cg.record_comprehension_type(span, WellKnownType::Map, [key_ty, value_ty]);
            Ok(())
        })?;
        Ok(Some(result))
    }

    pub(super) fn compile_set_comprehension(
        &mut self,
        value: &Expr,
        clauses: &[ComprehensionClause],
        span: Span,
    ) -> CodegenResult<Option<Reg>> {
        if let Some(base) = self.source_collection_id(WellKnownType::Set) {
            return self.collect_source_entries(base, &[value], clauses, span);
        }
        let result = self.ctx.alloc_temp();
        self.ctx.emit(Instruction::NewSet {
            dst: result,
            capacity_hint: 0,
        });
        self.emit_eager_clauses(clauses, |cg| {
            let (reg, ty) = cg.comprehension_operand(value)?;
            cg.emit_declared_value_store(value, reg, ty.as_ref(), |elem| Instruction::SetInsert {
                set: result,
                elem,
            })?;
            cg.ctx.free_temp(reg);
            cg.record_comprehension_type(span, WellKnownType::Set, [ty]);
            Ok(())
        })?;
        Ok(Some(result))
    }
}
