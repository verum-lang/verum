//! Statement compilation for VBC codegen.
//!
//! Transforms Verum AST statements into VBC instructions.

use super::error::CodegenOptionExt;
use super::{CodegenError, CodegenResult, ResultDemand, VbcCodegen};
use crate::instruction::{Instruction, Reg};

use verum_ast::{Stmt, StmtKind};

pub(super) struct InitializerContext<'a> {
    pub(super) returned: Option<&'a crate::types::TypeRef>,
    pub(super) argument: Option<&'a crate::types::TypeRef>,
}

#[derive(Clone, Copy)]
enum RecordFieldTransfer {
    Take(u32),
    Enter(u32),
    Leave,
}

impl VbcCodegen {
    /// Compiles a statement and returns the result register (if any).
    pub fn compile_stmt(&mut self, stmt: &Stmt) -> CodegenResult<Option<Reg>> {
        self.compile_stmt_with_demand(stmt, ResultDemand::Used, None)
    }

    pub(super) fn compile_stmt_with_demand(
        &mut self,
        stmt: &Stmt,
        demand: ResultDemand,
        binding_result: Option<InitializerContext<'_>>,
    ) -> CodegenResult<Option<Reg>> {
        // @cfg statement-level filtering
        // Skip statements with non-matching @cfg attributes for the target platform.
        // This prevents issues like:
        // - "return outside function" from returns in skipped @cfg blocks
        // - "undefined variable" from variables defined in @cfg blocks used outside
        // - Platform-specific code generating invalid bytecode
        if !self.should_compile_stmt(stmt) {
            self.ctx.stats.cfg_filtered_stmts += 1;
            return Ok(None);
        }

        self.ctx.stats.statements_compiled += 1;

        // Extract loop and branch hints from statement attributes
        let loop_hints = self.extract_loop_hints_from_attrs(&stmt.attributes);
        let branch_hint = self.extract_branch_hint_from_attrs(&stmt.attributes);

        match &stmt.kind {
            StmtKind::Let { pattern, ty, value } =>
                self.compile_let(pattern, ty.as_ref(), value.as_ref(), binding_result),

            StmtKind::LetElse {
                pattern,
                ty: _,
                value,
                else_block,
            } => self.compile_let_else(pattern, value, else_block),

            StmtKind::Expr { expr, has_semi } => {
                // Emit loop optimization hints before loop expressions
                if (loop_hints.unroll.is_some() || loop_hints.vectorize.is_some())
                    && matches!(
                        expr.kind,
                        verum_ast::ExprKind::While { .. }
                            | verum_ast::ExprKind::For { .. }
                            | verum_ast::ExprKind::Loop { .. }
                    )
                {
                    self.ctx.emit(Instruction::LoopHint { hints: loop_hints });
                }
                // Emit branch hints before if expressions
                if let Some(likely) = branch_hint
                    && matches!(expr.kind, verum_ast::ExprKind::If { .. })
                {
                    self.ctx.emit(Instruction::BranchHint { likely });
                }
                let expression_demand = if *has_semi {
                    demand.as_discarded()
                } else {
                    demand
                };
                let result = self.compile_expr_with_demand(expr, expression_demand)?;
                if *has_semi {
                    // Statement expression - discard result
                    if let Some(reg) = result {
                        self.ctx.free_temp(reg);
                    }
                    Ok(None)
                } else {
                    // Trailing expression - return result
                    Ok(result)
                }
            }

            StmtKind::Item(item) => {
                // Handle nested items:
                // - Functions are compiled separately (already registered in collect_declarations)
                //  They should NOT be compiled inline as it would reset the context.
                // - Other items (types, constants) can be compiled inline.
                match &item.kind {
                    verum_ast::ItemKind::Function(func) => {
                        // Check if this nested function captures variables
                        // from the enclosing scope. If so, compile it as a
                        // closure RIGHT HERE — while we're still inside the
                        // outer function's scope where captured variables
                        // are accessible.
                        let has_captures = if let verum_common::Maybe::Some(ref body) = func.body {
                            let param_names: Vec<String> = func
                                .params
                                .iter()
                                .filter_map(|p| {
                                    if let verum_ast::decl::FunctionParamKind::Regular {
                                        pattern,
                                        ..
                                    } = &p.kind
                                        && let verum_ast::PatternKind::Ident { name, .. } =
                                            &pattern.kind
                                    {
                                        return Some(name.name.to_string());
                                    }
                                    None
                                })
                                .collect();
                            // Wrap body in a block expression for analysis
                            let body_expr = match body {
                                verum_ast::FunctionBody::Block(blk) => verum_ast::Expr::new(
                                    verum_ast::ExprKind::Block(blk.clone()),
                                    func.span,
                                ),
                                verum_ast::FunctionBody::Expr(e) => e.clone(),
                            };
                            let free = self.analyze_free_variables(&body_expr, &param_names);
                            free.iter().any(|v| self.ctx.lookup_var(v).is_some())
                        } else {
                            false
                        };

                        if has_captures && let verum_common::Maybe::Some(ref body) = func.body {
                            {
                                // Build closure params from function params
                                let closure_params: verum_common::List<
                                    verum_ast::expr::ClosureParam,
                                > = func
                                    .params
                                    .iter()
                                    .filter_map(|p| {
                                        if let verum_ast::decl::FunctionParamKind::Regular {
                                            pattern,
                                            ty,
                                            ..
                                        } = &p.kind
                                        {
                                            Some(verum_ast::expr::ClosureParam {
                                                pattern: pattern.clone(),
                                                ty: verum_common::Maybe::Some(ty.clone()),
                                                span: p.span,
                                            })
                                        } else {
                                            None
                                        }
                                    })
                                    .collect();

                                let body_expr = match body {
                                    verum_ast::FunctionBody::Block(blk) => verum_ast::Expr::new(
                                        verum_ast::ExprKind::Block(blk.clone()),
                                        func.span,
                                    ),
                                    verum_ast::FunctionBody::Expr(e) => e.clone(),
                                };

                                let return_type: Option<&verum_ast::ty::Type> =
                                    match &func.return_type {
                                        verum_common::Maybe::Some(ty) => Some(ty),
                                        verum_common::Maybe::None => None,
                                    };

                                // Compile as closure with capture analysis
                                if let Some(closure_reg) = self.compile_closure(
                                    &closure_params,
                                    &body_expr,
                                    return_type,
                                    None,
                                    false,
                                    func.is_async,
                                )?
                                {
                                    let fn_name = func.name.name.to_string();
                                    let name_reg = self.ctx.define_var(&fn_name, false);
                                    self.ctx.emit(crate::instruction::Instruction::Mov {
                                        dst: name_reg,
                                        src: closure_reg,
                                    });
                                }
                            }
                        } else if func.body.is_some() {
                            // Non-capturing nested function: compile as
                            // standalone so the function is emitted at the
                            // module level and accessible by name.
                            //

                            // `compile_function` internally calls
                            // `begin_function`/`end_function`, which clear
                            // the current in_function / instructions /
                            // registers state. Without save/restore around
                            // the call, compiling a nested `fn` clobbers
                            // the outer function's context and the outer's
                            // remaining `return` statements end up emitted
                            // with `in_function == false` → codegen error
                            // "return statement outside of function".
                            //

                            // Mirror the save/restore pattern used by
                            // compile_closure (see expressions.rs:11687).
                            let saved_function = self.ctx.current_function.clone();
                            let saved_instructions = std::mem::take(&mut self.ctx.instructions);
                            let saved_registers = self.ctx.registers.snapshot();
                            let saved_in_function = self.ctx.in_function;
                            let saved_return_type = self.ctx.return_type.clone();
                            let saved_closure_ctx = self.ctx.save_closure_context();

                            // NESTED-LEXICAL-FIRST-1: mirror the collect
                            // walk's scope so compile_function resolves
                            // the `<parent>$<name>` mangled registration
                            // (bare parent segment — registration used
                            // the undotted fn name).
                            let parent_scope = self
                                .ctx
                                .current_function
                                .as_deref()
                                .map(|p| p.rsplit('.').next().unwrap_or(p).to_string());
                            if let Some(ref ps) = parent_scope {
                                self.nested_function_scope.push(ps.clone());
                            }
                            // A noncapturing local function is registered as a free
                            // declaration. Its type and value arguments start at
                            // its own first slot, including inside a generic impl.
                            let outer_types = std::mem::take(&mut self.ctx.generic_type_params);
                            let outer_values = std::mem::take(&mut self.ctx.const_generic_params);
                            let outer_order = std::mem::take(&mut self.ctx.generic_type_params_ordered);
                            let outer_ids = std::mem::take(&mut self.ctx.current_generic_param_ids);
                            let outer_receiver = self.ctx.current_impl_type_name.take();
                            let nested_result = self.compile_function(func, None);
                            self.ctx.current_impl_type_name = outer_receiver;
                            self.ctx.generic_type_params = outer_types;
                            self.ctx.const_generic_params = outer_values;
                            self.ctx.generic_type_params_ordered = outer_order;
                            self.ctx.current_generic_param_ids = outer_ids;
                            if parent_scope.is_some() {
                                self.nested_function_scope.pop();
                            }

                            // Restore parent function's compilation context.
                            self.ctx.current_function = saved_function;
                            self.ctx.instructions = saved_instructions;
                            self.ctx.registers.restore_reg(&saved_registers);
                            self.ctx.in_function = saved_in_function;
                            self.ctx.return_type = saved_return_type;
                            self.ctx.restore_closure_context(saved_closure_ctx);
                            nested_result?;
                        }
                        // Function is fully handled here — the post-hoc
                        // compile_nested_functions pass in mod.rs should
                        // NOT recompile it.
                    }
                    verum_ast::ItemKind::Impl(_) => {
                        // **Save/restore parent function compilation
                        // context across nested `implement` block.**
                        //
                        // An `implement Trait for Type { ... }` inside
                        // a function body compiles each method via
                        // `compile_function`, which calls
                        // `begin_function`/`end_function` and clears
                        // the outer function's `in_function` /
                        // `instructions` / `registers` state.
                        //
                        // Without save/restore, the outer function's
                        // subsequent `return ...;` statements emit
                        // with `in_function == false` → codegen error
                        // "return statement outside of function".
                        // Live repro: `core-tests/base/protocols/unit_test.vr`'s
                        // `test_eq_custom_type` /
                        // `test_eq_default_ne` /
                        // `test_eq_reflexivity` /
                        // `test_eq_symmetry` /
                        // `test_eq_transitivity` — every test that
                        // declares a `type` + `implement Eq for ...`
                        // inline.
                        //
                        // Mirrors the save/restore pattern used for
                        // nested Function items above (lines 189-204)
                        // and for closures (see expressions.rs).
                        let saved_function = self.ctx.current_function.clone();
                        let saved_instructions = std::mem::take(&mut self.ctx.instructions);
                        let saved_registers = self.ctx.registers.snapshot();
                        let saved_in_function = self.ctx.in_function;
                        let saved_return_type = self.ctx.return_type.clone();
                        let saved_closure_ctx = self.ctx.save_closure_context();

                        self.compile_item(item)?;

                        self.ctx.current_function = saved_function;
                        self.ctx.instructions = saved_instructions;
                        self.ctx.registers.restore_reg(&saved_registers);
                        self.ctx.in_function = saved_in_function;
                        self.ctx.return_type = saved_return_type;
                        self.ctx.restore_closure_context(saved_closure_ctx);
                    }
                    verum_ast::ItemKind::Static(_) => {
                        // FN-LOCAL-STATIC-ONCE-1 (task #16): a `static`
                        // declared in a fn body was already HOISTED at
                        // declaration-collection time to a module-level
                        // synthetic cell `<fn>$static$<name>` wired
                        // through the `__tls_init_*` / global-ctor
                        // machinery (see the `ItemKind::Static` arm in
                        // `collect_declarations`, mod.rs).  Nothing to
                        // emit inline — the initializer must NOT run
                        // here (that was the once-init defect: per-call
                        // re-initialization).  Body accesses resolve via
                        // the scope-first probe in
                        // `CodegenContext::is_thread_local`.
                    }
                    _ => {
                        self.compile_item(item)?;
                    }
                }
                Ok(None)
            }

            StmtKind::Defer(expr) => self.compile_defer(expr, false),

            StmtKind::Errdefer(expr) => self.compile_defer(expr, true),

            StmtKind::Provide {
                context,
                alias: _,
                value,
            } => self.compile_provide(context, value),

            StmtKind::ProvideScope {
                context,
                alias: _,
                value,
                block,
            } => self.compile_provide_scope(context, value, block, demand),

            StmtKind::Empty => {
                // No-op
                Ok(None)
            }
        }
    }

    /// Preserve named-place behavior. A new dereference copy additionally needs
    /// semantic value authority and unrestricted use from the exact declaration.
    pub(super) fn binds_a_copy_of_a_place(
        &self, init: &verum_ast::Expr, reg: Reg, ty: Option<&crate::types::TypeRef>,
    ) -> CodegenResult<bool> {
        use verum_ast::{ExprKind, UnOp};
        if self.is_produced_member_value(init, ty) || self.owns_detached_tuple_member(init, reg) {
            return Ok(false);
        }
        match &Self::normalized_place(init).kind {
            ExprKind::Path(_) => {
                let Some(name) = Self::named_place_binding(init) else { return Ok(false); };
                self.named_place_requires_copy(name, reg, ty, init.span)
            }
            ExprKind::Field { .. } | ExprKind::TupleIndex { .. } | ExprKind::Index { .. }
                | ExprKind::Unary { op: UnOp::Deref, .. } => {
                let Some(ty) = ty else { return Ok(false); };
                if matches!(ty, crate::types::TypeRef::Reference { .. }) { return Ok(false); }
                if self.ctx.is_raw_pointer(reg) { return Ok(false); }
                self.borrowed_value_needs_copy(ty, init.span)
            }
            _ => Ok(false),
        }
    }

    /// Explicit names and shorthand fields have the same ownership boundary.
    pub(super) fn named_place_requires_copy(
        &self, name: &str, reg: Reg, ty: Option<&crate::types::TypeRef>, span: verum_ast::Span,
    ) -> CodegenResult<bool> {
        if let Some(slot) = self.static_place_slot(name) {
            let declared = self.static_cell_type(slot).ok_or_else(|| CodegenError::with_span(
                super::error::CodegenErrorKind::InvalidSourceSignature(format!(
                    "copying static cell `{name}` requires its declared type"
                )), span,
            ))?;
            return self.borrowed_value_needs_copy(&declared, span);
        }
        if !self.copies_from_named_place(name, reg) { return Ok(false); }
        if self.ctx.lookup_var(name).is_some_and(|binding| binding.pattern_alias.is_some())
            && let Some(ty) = ty
            && matches!(self.value_resource_discipline(ty),
                verum_common::ResourceDiscipline::Affine | verum_common::ResourceDiscipline::Linear)
        {
            return Err(CodegenError::with_span(super::error::CodegenErrorKind::UnsupportedExpr(
                "a pattern binding cannot transfer an exclusive value still owned by the scrutinee".into()
            ), span));
        }
        Ok(true)
    }

    /// Both written dereferences and implicit value assignments preserve the
    /// pointee's declared duplication discipline.
    pub(super) fn borrowed_value_needs_copy(
        &self, ty: &crate::types::TypeRef, span: verum_ast::Span,
    ) -> CodegenResult<bool> {
        if matches!(ty, crate::types::TypeRef::Reference { .. }) {
            return Ok(false);
        }
        match self.value_resource_discipline(ty) {
            verum_common::ResourceDiscipline::Unrestricted => Ok(self.copy_type_is_value(ty)),
            verum_common::ResourceDiscipline::Affine | verum_common::ResourceDiscipline::Linear =>
                Err(CodegenError::with_span(super::error::CodegenErrorKind::UnsupportedExpr(
                    "dereference copy requires an unrestricted value; an exclusive borrowed owner cannot be copied or transferred".into(),
                ), span)),
            // The enclosing place still owns this value. A generic field may
            // become a reference, scalar, owned record or exclusive resource
            // in its caller. CloneTyped uses that witness and refuses a copy
            // when ownership cannot authorize one.
            verum_common::ResourceDiscipline::Unknown => Ok(true),
        }
    }

    /// The same question asked about a NAME rather than an expression —
    /// record shorthand (`Point { x, y }`) names its source without an
    /// expression node to inspect.
    fn copies_from_named_place(&self, name: &str, reg: Reg) -> bool {
        if self.ctx.lookup_var(name).is_none()
            || self.ctx.reference_bindings.contains(name)
            || self.ctx.is_raw_pointer(reg)
            || self.ctx.registers.value_uses.active.get(&reg).is_some_and(|fact|
                matches!(fact.declaration_type, Some(crate::types::TypeRef::Reference { .. })))
        {
            return false;
        }
        // Elide an operation only when the declaration's canonical storage
        // codec is immediate. Display/emission categories do not establish
        // immutable ownership: a Text place can own a mutable byte buffer.
        let declared = self.ctx.lookup_var(name)
            .and_then(|binding| self.ctx.registers.value_uses.captured_ownership_storage(binding))
            .and_then(|ty| self.expand_declared_alias(ty));
        !matches!(declared, Some(crate::types::TypeRef::Concrete(id))
            if id.builtin_value_storage() == Some(crate::types::BuiltinValueStorage::Immediate))
    }

    /// An owned tuple still needs a lexical owner after UNPACK. Transfer
    /// the named values to their bindings and leave skipped fields on the
    /// tuple for ordinary typed cleanup, including on an early return.
    fn owned_tuple_pattern(
        &mut self,
        pattern: &verum_ast::Pattern,
        value: &verum_ast::Expr,
        reg: Reg,
        declared: &crate::types::TypeRef,
    ) -> Option<(Reg, verum_common::List<RecordFieldTransfer>)> {
        use verum_ast::PatternKind;
        use verum_common::ResourceDiscipline;
        let PatternKind::Tuple(parts) = &pattern.kind else { return None };
        let expanded = self.expand_declared_alias(declared.clone())?;
        let crate::types::TypeRef::Tuple(fields) = &expanded else { return None };
        if fields.is_empty() {
            return None;
        }
        // A used match produces one owned value across its returning arms.
        // A named affine/linear tuple transfers ownership of its bound
        // elements in place while leaving skipped elements for lexical cleanup.
        // A borrowed tuple or an unrestricted local read cannot supply this obligation.
        let temporary = !self.ctx.registers.is_local_register(reg)
            && (self.owns_pattern_temporary(value, reg)
                || matches!(Self::normalized_place(value).kind, verum_ast::ExprKind::Match { .. }));
        let named = !temporary
            && matches!(
                self.value_resource_discipline(&expanded),
                ResourceDiscipline::Affine | ResourceDiscipline::Linear
            )
            && self.consumes_named_place(value, reg);
        if !temporary && !named {
            return None;
        }
        let layout = verum_ast::pattern::TuplePattern::new(parts).ok()?;
        let mut steps = verum_common::List::new();
        for (ordinal, part) in layout.fields(fields.len())? {
            match part.kind {
                PatternKind::Wildcard => {}
                PatternKind::Ident { by_ref: false, subpattern: None, .. } => {
                    if self.declaration_requires_drop(&fields[ordinal]) {
                        steps.push(RecordFieldTransfer::Take(u32::try_from(ordinal).ok()?));
                    }
                }
                _ => return None,
            }
        }
        let root = if temporary { self.own_pattern_subject(reg, &expanded) } else { reg };
        Some((root, steps))
    }

    /// A record pattern must read and detach the same physical slot, even
    /// when an unrelated constructor in scope has the record's name.
    pub(super) fn record_pattern_ordinal(
        &self, owner: &crate::types::TypeDescriptor, name: &str,
    ) -> Option<usize> {
        owner.fields.iter().position(|member|
            self.ctx.strings.get(member.name.0 as usize).is_some_and(|field| field == name))
    }

    /// A by-value call result has its own storage even when its fields are
    /// copyable, or a caller witness will decide whether a field may be copied.
    /// Do not infer ownership from a pattern annotation or the shape of a
    /// register. Require the producer's exact record and its lexical binders.
    fn owns_record_call(
        &self,
        pattern: &verum_ast::Pattern,
        value: &verum_ast::Expr,
        declaration: &crate::types::TypeRef,
        inferred: Option<&crate::types::TypeRef>,
    ) -> bool {
        use crate::types::TypeRef;
        use verum_ast::{ExprKind, PatternKind};
        let PatternKind::Record { path, fields, .. } = &pattern.kind else { return false };
        let mut result = Self::normalized_place(value);
        while let ExprKind::Block(block) | ExprKind::Unsafe(block) = &result.kind {
            let Some(tail) = block.expr.as_deref().filter(|_| block.stmts.is_empty()) else {
                return false;
            };
            result = Self::normalized_place(tail);
        }
        let (id, arity) = match declaration {
            TypeRef::Concrete(id) => (*id, 0),
            TypeRef::Instantiated { base, args } => (*base, args.len()),
            _ => return false,
        };
        if !matches!(result.kind, ExprKind::Call { .. } | ExprKind::MethodCall { .. })
            || inferred != Some(declaration)
            || !self.declared_type_in_scope(declaration)
            || self.nominal_type_id(&path.to_string()) != Some(id)
            || id.is_builtin() || id.is_semantic_type()
            || self.declared_runtime_carrier(id).is_some()
            || !self.can_extract_record_field(declaration)
        {
            return false;
        }
        let Some(owner) = self.type_by_id(id) else { return false };
        // Skipped fields stay with the subject. Their full declarations
        // matter just as much as the types of the extracted bindings.
        if owner.type_params.len() != arity || !(0..owner.fields.len()).all(|ordinal| {
            self.declared_field_at(declaration, ordinal).is_some_and(|ty| self.declared_type_in_scope(&ty))
        }) {
            return false;
        }
        let mut selected = verum_common::Set::new();
        fields.iter().all(|field| {
            selected.insert(field.name.as_str())
                && matches!(field.pattern.as_ref().map(|p| &p.kind),
                    None | Some(PatternKind::Wildcard | PatternKind::Ident { by_ref: false, subpattern: None, .. }))
        })
    }

    /// Compute the field paths before emitting mutations. Each frame borrows one
    /// record pattern in the AST, so nesting adds work to this list, not the stack.
    fn owned_record_pattern(
        &mut self,
        pattern: &verum_ast::Pattern,
        value: &verum_ast::Expr,
        reg: Reg,
        declaration: &crate::types::TypeRef,
        inferred: Option<&crate::types::TypeRef>,
    ) -> Option<(Reg, verum_common::List<RecordFieldTransfer>)> {
        use crate::types::{TypeKind, TypeRef};
        use verum_ast::PatternKind;
        use verum_common::{List, ResourceDiscipline};

        let PatternKind::Record { fields, .. } = &pattern.kind else { return None };
        let temporary = self.observation_owns_temporary(value, reg);
        let restricted = matches!(self.value_resource_discipline(declaration),
            ResourceDiscipline::Affine | ResourceDiscipline::Linear);
        if temporary {
            if !restricted && !self.owns_record_call(pattern, value, declaration, inferred) {
                return None;
            }
        } else if !restricted || !self.consumes_named_place(value, reg) {
            return None;
        }

        let record_layout = |ty: &TypeRef| {
            if matches!(ty, TypeRef::Reference { .. }) { return None }
            self.type_by_id(ty.base_type_id()?).filter(|owner|
                owner.kind == TypeKind::Record && owner.drop_fn.is_none() && !owner.is_transparent_wrapper)
        };
        let mut frames = List::new();
        frames.push((fields.iter(), declaration.clone(), record_layout(declaration)?));
        let mut steps = List::new();
        while let Some((fields, ty, owner)) = frames.last_mut() {
            let Some(field) = fields.next() else {
                frames.pop();
                if !frames.is_empty() {
                    // A borrowed or ignored subtree transfers no obligations.
                    if matches!(steps.last(), Some(RecordFieldTransfer::Enter(_))) {
                        steps.pop();
                    } else {
                        steps.push(RecordFieldTransfer::Leave);
                    }
                }
                continue;
            };
            let binding = field.pattern.as_ref().map(|pattern| &pattern.kind);
            if matches!(binding, Some(PatternKind::Wildcard | PatternKind::Ident { by_ref: true, subpattern: None, .. })) {
                continue;
            }
            let ordinal = self.record_pattern_ordinal(owner, field.name.as_str())?;
            let field_ty = self.declared_field_at(ty, ordinal)?;
            let slot = u32::try_from(ordinal).ok()?;
            match binding {
                Some(PatternKind::Record { fields: nested, .. }) => {
                    let layout = record_layout(&field_ty)?;
                    steps.push(RecordFieldTransfer::Enter(slot));
                    frames.push((nested.iter(), field_ty, layout));
                }
                Some(PatternKind::Ident { subpattern: None, .. }) | None => {
                    if self.declaration_requires_drop(&field_ty) {
                        steps.push(RecordFieldTransfer::Take(slot));
                    }
                }
                _ => return None,
            }
        }
        let root = if temporary { self.own_pattern_subject(reg, declaration) } else { reg };
        Some((root, steps))
    }

    /// Bindings already hold their values. Clear each transferred field in its
    /// own record, retaining the records that still own siblings or back borrows.
    fn retire_record_pattern_fields(&mut self, root: Reg, steps: &[RecordFieldTransfer]) {
        if steps.is_empty() { return }
        let retired = self.ctx.alloc_temp();
        self.ctx.emit(Instruction::LoadUnit { dst: retired });
        let mut parents = verum_common::List::new();
        let mut owner = root;
        for step in steps {
            match *step {
                RecordFieldTransfer::Take(field_idx) => {
                    self.ctx.emit(Instruction::SetF { obj: owner, field_idx, value: retired });
                }
                RecordFieldTransfer::Enter(field_idx) => {
                    let nested = self.ctx.alloc_temp();
                    self.ctx.emit(Instruction::GetF { dst: nested, obj: owner, field_idx });
                    parents.push(owner);
                    owner = nested;
                }
                RecordFieldTransfer::Leave => {
                    self.ctx.free_temp(owner);
                    owner = parents.pop().expect("paired record pattern projection");
                }
            }
        }
        self.ctx.free_temp(retired);
    }

    /// Project a declaration onto the names introduced by a binding pattern.
    /// Reference patterns have their own binding mode and cannot inherit the
    /// owned element's type. Missing declarations grant no ownership evidence.
    pub(super) fn bind_pattern_declaration(
        &mut self,
        pattern: &verum_ast::Pattern,
        ty: &crate::types::TypeRef,
        borrow: Option<(crate::types::Mutability, crate::types::CbgrTier)>,
    ) {
        use verum_ast::PatternKind;
        match (&pattern.kind, ty) {
            (PatternKind::Tuple(parts), _) => {
                let Some(arity) = self.positional_arity(ty) else { return; };
                let Ok(layout) = verum_ast::pattern::TuplePattern::new(parts) else { return; };
                let Some(fields) = layout.fields(arity) else { return; };
                for (ordinal, part) in fields {
                    if let Some(element) = self.positional_field(ty, ordinal) {
                        self.bind_pattern_declaration(part, &element, borrow);
                    }
                }
            }
            (PatternKind::Ident { name, by_ref: false, subpattern: None, .. }, _) => {
                if let Some(reg) = self.ctx.lookup_var(name.name.as_str()).map(|var| var.reg) {
                    let binding = if let Some((mutability, tier)) = borrow {
                        self.ctx.reference_bindings.insert(name.name.to_string());
                        crate::types::TypeRef::reference(ty.clone(), mutability, tier)
                    } else {
                        ty.clone()
                    };
                    let discipline = self.value_resource_discipline(&binding);
                    self.ctx.registers.value_uses.set_type(reg, binding, discipline);
                    if let Some(declared) = self.declaration_type_name(ty, 0) {
                        self.ctx.variable_type_names.insert(name.name.to_string(), declared);
                    }
                }
            }
            _ => {}
        }
    }

    pub(super) fn compile_let(
        &mut self,
        pattern: &verum_ast::Pattern,
        ty: Option<&verum_ast::Type>,
        value: Option<&verum_ast::Expr>,
        binding_result: Option<InitializerContext<'_>>,
    ) -> CodegenResult<Option<Reg>> {
        let first = self.ctx.registers.current_scope_names().len();
        let foreign_owner = value.and_then(|expr| self.foreign_record_reborrow_owner(expr));
        let result = self.compile_let_value(pattern, ty, value, binding_result)?;
        if let Some(owner) = foreign_owner
            && let verum_ast::PatternKind::Ident { name, by_ref: false, subpattern: None, .. } = &pattern.kind
            && let Some(local) = self.ctx.registers.lookup_mut(name.as_str())
            && !local.is_mutable
        {
            local.foreign_record_owner = Some(owner);
        }
        // A call or branching expression returns its result to this scope. A fresh
        // binding can pass its field on at function exit until user code observes it.
        if value.is_some_and(|value| match &Self::normalized_place(value).kind {
            verum_ast::ExprKind::Call { .. }
                | verum_ast::ExprKind::MethodCall { .. }
                | verum_ast::ExprKind::Match { .. }
                | verum_ast::ExprKind::If { .. }
                | verum_ast::ExprKind::Record { base: None, .. } => true,
            verum_ast::ExprKind::Tuple(elements) => !elements.is_empty(),
            _ => false,
        })
        {
            for index in first..self.ctx.registers.current_scope_names().len() {
                let name = &self.ctx.registers.current_scope_names()[index];
                if let Some(binding) = self.ctx.lookup_var(name)
                    && binding.pattern_alias.is_none() && !binding.is_mutable && !binding.conditional_owner
                    && self.ctx.registers.value_uses.captured_declaration(binding)
                        .is_some_and(|ty| self.can_extract_pattern_field(&ty))
                {
                    let name = name.clone();
                    self.ctx.registers.track_return_owner(&name);
                }
            }
        }
        // Check a refinement once the initialized pattern has bound its names.
        // Deferred initialization checks the predicate at the assignment.
        if let (Some(annotation), Some(_)) = (ty, value) {
            self.emit_let_refinement_asserts(pattern, annotation)?;
        }
        Ok(result)
    }

    fn compile_let_value(
        &mut self,
        pattern: &verum_ast::Pattern,
        ty: Option<&verum_ast::Type>,
        value: Option<&verum_ast::Expr>,
        binding_result: Option<InitializerContext<'_>>,
    ) -> CodegenResult<Option<Reg>> {
        // A consumer supplies context only. The producer has to establish
        // the entire declaration independently of the argument handoff.
        let inferred_result = binding_result.and_then(|context| {
            let value = Self::normalized_place(value?);
            if let Some(expected) = context.returned
                && let Some(declared) = self.source_call_declaration(value, Some(expected), 0)
            {
                return (declared == *expected).then_some(declared);
            }
            let expected = context.argument?;
            if matches!(expected, crate::types::TypeRef::Function { .. }) {
                let function = self.selected_function_value(value).ok()??;
                return self.function_value_signature(function, Some(expected)).filter(|ty| ty == expected);
            }
            let crate::types::TypeRef::Instantiated { base, .. } = expected else { return None };
            if self.type_by_id(*base)?.kind != crate::types::TypeKind::Sum
                || self.constructor_declaration(value, None, None, 0).is_some()
            {
                return None;
            }
            self.constructor_declaration(value, Some(expected), None, 0).filter(|declared| declared == expected)
        });
        // T1615: collect declaration-owned facts before lowering the initializer,
        // then attach them to the NEW binding. Initializers may compile closures
        // or shadow a same-named outer array; neither owns this declaration's ID.
        let element_name = ty.and_then(|ty| {
            use verum_ast::ty::TypeKind as TK;
            let mut ty = ty;
            while let TK::Reference { inner, .. }
                | TK::CheckedReference { inner, .. }
                | TK::UnsafeReference { inner, .. } = &ty.kind
            {
                ty = inner;
            }
            match &ty.kind {
                TK::Array { element, .. } | TK::Slice(element) =>
                    Some(Self::render_field_type_name(element, true)),
                _ => None,
            }
        }).or_else(|| {
            let verum_ast::expr::ExprKind::Field { expr: base, field } = &value?.kind else {
                return None;
            };
            let owner = Self::self_or_inferred_type_name(&self.ctx, base)
                .or_else(|| self.infer_expr_type_name(base))?;
            Self::element_type_name(self.field_type_name(&owner, field.name.as_str())?)
        }).or_else(|| {
            let source_type = self.extract_expr_type_name(value?)?;
            Self::element_type_name(&source_type)
        });

        // Packed record fields have a separate representation contract. A call's
        // declared array result is not storage evidence: the selected body can
        // return either a List or a packed allocation with the same signature.
        let inferred_layout = if ty.is_none() {
            value.and_then(|value| {
                if let verum_ast::expr::ExprKind::Field { expr: base, field } = &value.kind
                    && let Some(owner) = self.packed_field_receiver_type(base)
                    && let Some((1, is_float, crate::types::ArrayExtent::Known(count))) = self.field_array_spec(&owner, field.name.as_str())
                    && count > 0
                {
                    return Some((1, is_float, count as usize));
                }
                None
            })
        } else {
            None
        };
        // The annotation describes exactly this initializer, not awaits inside
        // its arguments or nested blocks. Parentheses preserve that authority.
        let saved_expected_span = self.ctx.expected_value_span.take();
        self.ctx.expected_value_span = value.filter(|_| ty.is_some() || inferred_result.is_some()).map(|value| {
            let mut value = value;
            while let verum_ast::ExprKind::Paren(inner) = &value.kind { value = inner; }
            value.span
        });
        // A local initializer and its binding are independent of an enclosing
        // match's scrutinee. Inheriting that hint could grant a payload's local
        // field reference the ownership type of the entire surrounding sum.
        let saved_scrutinee = self.ctx.match_scrutinee_type.take();
        let result = self.compile_let_inner(pattern, ty, value, inferred_result.as_ref());
        self.ctx.match_scrutinee_type = saved_scrutinee;
        self.ctx.expected_value_span = saved_expected_span;
        if result.is_ok()
            && let verum_ast::PatternKind::Ident { name, .. } = &pattern.kind
        {
            // Every initializer path publishes the same declared binding type.
            // Packed allocations return before the inner function's epilogue.
            if let Some(ty) = ty {
                self.publish_binding_type(name.name.as_str(), ty);
                if let Some(value) = value
                    && matches!(value.kind, verum_ast::ExprKind::Closure { .. })
                    && let Some(arity) = self.ctx.lookup_var(&name.name).and_then(|v| v.type_family_arity)
                    && let Some(literal) = self.local_family_literal(value, arity)
                    && let Some(binding) = self.ctx.lookup_var_mut(&name.name)
                {
                    binding.type_family_literal = Some(literal);
                }
            } else if let Some(declared) = &inferred_result {
                self.publish_resolved_binding_type(name.as_str(), declared);
            }
            if let Some(element) = element_name {
                self.ctx.set_array_element_type_name(&name.name, element);
            }
            // Both inferred and annotated bindings consume the actual local
            // producer. Call results stay neutral here: final module assembly
            // may still replace a same-ID body after this caller is emitted.
            let emitted_layout = self.ctx.lookup_var(&name.name)
                .and_then(|binding| self.ctx.array_result_facts.get(binding.reg))
                .and_then(|fact| match fact {
                    crate::array_storage::ArrayResultFact::Packed { width, float, count } =>
                        usize::try_from(count).ok().map(|count| (width, float, count)),
                    _ => None,
                });
            if let Some((stride, is_float, count)) = emitted_layout.or(inferred_layout) {
                if stride == 1 {
                    self.ctx.mark_byte_array_var(&name.name);
                } else {
                    self.ctx.mark_typed_array_var(&name.name, stride, is_float);
                }
                self.ctx.set_fixed_array_count(&name.name, count);
            }
        }
        result
    }

    fn compile_let_inner(
        &mut self,
        pattern: &verum_ast::Pattern,
        ty: Option<&verum_ast::Type>,
        value: Option<&verum_ast::Expr>,
        inferred_result: Option<&crate::types::TypeRef>,
    ) -> CodegenResult<Option<Reg>> {
        // An unannotated wildcard introduces no place. Propagate discard
        // demand to the actual producer, including the tail of an unsafe
        // block, so a returned owner is retired exactly as for a statement.
        if matches!(pattern.kind, verum_ast::PatternKind::Wildcard)
            && ty.is_none() && inferred_result.is_none()
            && let Some(expr) = value
        {
            if let Some(reg) = self.compile_expr_with_demand(expr, ResultDemand::Discarded)? {
                self.ctx.free_temp(reg);
            }
            return Ok(None);
        }

        // A LOCAL BINDING CAN HOLD A REFERENCE TOO (T1442).
        //
        // T1438 taught `.0` and `q.rep()` to dereference when their base
        // is a reference, and recorded that fact where PARAMETERS are
        // bound. A `let` is the same shape one binder over, and was not
        // recorded — measured on the binary carrying that fix:
        //
        //     via_param(&n) { p.0 }     42          (fixed)
        //     let r = &n;      r.0      6089728080  (this)
        //     let rr: &NT = &n; rr.0    6089728064  (this)
        //
        // TWO SIGNALS, and both are needed. An annotation gives a declared
        // type to match on, exactly as the parameter site does. A binding
        // with no annotation has none, so the INITIALISER has to be read —
        // and that is the common spelling.
        if let verum_ast::PatternKind::Ident { name, .. } = &pattern.kind {
            use verum_ast::expr::{ExprKind, UnOp};
            let annotated_ref = ty.is_some_and(|t| {
                matches!(
                    t.kind,
                    verum_ast::ty::TypeKind::Reference { .. }
                        | verum_ast::ty::TypeKind::CheckedReference { .. }
                        | verum_ast::ty::TypeKind::UnsafeReference { .. }
                        | verum_ast::ty::TypeKind::GenRef { .. }
                        | verum_ast::ty::TypeKind::Pointer { .. }
                )
            });
            // `Own`/`OwnMut` are deliberately NOT here: they move rather
            // than borrow, so the register holds the value and the
            // identity `Mov` is right for them.
            let init_is_ref = value.is_some_and(|v| {
                matches!(
                    v.kind,
                    ExprKind::Unary {
                        op: UnOp::Ref
                            | UnOp::RefMut
                            | UnOp::RefChecked
                            | UnOp::RefCheckedMut
                            | UnOp::RefUnsafe
                            | UnOp::RefUnsafeMut,
                        ..
                    }
                )
            });
            if annotated_ref || init_is_ref {
                self.ctx.reference_bound_vars.insert(name.to_string());
            } else {
                // A REBINDING MUST CLEAR THE MARK. `let r = &n;` then
                // `let r = n;` in the same function would otherwise leave
                // `r` reference-marked and make the second `r.0` emit a
                // Deref on a value — the exact defect, inverted.
                self.ctx.reference_bound_vars.remove(&name.to_string());
            }
        }
        if let verum_ast::PatternKind::Tuple(elems) = &pattern.kind
            && let Some(val) = value
            && let Some(elem_types) = self.infer_tuple_element_type_names(val, elems.len())
        {
            self.ctx.pending_let_tuple_types = Some(elem_types);
        }

        // Infer and track variable type for correct instruction selection
        // This must be done BEFORE compiling the expression to handle chained assignments
        if let Some(var_name) = self.extract_pattern_name(pattern) {
            use crate::codegen::context::VarTypeKind;
            use verum_ast::ty::TypeKind;

            // First, check the explicit type annotation (e.g., `let x: Byte = 255`).
            //
            // The VarTypeKind variants are narrower than the full
            // primitive set: only `Byte` (8-bit unsigned), `Int32`
            // (32-bit signed), and `UInt64` (64-bit unsigned) carry
            // distinct width-specific dispatch flavor; every other
            // integer width folds into the generic `Int` slot. The
            // explicit width arms below preserve those three flavors
            // across every alias spelling (canonical Verum / legacy
            // uppercase-short / Rust-style lowercase); the fallback
            // delegates to `type_kind_to_var_type` so unsigned-pointer-
            // width (`USize` / `UIntSize` / `Usize` / `usize`) routes
            // through `UInt64` semantics, signed-pointer-width
            // (`ISize` / `IntSize` / `Isize` / `isize`) through `Int`,
            // and the remaining widths (Int8..Int128 / UInt8..UInt128
            // not enumerated above, `Bool` / `Char` / `Text` / `Unit`)
            // through their canonical VarTypeKind slot.
            let annotation_type = ty.and_then(|t| match &t.kind {
                TypeKind::Path(path) => {
                    if let Some(ident) = path.as_ident() {
                        match ident.name.as_str() {
                            "Byte" | "UInt8" | "U8" | "u8" => Some(VarTypeKind::Byte),
                            "Int32" | "I32" | "i32" => Some(VarTypeKind::Int32),
                            // Every 64-bit unsigned width-tag, plus
                            // pointer-width unsigned aliases — they all
                            // dispatch as UInt64.
                            "UInt" | "UInt64" | "U64" | "u64"
                            | "USize" | "UIntSize" | "Usize" | "usize" => {
                                Some(VarTypeKind::UInt64)
                            }
                            _ => Some(self.type_kind_to_var_type(&t.kind)),
                        }
                    } else {
                        None
                    }
                }
                // Canonical primitive annotations (`Int`, `Float`, `Bool`,
                // `Char`, `Text`, `Unit`) parse to DEDICATED `TypeKind`
                // variants — NOT `TypeKind::Path` — so they previously fell
                // through to `_ => None`, silently dropping the declared type.
                // When the RHS inferred to a different kind, that inferred kind
                // won, e.g. `let a: Int = expect(7, 0)` recorded `a` as Float
                // (the generic `expect<T>` return infers Float) and then
                // mis-dispatched `a + 3` to float arithmetic — reinterpreting
                // the Int NaN-box bits as an f64 NaN, yielding garbage
                // (CONTROL-EXPECT-GENERIC-ARITH #30). Map the canonical
                // primitives explicitly so the declared annotation wins, as the
                // `let x: T = expr` contract documents.
                TypeKind::Int => Some(VarTypeKind::Int),
                TypeKind::Float => Some(VarTypeKind::Float),
                TypeKind::Bool => Some(VarTypeKind::Bool),
                TypeKind::Char => Some(VarTypeKind::Char),
                TypeKind::Text => Some(VarTypeKind::Text),
                TypeKind::Unit => Some(VarTypeKind::Unit),
                _ => None,
            });

            // Width-preserving `as TargetType` carve-out — when the RHS is a
            // `Cast` to a sized-integer alias (`Byte` / `Int32` / `UInt64` and
            // every aliased spelling), the cast's target type carries the
            // canonical width that downstream method-dispatch relies on.
            // `infer_expr_type_kind(Cast)` folds every integer-aliased target
            // to the generic `TypeKind::Int` (see
            // `primitive_path_ident_to_typekind`), which loses the Byte /
            // Int32 / UInt64 width and routes subsequent receiver-method
            // lookups through the Int handler — collapsing modulo-256
            // `wrapping_add`, overflow-at-u8::MAX `checked_add`, etc. to
            // i64 semantics. Preserve the width by inspecting the cast
            // target directly, mirroring the same alias arms as
            // `annotation_type` above.
            //
            // Architectural rule pinned: `let a = N as TargetType;` MUST
            // record `variable_type[a]` at TargetType's VarTypeKind width,
            // identical to `let a: TargetType = N as TargetType;`. The
            // unannotated/annotated forms are dispatch-equivalent at every
            // call site that consults `get_variable_type`. Regression-pinned
            // in `core-tests/base/primitives/regression_test.vr` §A.
            let cast_target_var_type: Option<VarTypeKind> = value.and_then(|expr| {
                use verum_ast::expr::ExprKind;
                let mut cur = expr;
                // Peel any Paren wrappers — `(N as Byte)` is parsed as
                // `Paren { Cast }` for the receiver-positional form;
                // unwrap so the Cast arm fires for both shapes.
                loop {
                    match &cur.kind {
                        ExprKind::Paren(inner) => cur = inner,
                        _ => break,
                    }
                }
                if let ExprKind::Cast { ty: cast_ty, .. } = &cur.kind {
                    if let TypeKind::Path(path) = &cast_ty.kind {
                        if let Some(ident) = path.as_ident() {
                            return match ident.name.as_str() {
                                "Byte" | "UInt8" | "U8" | "u8" => Some(VarTypeKind::Byte),
                                "Int32" | "I32" | "i32" => Some(VarTypeKind::Int32),
                                "UInt" | "UInt64" | "U64" | "u64"
                                | "USize" | "UIntSize" | "Usize" | "usize" => {
                                    Some(VarTypeKind::UInt64)
                                }
                                _ => None,
                            };
                        }
                    }
                }
                None
            });

            // Then try expression inference (generic fallback).
            let expr_type =
                value
                    .and_then(|expr| self.infer_expr_type_kind(expr))
                    .map(|type_kind| match type_kind {
                        TypeKind::Int => VarTypeKind::Int,
                        TypeKind::Float => VarTypeKind::Float,
                        TypeKind::Bool => VarTypeKind::Bool,
                        TypeKind::Char => VarTypeKind::Char,
                        TypeKind::Text => VarTypeKind::Text,
                        TypeKind::Unit => VarTypeKind::Unit,
                        _ => VarTypeKind::Unknown,
                    });

            // Annotation has highest priority (matches the documented
            // contract of `let x: T = expr` shadowing inferred type).
            // Cast-target carve-out runs SECOND so the inferred-but-typed
            // `let x = expr as T` retains T's width. Generic
            // `expr_type` fallback runs THIRD for non-cast inferences.
            let var_type = annotation_type
                .or(cast_target_var_type)
                .or(expr_type)
                .unwrap_or(VarTypeKind::Unknown);
            self.ctx.register_variable_type(&var_name, var_type);

            // Track type name for custom protocol dispatch (e.g., Eq, Ord).
            // Priority: explicit type annotation > expression inference.
            // For `let x: Maybe<Int> = Some(42)`, use `Maybe` not `Some`.
            let type_name_from_annotation = ty.and_then(|t| {
                use verum_ast::ty::{PathSegment, TypeKind};

                // Helper to extract type name from a path
                let extract_from_path = |path: &verum_ast::ty::Path| -> Option<String> {
                    if let Some(PathSegment::Name(ident)) = path.segments.first() {
                        let name = ident.name.to_string();
                        // Check if it looks like a type name (starts with uppercase)
                        if name.chars().next().is_some_and(|c| c.is_uppercase()) {
                            Some(name)
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                };

                match &t.kind {
                    // Simple path type: Point, Ordering
                    TypeKind::Path(path) => extract_from_path(path),
                    // T1687: later assignments need the same declared callback
                    // return (including error arguments) as the initializer.
                    TypeKind::Function { .. } => Some(Self::extract_type_name_from_ast(t)),
                    // Generic type: Maybe<Int>, Result<T, E>, List<T>
                    // Extract full type including generics for proper type tracking
                    TypeKind::Generic { base, args } => {
                        if let TypeKind::Path(path) = &base.kind {
                            if let Some(base_name) = extract_from_path(path) {
                                if args.is_empty() {
                                    Some(base_name)
                                } else {
                                    // Build full type string with generic arguments
                                    let arg_strs: Vec<String> = args
                                        .iter()
                                        .filter_map(|arg| match arg {
                                            verum_ast::ty::GenericArg::Type(ty) => {
                                                self.extract_type_name(ty)
                                            }
                                            // CONST-GENERIC-VALUE-CARRY-1:
                                            // `let a: StackAllocator<1024>`
                                            // must record the const arg so
                                            // receiver-driven witness
                                            // derivation can parse it back.
                                            verum_ast::ty::GenericArg::Const(expr) => {
                                                crate::codegen::VbcCodegen::render_const_generic_arg(expr)
                                            }
                                            _ => None,
                                        })
                                        .collect();
                                    if arg_strs.is_empty() {
                                        Some(base_name)
                                    } else {
                                        Some(format!("{}<{}>", base_name, arg_strs.join(", ")))
                                    }
                                }
                            } else {
                                None
                            }
                        } else {
                            None
                        }
                    }
                    // Reference type: &Ipv6Addr, &mut SomeType
                    // Extract the pointee type name so method calls auto-deref correctly
                    // Array / slice: record `[T; N]` and `[T]` so the
                    // ELEMENT type survives to the method-call site.
                    // Without this the annotation contributed nothing
                    // and `a[0].to_be_bytes()` on a `[UInt32; 8]` could
                    // not know its receiver was 32 bits — which is how
                    // SHA-256's `finalize`, whose state is exactly
                    // `[UInt32; 8]`, serialised its digest through the
                    // 64-bit method.
                    TypeKind::Reference { inner, .. }
                    | TypeKind::CheckedReference { inner, .. }
                    | TypeKind::UnsafeReference { inner, .. } => {
                        if let TypeKind::Path(path) = &inner.kind {
                            extract_from_path(path)
                        } else if let TypeKind::Generic { base, .. } = &inner.kind {
                            if let TypeKind::Path(path) = &base.kind {
                                extract_from_path(path)
                            } else {
                                None
                            }
                        } else {
                            None
                        }
                    }
                    _ => None,
                }
            });

            // Use annotation type name if available, otherwise infer from expression.
            //
            // SOUNDNESS (closes task #io-1 codegen leg): when the annotation
            // is absent, fall back through BOTH `extract_expr_type_name` AND
            // `infer_expr_type_name` — the latter handles a richer set of
            // expression shapes (in particular `Call(simple_path)` with
            // arity-aware lookup + variant-disambiguating fallback). Without
            // this `let s = sink();` left `variable_type_names["s"]` unset
            // when extract_expr_type_name couldn't resolve `sink` to its
            // return type (registration ordering / shadow class), and every
            // subsequent `s.write(buf)` emitted a BARE `write` CallM that
            // dispatched to whichever `.write` suffix won the runtime
            // bare-suffix scan (typically `sys.linux.syscall.write`).  With
            // both paths consulted, `let s = sink();` now records
            // `variable_type_names["s"] = "Sink"` reliably and the
            // method-call site emits the qualified `Sink.write` CallM.
            if let Some(type_name) = type_name_from_annotation {
                if std::env::var("VERUM_TRACE_LETTYPE").is_ok() {
                    eprintln!("[lettype] {var_name}: annotation -> {type_name:?}");
                }
                self.ctx
                    .variable_type_names
                    .insert(var_name.clone(), type_name);
            } else if let Some(expr) = value {
                let extracted = self.extract_expr_type_name(expr)
                    .or_else(|| self.infer_expr_type_name(expr));
                if std::env::var("VERUM_TRACE_LETTYPE").is_ok() {
                    eprintln!("[lettype] {var_name}: derived -> {extracted:?}");
                }
                if let Some(type_name) = extracted {
                    self.ctx
                        .variable_type_names
                        .insert(var_name.clone(), type_name);
                }
            }
        }

        // Materialize array literals here. Calls, paths and field accesses
        // keep the storage selected by their producer. A byte suffix can
        // establish a packed repeat even without an explicit annotation.
        let layout = match (self.declared_packed_array(ty)?, ty, value) {
            (None, None, Some(expr)) => self.detect_byte_array_from_repeat_value(expr)?
                .map(|count| (count, 1, false)),
            (layout, _, _) => layout,
        };
        if let (Some((count, width, float)), Some(expr)) = (layout, value)
            && let verum_ast::ExprKind::Array(literal) = &expr.kind
        {
            // Resolve the seed before introducing a shadowing binding.
            // Layout alone cannot distinguish Byte from Int8.
            let inferred = if ty.is_none() {
                self.declared_expression_result(expr, None, 0, 0)
            } else {
                None
            };
            let count_reg = self.ctx.alloc_temp();
            self.ctx.emit(Instruction::LoadI { dst: count_reg, value: count as i64 });
            let packed = crate::array_storage::PackedElement { width, float };
            let result = self.emit_packed_array_alloc(packed, count_reg, literal)?;
            self.ctx.free_temp(count_reg);
            self.compile_pattern_bind(pattern, result)?;
            if let verum_ast::PatternKind::Ident { name, .. } = &pattern.kind {
                if let Some(declared) = inferred {
                    self.publish_resolved_binding_type(name.as_str(), &declared);
                }
                if width == 1 {
                    self.ctx.mark_byte_array_var(&name.name);
                } else {
                    self.ctx.mark_typed_array_var(&name.name, width, float);
                }
                self.ctx.set_fixed_array_count(&name.name, count);
            }
            return Ok(None);
        }

        // Compile initializer if present.
        //

        // Variant-name disambiguation: push the let-binding's type
        // annotation as `current_return_type_name` for the duration of the
        // initializer compile so that bare variant constructors in the RHS
        // (e.g. `let x: Maybe<Int> = None;`) resolve to the annotation's
        // type — without this, `find_function_by_suffix(".None")` sees
        // multiple registered variants named `None` across stdlib
        // (`Maybe`, `core.net.tls`, `core.term.widget.block`,
        // `core.mesh.xds.types`, ...) and returns nondeterministically.
        // Pick the target base-type name for variant disambiguation. For a
        // `fn(...) -> T` annotation (a closure/function value literal is
        // about to be compiled), descend into the return type — the
        // function type itself has no useful "base" and the closure body
        // is what needs the hint. For everything else use the usual
        // `extract_base_type_name`.
        fn extract_let_variant_hint(
            this: &crate::codegen::VbcCodegen,
            ty: &verum_ast::ty::Type,
        ) -> Option<String> {
            use verum_ast::ty::TypeKind;
            match &ty.kind {
                // `fn(...) -> T` — descend into T. The closure body about to
                // be compiled is what needs the hint; "fn" itself has no
                // useful base for variant dispatch.
                TypeKind::Function { return_type, .. } => {
                    extract_let_variant_hint(this, return_type.as_ref())
                }
                // `Array<T>` / `List<T>` / similar single-arg wrappers —
                // descend into the element type so array / list literals
                // (`let xs: List<Maybe<Int>> = [None, Some(1)];`) see the
                // element's base name. Arrays and Lists themselves don't
                // have variant constructors users would write bare.
                TypeKind::Generic { base, args } if args.len() == 1 => {
                    // Single-arg wrappers: descend into the element type so
                    // collection literals (`let xs: List<Maybe<Int>> = [None, ...]`)
                    // see the ELEMENT's base name, not "List". Do NOT include
                    // `Maybe` here — `let x: Maybe<Int> = None` must yield
                    // "Maybe" so the `None` disambiguator lands on Maybe.None.
                    let is_container = match &base.kind {
                        TypeKind::Path(path) => path
                            .as_ident()
                            .map(|id| {
                                matches!(
                                    id.name.as_str(),
                                    "List"
                                        | "Array"
                                        | "Vec"
                                        | "Slice"
                                        | "Set"
                                        | "HashSet"
                                        | "Heap"
                                        | "Shared"
                                        | "Weak"
                                )
                            })
                            .unwrap_or(false),
                        _ => false,
                    };
                    if is_container && let verum_ast::ty::GenericArg::Type(inner) = &args[0] {
                        return extract_let_variant_hint(this, inner);
                    }
                    this.extract_base_type_name(ty)
                }
                _ => this.extract_base_type_name(ty),
            }
        }
        if let (Some(ty), Some(value)) = (ty, value) {
            self.set_closure_signature_hint(value, ty);
        }
        let saved_return_type = if let Some(ty) = ty {
            extract_let_variant_hint(self, ty)
                // T0701 (return-only method witnesses): annotations with
                // no BASE name (`let (l, r): (List<Int>, List<Int>) =
                // …partition(..)`) stashed nothing, so the CallM
                // sidecar's return-vs-annotation leg had no expected
                // type and the callee's return-only generic (`C` in
                // `-> (C, C)`) defaulted at runtime.  Fall back to the
                // full structural render — variant-disambig consumers
                // match variant/parent names and simply never match a
                // tuple spelling, so the wider stash is inert for them.
                .or_else(|| self.extract_type_name(ty))
                .map(|base| {
                    let saved = self.ctx.current_return_type_name.clone();
                    self.ctx.current_return_type_name = Some(base);
                    // T1228: the WHOLE annotation, alongside the unwrapped
                    // hint. `extract_let_variant_hint` above recurses into a
                    // container (`List<Int>` -> `Int`) because its consumer
                    // disambiguates a bare variant constructor. The T0622
                    // return-vs-annotation witness leg needs the opposite —
                    // `List<Int>` itself — or it binds the element to the
                    // collection's type parameter and leaves the callee's
                    // `LoadT{Generic}` unresolved.
                    self.ctx.current_return_type_full =
                        Some(Self::render_field_type_name(ty, true));
                    saved
                })
        } else {
            // An unannotated local initializer has no expected owner merely
            // because its enclosing function returns that type. This also
            // bounds nested blocks; typed arguments/fields push their own hint.
            Some(self.ctx.current_return_type_name.take())
        };

        // T0496 (annotation leg): derive the binding annotation's generic
        // witnesses once, through the same authority as the explicit
        // TypeExpr-receiver form, so `let m: Matrix<Complex<Float>> =
        // Matrix.zeros(2, 2)` carries [Complex<Float>] to the callee frame
        // and `T.zero()` in its body resolves instead of loading nil.
        let saved_annotation_witnesses = self.ctx.pending_annotation_witnesses.take();
        if let Some(ann) = ty
            && let Some(w) = self.type_expr_witness_args(ann)
            && let Some(base) = self.extract_base_type_name(ann)
        {
            self.ctx.pending_annotation_witnesses = Some((base, w));
        }

        // T0272: an `Int128`/`UInt128`-annotated binding whose initializer is a
        // *direct* integer literal (bare or negated) is boxed at full width, so
        // `let acc: Int128 = 1; … acc = acc * i …` keeps 128-bit precision.
        // Scoped to a direct literal initializer so it cannot leak into a
        // nested sub-expression's literal.
        let saved_i128_lit = self.ctx.pending_i128_literal_signed.take();
        if let (Some(ann), Some(v)) = (ty, value) {
            let ann_signed = match &ann.kind {
                verum_ast::ty::TypeKind::Path(p) => {
                    // Match the LAST path segment, not a single-segment bare ident
                    // (`as_ident()`). The full `verum_compiler` pipeline QUALIFIES
                    // the annotation (e.g. `core.base.primitives.Int128`), so the
                    // old bare-only match fired in the raw-AST e2e path but NEVER
                    // via `verum run` — the T0272 pipeline width-loss that made a
                    // `let a: Int128 = 4000000000; a*a` truncate through the CLI
                    // while passing the identical e2e test.
                    match p.last_segment_name() {
                        "Int128" | "i128" => Some(true),
                        "UInt128" | "u128" => Some(false),
                        _ => None,
                    }
                }
                _ => None,
            };
            let is_direct_int_literal = {
                use verum_ast::ExprKind;
                let is_int_lit = |e: &verum_ast::Expr| {
                    matches!(&e.kind, ExprKind::Literal(l)
                        if matches!(l.kind, verum_ast::LiteralKind::Int(_)))
                };
                match &v.kind {
                    ExprKind::Unary {
                        op: verum_ast::UnOp::Neg,
                        expr: inner,
                    } => is_int_lit(inner),
                    _ => is_int_lit(v),
                }
            };
            if let Some(signed) = ann_signed
                && is_direct_int_literal
            {
                self.ctx.pending_i128_literal_signed = Some(signed);
            }
        }

        let copy_start = self.ctx.instructions.len();
        let mut init_reg = if let Some(expr) = value {
            // Only the initializer is described by this annotation. A selected
            // callee projects it through its signature to its own operands.
            let expected = ty.filter(|_| Self::admits_value_context(expr))
                .and_then(|ty| self.source_type_in_current_scope(ty));
            self.compile_call_operand(expr, expected.as_ref().or(inferred_result))?
        } else {
            // No initializer - use unit
            let reg = self.ctx.alloc_temp();
            self.ctx.emit(Instruction::LoadUnit { dst: reg });
            Some(reg)
        };
        // Capture before destination shadowing or subsequent emissions.
        let glue_carrier = value.and_then(|expr| self.produced_glue_carrier(expr));
        let task_output = value.zip(init_reg)
            .and_then(|(expr, task)| self.spawned_task_output(expr, task, copy_start));
        let inferred_copy_type = value.zip(init_reg).and_then(|(expr, reg)|
            self.copy_source_type(expr, reg, copy_start, self.ctx.instructions.len()))
            .or_else(|| {
                // An unannotated literal binding has its language-default or
                // suffix-declared type. Publish that exact source fact before
                // later captures; contextual literals at other value boundaries
                // must not acquire a default from this binding-only rule.
                if ty.is_some() { return None; }
                let name = Self::literal_default_type_name(value?)?;
                self.semantic_type_in_current_scope(&name)
            });
        // Snapshot the source before shadowing it. An explicit value annotation
        // can select a scalar read, while an inferred local keeps the reference.
        let mut scalar_read = false;
        if let (Some(annotation), Some(expr), Some(reg)) = (ty, value, init_reg)
            && matches!(pattern.kind, verum_ast::PatternKind::Ident { by_ref: false, subpattern: None, .. })
            && matches!(inferred_copy_type, Some(crate::types::TypeRef::Reference { .. }))
            && let Some(target) = self.source_type_in_current_scope(annotation)
            && let Some(owned) = self.receive_scalar_storage(
                reg, inferred_copy_type.as_ref(), Some(&target), expr.span,
            )?
        {
            self.ctx.free_temp(reg);
            init_reg = Some(owned);
            scalar_read = true;
        }
        // Branch and block results acquire their declaration during lowering.
        // Read it before a destructured name can shadow one of their operands.
        let pattern_declaration = if matches!(pattern.kind, verum_ast::PatternKind::Tuple(_)
            | verum_ast::PatternKind::Record { .. } | verum_ast::PatternKind::Variant { .. }) {
            ty.and_then(|ty| self.source_type_in_current_scope(ty))
                .or_else(|| inferred_copy_type.clone())
                .or_else(|| value.and_then(|expr| self.source_expression_declaration(expr, None, 0)))
        } else {
            None
        };
        let open_list = if ty.is_none() && inferred_result.is_none() && inferred_copy_type.is_none() {
            value.zip(init_reg).and_then(|(expr, reg)| self.unbound_list_allocation(expr, reg, copy_start))
        } else {
            None
        };
        // Block locals and callable bodies establish result types during
        // compilation. Consume those facts after the initializer, rather
        // than retaining a pre-compilation guess or generic placeholder.
        if ty.is_none()
            && let verum_ast::PatternKind::Ident { name, .. } = &pattern.kind
            && let Some(expr) = value
        {
            let mut inner = expr;
            while let verum_ast::ExprKind::Paren(nested) = &inner.kind {
                inner = nested;
            }
            if matches!(inner.kind,
                verum_ast::ExprKind::Block(_)
                | verum_ast::ExprKind::Unsafe(_)
                | verum_ast::ExprKind::If { .. }
                | verum_ast::ExprKind::Match { .. }
            ) || self.callable_method_result_type(inner).is_some() {
                let result_type = self.extract_expr_type_name(expr)
                    .or_else(|| self.infer_expr_type_name(expr));
                if let Some(result_type) = result_type {
                    self.ctx.variable_type_names.insert(name.name.to_string(), result_type);
                } else {
                    self.ctx.variable_type_names.remove(name.name.as_str());
                }
            }
        }
        self.ctx.pending_annotation_witnesses = saved_annotation_witnesses;
        // Restore the i128-literal hint (compile_literal `.take()`s it when it
        // fires; this bounds it to the initializer either way).
        self.ctx.pending_i128_literal_signed = saved_i128_lit;
        if let Some(saved) = saved_return_type {
            self.ctx.current_return_type_name = saved;
            // Bounded to the initializer exactly like its sibling: a stale
            // full-annotation would bind a LATER call's return param to
            // this binding's type.
            if ty.is_some() {
                self.ctx.current_return_type_full = None;
            }
        }

        // Compare the initializer's declaration before the annotation
        // replaces the local's type. A shared borrow cannot grant write
        // access, even if the destination is never used.
        if let (Some(annotation), Some(expr), Some(crate::types::TypeRef::Reference {
            mutability: crate::types::Mutability::Immutable, ..
        })) = (ty, value, inferred_copy_type.as_ref())
        {
            use verum_ast::ty::TypeKind;
            let requires_write = match &annotation.kind {
                TypeKind::Reference { mutable, .. }
                | TypeKind::CheckedReference { mutable, .. }
                | TypeKind::UnsafeReference { mutable, .. } => *mutable,
                _ => matches!(
                    self.source_type_in_current_scope(annotation)
                        .and_then(|declared| self.body_declaration_type(&declared)),
                    Some(crate::types::TypeRef::Reference {
                        mutability: crate::types::Mutability::Mutable, ..
                    })
                ),
            };
            if requires_write {
                return Err(CodegenError::with_span(
                    super::error::CodegenErrorKind::InvalidSourceSignature(
                        "a mutable reference annotation requires a mutable source borrow".into(),
                    ),
                    expr.span,
                ));
            }
        }

        // MUT-LITERAL-OWNED (#17): a MUTABLE binding initialized from a plain
        // string literal must own its text. At AOT `LoadK "lit"` materialises
        // the SHARED RODATA `verum_text_const_*` global `{ptr,len,cap=0}` —
        // an immutable OBJECT; the first mutating method (`s.push_str(..)` →
        // `Text.grow`) stores `self.ptr/self.cap` into that rodata header →
        // EXC_BAD_ACCESS. The `cap == 0` "immutable literal" contract cannot
        // cover the header itself, so the ownership copy belongs HERE, at the
        // mutable-binding boundary. `Concat(lit, "")` is the tier-coherent
        // copy primitive: the interpreter still yields the same text value
        // (NaN-boxed copy semantics — zero behavior change), while the AOT
        // lowers to `verum_text_concat`, which allocates a fresh WRITABLE
        // flat heap text. Immutable bindings and direct literal uses keep the
        // zero-allocation static-literal fast path.
        if let (
            verum_ast::PatternKind::Ident { mutable: true, .. },
            Some(verum_ast::Expr {
                kind: verum_ast::ExprKind::Literal(lit),
                ..
            }),
            Some(lit_reg),
        ) = (&pattern.kind, value, init_reg)
            && matches!(lit.kind, verum_ast::LiteralKind::Text(_))
        {
            let empty_reg = self.ctx.alloc_temp();
            let empty_const = self.ctx.add_const_string("");
            self.ctx.emit(Instruction::LoadK {
                dst: empty_reg,
                const_id: empty_const.0,
            });
            let owned_reg = self.ctx.alloc_temp();
            self.ctx.emit(Instruction::Concat {
                dst: owned_reg,
                a: lit_reg,
                b: empty_reg,
            });
            self.ctx.free_temp(empty_reg);
            init_reg = Some(owned_reg);
        }

        // A `let` that binds a REFERENCE joins `reference_bindings`, the
        // set the deref lowering and the copy decision below both read.
        // Until now only PARAMETERS entered it, so a function's own
        // `let r = &row` was indistinguishable from a value binding.
        if let verum_ast::PatternKind::Ident { name, .. } = &pattern.kind {
            let declared_ref = ty.is_some_and(|t| {
                matches!(
                    t.kind,
                    verum_ast::ty::TypeKind::Reference { .. }
                        | verum_ast::ty::TypeKind::CheckedReference { .. }
                        | verum_ast::ty::TypeKind::UnsafeReference { .. }
                        | verum_ast::ty::TypeKind::GenRef { .. }
                )
            });
            let initialized_from_ref = value.is_some_and(|v| match &v.kind {
                verum_ast::ExprKind::Unary {
                    op:
                        verum_ast::UnOp::Ref
                        | verum_ast::UnOp::RefMut
                        | verum_ast::UnOp::RefChecked
                        | verum_ast::UnOp::RefCheckedMut,
                    ..
                } => true,
                // `let s = r` propagates r's reference-ness to s.
                verum_ast::ExprKind::Path(path) => matches!(
                    path.segments.as_slice(),
                    [verum_ast::ty::PathSegment::Name(id)]
                        if self.ctx.reference_bindings.contains(id.name.as_str())
                ),
                _ => false,
            });
            if scalar_read {
                self.ctx.reference_bindings.remove(name.name.as_str());
                self.ctx.reference_bound_vars.remove(name.name.as_str());
            } else if declared_ref || initialized_from_ref {
                self.ctx.reference_bindings.insert(name.name.to_string());
            }
        }

        // Bind pattern.
        //
        // VALUE SEMANTICS AT THE BINDING (T0832).  `let b = a` must give
        // `b` its own record, not a second name for `a`'s. Records are
        // heap objects, so the register holds a pointer and a bare `Mov`
        // aliases them: measured, `let mut a = z; let b = z; a.c0 = 11`
        // reported `a=11 b=11`, and the same sharing reached
        // `Mat3 { r0: z, r1: z, r2: z }`, where one write landed in all
        // three rows — and, on glibc, corrupted the heap.
        //
        // The distinction that decides it is PLACE vs VALUE. Binding
        // from a place — a variable, a field of one, an element —
        // duplicates something that keeps existing under its own name,
        // so it copies. Binding from a temporary (a literal, a call
        // result, an arithmetic expression) takes sole ownership of a
        // value nobody else can name, so a copy would be pure cost.
        //
        // The source declaration determines owned components, shared handles
        // and borrowed fields. A runtime pointer alone cannot establish which
        // of them must survive destruction of the original value.
        let source_value_fact = init_reg.and_then(|reg| self.ctx.registers.value_uses.fact(reg));
        if let Some(reg) = init_reg {
            // The destination is established before invalidating the source.
            // Runtime source clearing makes lexical cleanup path-sensitive:
            // a branch that does not execute this move keeps its obligation.
            let transfer = matches!(pattern.kind, verum_ast::PatternKind::Ident {
                subpattern: None,
                by_ref: false,
                ..
            }) && value.is_some_and(|expr| self.consumes_named_place(expr, reg));
            let aggregate = value.zip(pattern_declaration.as_ref()).and_then(|(expr, declaration)| {
                let matches_tuple_declaration = inferred_copy_type.as_ref().is_some_and(|inferred| {
                    inferred == declaration
                        || self
                            .expand_declared_alias(inferred.clone())
                            .zip(self.expand_declared_alias(declaration.clone()))
                            .is_some_and(|(lhs, rhs)| lhs == rhs)
                });
                if matches_tuple_declaration
                    && let Some(tuple) = self.owned_tuple_pattern(pattern, expr, reg, declaration)
                {
                    return Some(tuple);
                }
                self.owned_record_pattern(pattern, expr, reg, declaration, inferred_copy_type.as_ref())
            });
            let generic = value.and_then(|expr| self.generic_named_place(expr, reg));
            let bound = if let Some((owner, _)) = &aggregate {
                *owner
            } else if let Some(ty) = generic {
                self.emit_generic_value_handoff(reg, ty, true)
            } else { match value {
                Some(expr) if !scalar_read && !transfer && self.binds_a_copy_of_a_place(expr, reg, inferred_copy_type.as_ref())? => {
                    self.copy_place_storage(reg, inferred_copy_type.as_ref(), Self::named_place_binding(expr), expr.span)?
                }
                _ => reg,
            }};
            let previous_irrefutable_let = self.binding_irrefutable_let;
            self.binding_irrefutable_let = matches!(pattern.kind, verum_ast::PatternKind::Ident { .. });
            let bind_result = if let Some(declaration) = &pattern_declaration {
                self.bind_typed_pattern(pattern, bound, declaration, None)
            } else if ty.is_none() && bound == reg && !transfer
                && self.ctx.instructions.len() == copy_start + 1
                && matches!(self.ctx.instructions.last(), Some(Instruction::Call { .. }))
                && matches!(inferred_copy_type, Some(crate::TypeRef::Concrete(crate::types::TypeId::INT)))
                && value.is_some_and(|expr| matches!(expr.kind, verum_ast::ExprKind::Call { .. }))
                && matches!(pattern.kind, verum_ast::PatternKind::Ident {
                    mutable: false, by_ref: false, subpattern: None, ..
                })
            {
                self.bind_integer_call_result(pattern, reg)
            } else {
                self.compile_pattern_bind(pattern, bound)
            };
            self.binding_irrefutable_let = previous_irrefutable_let;
            bind_result?;
            if let Some((owner, steps)) = aggregate {
                self.retire_record_pattern_fields(owner, steps.as_slice());
            }
            if transfer {
                self.ctx.clear_transferred_source(reg);
            }
        }

        if let verum_ast::PatternKind::Ident { name, .. } = &pattern.kind {
            if let Some(carrier) = glue_carrier
                && let Some(binding) = self.ctx.lookup_var_mut(name.as_str())
            {
                binding.glue_carrier = Some(carrier);
            }
            if let Some(output) = task_output
                && let Some(binding) = self.ctx.lookup_var_mut(name.as_str())
                && !binding.is_mutable
            {
                binding.task_output = Some(output);
            }
            if let Some(owner) = open_list {
                // The allocation proves its owner. A generic name rendered from
                // the constructor cannot supply a caller-owned element type.
                if let Some(nominal) = self.declaration_type_name(&crate::types::TypeRef::Concrete(owner), 0) {
                    self.ctx.variable_type_names.insert(name.name.to_string(), nominal);
                }
                if let Some(binding) = self.ctx.lookup_var_mut(name.as_str()) {
                    binding.pending_list_element = Some(owner);
                }
            } else if let Some(inferred) = inferred_copy_type.filter(|_| ty.is_none()) {
                if let Some(reg) = self.ctx.lookup_var(name.name.as_str()).map(|v| v.reg) {
                    // The initializer's exact declaration is also authoritative
                    // for an inferred binding. Requiring a written annotation
                    // would make `let h = Handle { ... }` copy an affine handle.
                    let discipline = self.value_resource_discipline(&inferred);
                    if matches!(inferred, crate::types::TypeRef::Reference { .. }) {
                        self.ctx.reference_bindings.insert(name.name.to_string());
                    }
                    if let crate::types::TypeRef::Instantiated { .. } = &inferred
                        && let Some(declared) = self.declaration_type_name(&inferred, 0)
                    {
                        self.ctx.variable_type_names.insert(name.name.to_string(), declared);
                    }
                    self.ctx.registers.value_uses.set_type(reg, inferred, discipline);
                }
            } else if ty.is_none() {
                if let Some(reg) = self.ctx.lookup_var(name.name.as_str()).map(|v| v.reg) {
                    if let Some(fact) = source_value_fact {
                        if let Some(ty) = fact.declaration_type {
                            self.ctx.registers.value_uses.set_type(reg, ty, fact.discipline);
                        } else if let Some(storage) = fact.refinement_storage {
                            let carrier = (*storage).clone();
                            let discipline = self.value_resource_discipline(&carrier);
                            self.ctx.registers.value_uses.set_refinement_storage(reg, carrier, discipline);
                        }
                    } else if let Some(carrier) = value.and_then(|expr| self.expr_refined_storage(expr)) {
                        let discipline = self.value_resource_discipline(&carrier);
                        self.ctx.registers.value_uses.set_refinement_storage(reg, carrier, discipline);
                    }
                }
            }
        }

        // Late initialization: mark variable as uninitialized when no initializer
        // (`let x: T;`). `declared_uninit` additionally exempts the binding from
        // the immutable-reassignment guard so it can be initialized once per
        // control-flow path (e.g. assigned in both `if`/`else` arms) without the
        // single flat `is_initialized` flag producing a false positive on the
        // sibling arm.
        if value.is_none()
            && let verum_ast::PatternKind::Ident { name, .. } = &pattern.kind
            && let Some(info) = self.ctx.lookup_var_mut(&name.name)
        {
            info.is_initialized = false;
            info.declared_uninit = true;
        }

        Ok(None)
    }

    /// Detect a byte-array from a repeat whose element is an explicit
    /// byte-suffixed integer literal (`[0_u8; N]` / `[0_i8; N]`). The
    /// `_u8`/`_i8` suffix is sufficient proof of byte-ness, so such a
    /// literal packs into a `NewByteArray` even WITHOUT a `: [Byte; N]`
    /// annotation. Without this, an unannotated `[0_u8; N]` fell through to
    /// a NaN-boxed `List<Byte>` backing whose re-sliced `&mut` parameter
    /// (`&mut buf[pos..]`) computed a null data pointer, so an element write
    /// (`SetE`) null-dereferenced — latently breaking `float_to_string` /
    /// any `[byte; N]` scratch buffer that is re-sliced across a call
    /// (T0308 / T0608, which blocked f-string float precision T0604).
    fn detect_byte_array_from_repeat_value(&self, expr: &verum_ast::Expr) -> CodegenResult<Option<usize>> {
        use verum_ast::ExprKind;
        use verum_ast::literal::{IntSuffix, LiteralKind};

        if let ExprKind::Array(verum_ast::ArrayExpr::Repeat { value, count }) = &expr.kind
            && let ExprKind::Literal(vlit) = &value.kind
            && let LiteralKind::Int(vint) = &vlit.kind
            && matches!(vint.suffix, Some(IntSuffix::U8) | Some(IntSuffix::I8))
        {
            return self.checked_array_count(count, 1);
        }
        Ok(None)
    }

    pub(super) fn checked_array_count(&self, expr: &verum_ast::Expr, element_size: usize) -> CodegenResult<Option<usize>> {
        let Some(value) = self.const_eval_i64(expr)? else { return Ok(None) };
        Self::checked_packed_count(value, element_size, expr.span).map(Some)
    }

    pub(super) fn checked_packed_count(
        value: impl TryInto<usize>, element_size: usize, span: verum_ast::Span,
    ) -> CodegenResult<usize> {
        value.try_into().ok().filter(|count: &usize| {
            count.checked_mul(element_size).is_some_and(|bytes| bytes <= isize::MAX as usize)
        }).ok_or_else(|| CodegenError::with_span(
            super::error::CodegenErrorKind::InvalidLiteral(
                "array count must be nonnegative and its byte size must fit in Int".to_string(),
            ), span,
        ))
    }

    /// Parameter length belongs to its semantic declaration, even for unpacked
    /// elements. It conveys no local allocation or element addressing mode.
    pub(super) fn fixed_parameter_extent(&self, declaration: &crate::types::TypeRef) -> Option<u64> {
        use crate::types::{ArrayExtent, TypeKind, TypeRef};
        fn referent(mut ty: &TypeRef) -> &TypeRef {
            while let TypeRef::Reference { inner, .. } = ty { ty = inner; }
            ty
        }

        let ty = referent(declaration);
        let resolved;
        let ty = if ty.base_type_id().and_then(|id| self.type_by_id(id))
            .is_some_and(|descriptor| descriptor.kind == TypeKind::Alias)
        {
            resolved = self.expand_declared_alias(ty.clone())?;
            referent(&resolved)
        } else { ty };
        match ty.fixed_array_parts()? {
            (_, ArrayExtent::Known(count)) => Some(count),
            (_, ArrayExtent::Parameter(_)) => None,
        }
    }

    /// Resolve the element exactly as field descriptors do. A local alias can
    /// name either the element or the array; a user record has its own identity.
    pub(super) fn declared_packed_array(
        &self,
        ty: Option<&verum_ast::Type>,
    ) -> CodegenResult<Option<(usize, usize, bool)>> {
        use verum_ast::ty::TypeKind;
        let Some(ty) = ty else { return Ok(None) };
        if let TypeKind::Array { element, size: Some(size) } = &ty.kind {
            if verum_ast::checked_const::is_inferred_array_extent(size) { return Ok(None) }
            let element = self.resolve_signature_type_ref(element, &self.ctx.current_generic_param_ids)?;
            let Some((width, float)) = self.primitive_array_element_spec(&element) else { return Ok(None) };
            return Ok(self.checked_array_count(size, width)?.map(|count| (count, width, float)));
        }
        let base = match &ty.kind {
            TypeKind::Generic { base, .. } => &base.kind,
            kind => kind,
        };
        let TypeKind::Path(path) = base else { return Ok(None) };
        let is_alias = self.nominal_type_id(&path.to_string()).and_then(|id| self.type_by_id(id))
            .is_some_and(|descriptor| descriptor.kind == crate::types::TypeKind::Alias);
        if !is_alias { return Ok(None) }
        let declaration = self.resolve_signature_type_ref(ty, &self.ctx.current_generic_param_ids)?;
        let Some(expanded) = self.expand_declared_alias(declaration) else { return Ok(None) };
        let Some((element, crate::types::ArrayExtent::Known(count))) = expanded.fixed_array_parts() else { return Ok(None) };
        let Some((width, float)) = self.primitive_array_element_spec(element) else { return Ok(None) };
        Ok(Some((Self::checked_packed_count(count, width, ty.span)?, width, float)))
    }

    /// Compiles a let-else binding.
    fn compile_let_else(
        &mut self,
        pattern: &verum_ast::Pattern,
        value: &verum_ast::Expr,
        else_block: &verum_ast::Block,
    ) -> CodegenResult<Option<Reg>> {
        let (mut value_reg, ty) = self.compile_pattern_subject(value)?;
        let expanded_ty = ty
            .as_ref()
            .and_then(|t| self.expand_declared_alias(t.clone()))
            .or_else(|| ty.clone());
        let temporary = self.owns_pattern_temporary(value, value_reg);
        let can_extract = expanded_ty.as_ref().is_some_and(|t| {
            !matches!(t, crate::types::TypeRef::Reference { .. })
                && self.can_extract_pattern_field(t)
        });
        let named_affine = !temporary
            && can_extract
            && expanded_ty.as_ref().is_some_and(|t| {
                matches!(
                    self.value_resource_discipline(t),
                    verum_common::ResourceDiscipline::Affine
                        | verum_common::ResourceDiscipline::Linear
                ) || t
                    .base_type_id()
                    .and_then(|id| self.type_by_id(id))
                    .is_some_and(|d| {
                        matches!(
                            d.resource_discipline,
                            verum_common::ResourceDiscipline::Affine
                                | verum_common::ResourceDiscipline::Linear
                        )
                    })
            })
            && Self::named_place_binding(value)
                .and_then(|name| self.ctx.lookup_var(name))
                .is_some_and(|binding| {
                    binding.reg == value_reg
                        && !binding.is_cell
                        && binding.pattern_alias.is_none()
                        && matches!(
                            binding.kind,
                            super::RegisterKind::Local | super::RegisterKind::Parameter
                        )
                });
        let can_transfer = (temporary || named_affine) && can_extract;

        let owned_temporary = if temporary && can_extract {
            let owned_ty = expanded_ty
                .as_ref()
                .expect("can_extract requires an expanded declaration");
            value_reg = self.own_pattern_subject(value_reg, owned_ty);
            Some(owned_ty.clone())
        } else {
            None
        };

        // Scope the pattern evidence to its test. The else block may
        // contain unrelated patterns and does not inherit this declaration.
        let previous =
            self.enter_scrutinee_type_for_bind(value, ty.as_ref(), std::iter::once(pattern));
        let match_reg = self.ctx.alloc_temp();
        self.compile_pattern_test(pattern, value_reg, match_reg)?;
        self.exit_scrutinee_type_for_bind(previous);

        let bind_label = self.ctx.new_label("let_else_bind");

        // If matches, jump to binding
        self.ctx
            .emit_forward_jump(&bind_label, |offset| Instruction::JmpIf {
                cond: match_reg,
                offset,
            });
        self.ctx.free_temp(match_reg);

        // Else block (must diverge). If a temporary scrutinee was owned before
        // the enclosing block installed a lexical unwind region, protect it on
        // the diverging panic/throw path without interfering with return/break.
        if let Some(owned_ty) = owned_temporary.as_ref() {
            let mut initialized = verum_common::Set::new();
            initialized.insert(value_reg);
            let else_unwind = self.begin_initialized_unwind(initialized);
            let compiled = self.compile_block_with_demand(else_block, ResultDemand::Discarded);
            let mut owners = verum_common::List::new();
            owners.push((value_reg, owned_ty.clone()));
            self.end_local_unwind(else_unwind, owners);
            compiled?;
        } else {
            self.compile_block_with_demand(else_block, ResultDemand::Discarded)?;
        }
        // Note: else block should return/break/continue/panic, so no fallthrough

        // Bind pattern
        self.ctx.define_label(&bind_label);
        // T0147: carry the scrutinee's static type into the bind, exactly
        // as `compile_match` does — otherwise the payload binding loses
        // its type and a field access on it mis-resolves.
        let bind_prev =
            self.enter_scrutinee_type_for_bind(value, ty.as_ref(), std::iter::once(pattern));
        self.compile_pattern_bind_from_expr(pattern, value_reg, value, ty.as_ref())?;
        self.exit_scrutinee_type_for_bind(bind_prev);

        if can_transfer
            && let Some(owner_ty) = expanded_ty.as_ref()
        {
            self.transfer_let_else_pattern_fields(pattern, value_reg, owner_ty)?;
        }

        Ok(None)
    }

    /// Detach extracted owned/drop-bearing/generic fields from a retiring
    /// `let ... else` scrutinee after the match succeeds, transferring lexical
    /// ownership to each newly bound local so neither the scrutinee nor the
    /// bound local double-drops the payload.
    fn transfer_let_else_pattern_fields(
        &mut self,
        pattern: &verum_ast::Pattern,
        owner: Reg,
        ty: &crate::types::TypeRef,
    ) -> CodegenResult<()> {
        use super::value_uses::PatternProjection;
        use crate::types::TypeRef;
        use verum_ast::{PatternKind, VariantPatternData};
        use verum_common::{List, ResourceDiscipline};

        const MAX_PATTERN_TRANSFER_STEPS: usize = 4096;

        let mut pending: List<(&verum_ast::Pattern, TypeRef, List<PatternProjection>)> =
            List::new();
        pending.push((pattern, ty.clone(), List::new()));
        let mut leaves: List<(&str, TypeRef, List<PatternProjection>)> = List::new();
        let mut steps = 0usize;

        while let Some((pat, current_ty, path)) = pending.pop() {
            steps += 1;
            if steps > MAX_PATTERN_TRANSFER_STEPS {
                return Err(CodegenError::internal(
                    "let-else pattern ownership transfer exceeded step budget",
                ));
            }
            let current_ty = self
                .expand_declared_alias(current_ty.clone())
                .unwrap_or(current_ty);
            match &pat.kind {
                PatternKind::Paren(inner) => {
                    pending.push((inner, current_ty, path));
                }
                PatternKind::Ident {
                    name,
                    by_ref: false,
                    subpattern: None,
                    ..
                } => {
                    leaves.push((name.as_str(), current_ty, path));
                }
                PatternKind::Tuple(parts) => {
                    let TypeRef::Tuple(elements) = current_ty else {
                        continue;
                    };
                    if parts.len() != elements.len() {
                        continue;
                    }
                    for (index, (part, element)) in parts.iter().zip(elements).enumerate() {
                        let mut child = path.clone();
                        child.push(PatternProjection::Field(index as u32));
                        pending.push((part, element, child));
                    }
                }
                PatternKind::Variant {
                    path: tag,
                    data: Some(VariantPatternData::Tuple(parts)),
                } if self.can_extract_sum_field(&current_ty) => {
                    let Some(verum_ast::PathSegment::Name(name)) = tag.segments.last() else {
                        continue;
                    };
                    let Some(descriptor) = current_ty
                        .base_type_id()
                        .and_then(|id| self.type_by_id(id))
                    else {
                        continue;
                    };
                    let Some(variant) = self.descriptor_variant(descriptor, name.as_str()) else {
                        continue;
                    };
                    let variant_tag = variant.tag;
                    if parts.len() != variant.fields.len() {
                        continue;
                    }
                    for (index, part) in parts.iter().enumerate() {
                        let index = index as u32;
                        let Some(field) = self.projected_variant_field(&current_ty, variant_tag, index)
                        else {
                            continue;
                        };
                        let mut child = path.clone();
                        child.push(PatternProjection::Variant(index));
                        pending.push((part, field, child));
                    }
                }
                PatternKind::Record {
                    path: tag, fields, ..
                }
                | PatternKind::Variant {
                    path: tag,
                    data: Some(VariantPatternData::Record { fields, .. }),
                } => {
                    let Some(descriptor) = current_ty
                        .base_type_id()
                        .and_then(|id| self.type_by_id(id))
                    else {
                        continue;
                    };
                    let (slots, variant_tag) = if self.can_extract_sum_field(&current_ty) {
                        let Some(verum_ast::PathSegment::Name(name)) = tag.segments.last() else {
                            continue;
                        };
                        let Some(variant) = self.descriptor_variant(descriptor, name.as_str())
                        else {
                            continue;
                        };
                        (&variant.fields, Some(variant.tag))
                    } else if matches!(pat.kind, PatternKind::Record { .. })
                        && self.can_extract_record_field(&current_ty)
                        && self.source_nominal_type_id(&tag.to_string())
                            == Some(Some(descriptor.id))
                    {
                        (&descriptor.fields, None)
                    } else {
                        continue;
                    };
                    for field in fields {
                        let Some(index) = slots.iter().position(|slot| {
                            self.ctx
                                .strings
                                .get(slot.name.0 as usize)
                                .is_some_and(|name| name == field.name.as_str())
                        }) else {
                            continue;
                        };
                        let (declaration, projection) = if let Some(tag) = variant_tag {
                            (
                                self.projected_variant_field(&current_ty, tag, index as u32),
                                PatternProjection::Variant(index as u32),
                            )
                        } else {
                            (
                                self.declared_field_at(&current_ty, index),
                                PatternProjection::Field(index as u32),
                            )
                        };
                        let Some(declaration) = declaration else {
                            continue;
                        };
                        let mut child = path.clone();
                        child.push(projection);
                        if let Some(nested) = &field.pattern {
                            pending.push((nested, declaration, child));
                        } else {
                            leaves.push((field.name.as_str(), declaration, child));
                        }
                    }
                }
                _ => {}
            }
        }

        for (name, field_ty, path) in leaves {
            let Some(binding) = self.ctx.lookup_var(name) else {
                continue;
            };
            if binding.pattern_alias != Some(super::registers::PatternAlias::Scrutinee) {
                continue;
            }
            if path.is_empty() && binding.reg == owner {
                continue;
            }
            let (reg, id) = (binding.reg, binding.binding_id);
            let needs_ownership = self
                .ctx
                .registers
                .value_uses
                .active
                .get(&reg)
                .is_some_and(|fact| {
                    fact.id == id
                        && (field_ty.is_generic()
                            || matches!(
                                fact.discipline,
                                ResourceDiscipline::Affine | ResourceDiscipline::Linear
                            )
                            || self.declaration_requires_drop(&field_ty))
                });
            if needs_ownership {
                self.ctx.clear_projected_slot(owner, &path);
                if let Some(binding) = self.ctx.lookup_var_mut(name) {
                    binding.pattern_alias = None;
                }
            }
        }

        Ok(())
    }

    /// Compiles a defer statement.
    fn compile_defer(
        &mut self,
        expr: &verum_ast::Expr,
        is_errdefer: bool,
    ) -> CodegenResult<Option<Reg>> {
        // Compile the expression to instructions, but don't emit yet
        // Save the instructions to be emitted on scope exit

        // For now, compile to a temp buffer
        let saved_instrs = std::mem::take(&mut self.ctx.instructions);
        let saved_returns = std::mem::take(&mut self.ctx.registers.source_returns);
        // Deferred code is replayed at potentially many different exits.
        // Its local positions cannot authorize cleanup in the calling stream.
        let saved_cursors = std::mem::take(&mut self.ctx.registers.value_uses.cursor_sites);
        let saved_conversions = std::mem::take(&mut self.ctx.registers.value_uses.conversions);
        // A deferred body is a separate future instruction stream. Neither its
        // producers nor the caller's current facts are valid across that gap.
        let saved_array_facts = std::mem::take(&mut self.ctx.array_result_facts);

        // Deferred statements discard their result, including a local block tail.
        let deferred_result = self.compile_full_expression(expr, ResultDemand::Discarded);

        // Restore the actual stream even if the deferred body failed to compile.
        let defer_instrs = std::mem::replace(&mut self.ctx.instructions, saved_instrs);
        self.ctx.registers.source_returns = saved_returns;
        self.ctx.registers.value_uses.cursor_sites = saved_cursors;
        self.ctx.registers.value_uses.conversions = saved_conversions;
        self.ctx.array_result_facts = saved_array_facts;
        deferred_result?;

        // Add to defer stack
        self.ctx.add_defer(defer_instrs, is_errdefer);

        Ok(None)
    }

    /// Compiles a provide statement.
    ///
    /// Handles two cases:
    /// 1. Normal provide: `provide Ctx = expr;` — emits a single CtxProvide
    /// 2. Layer expansion: `provide LayerName;` — expands the layer into individual provides
    fn compile_provide(
        &mut self,
        context: &str,
        value: &verum_ast::stmt::ProvidedValue,
    ) -> CodegenResult<Option<Reg>> {
        // Check if this is a layer expansion (provide LayerName;)
        // Layer provides use an empty tuple () as sentinel value expression
        if let verum_ast::ExprKind::Tuple(elems) = &value.kind
            && elems.is_empty()
            && let Some(provides) = self.resolve_layer_provides(context)
        {
            // Expand layer into individual provides
            for (ctx_name, expr) in provides {
                let value_reg = self
                    .compile_expr(&expr)?
                    .or_internal("layer provide value has no value")?;
                let ctx_id = self.context_operand(&ctx_name)?;
                self.ctx.emit(Instruction::CtxProvide {
                    ctx_type: ctx_id,
                    value: value_reg,
                    body_offset: 0,
                });
            }
            return Ok(None);
        }

        // Normal provide: compile value and emit single CtxProvide
        let value_reg = self
            .compile_expr(value)?
            .or_internal("provide value has no value")?;

        let binding = self.context_provision(context, value, value_reg)?;
        self.ctx.emit(binding);

        // Pair the unscoped CtxProvide with a deferred CtxEnd so that
        // when the enclosing block exits, the context-stack push is
        // popped in matching order. Without this, a `provide Ctx = v;`
        // inside a `{ … }` block would leak its push past the block's
        // scope and shadow the enclosing `provide` for the rest of the
        // function. For function-body-level provides this still does
        // the right thing — the function body is itself a block, and
        // its exit_scope picks up the defer the same way.
        self.ctx.add_defer(vec![Instruction::CtxEnd], false);

        // CTX-HIJACK-TRIPWIRE-1 (T0240) legitimacy carve-out: after an
        // unscoped `provide Ctx = v;` the context IS available for the
        // remainder of the enclosing function (the CtxProvide/CtxEnd
        // pair above brackets it at runtime), so later `Ctx.method(...)`
        // calls in this body are context calls — register the name so
        // CTX-SHADOWS-ALL-1 compiles them as CtxGet + dyn CallM instead
        // of the tripwire (or, pre-tripwire, the silent static hijack).
        // Insert-only within this function: `set_required_contexts` at
        // the next function entry resets the set, and a use AFTER the
        // enclosing block's CtxEnd compiles to CtxGet whose runtime
        // "context not provided" panic is loud — strictly better than
        // the pre-fix silent mis-binding.
        self.ctx.required_contexts.insert(context.to_string());

        // Don't free value_reg - context owns it now

        Ok(None)
    }

    /// Resolves a layer name into its flattened list of (context_name, value_expr) pairs.
    /// Handles both inline layers and composite layers (recursively flattening).
    fn resolve_layer_provides(
        &self,
        layer_name: &str,
    ) -> Option<Vec<(String, verum_ast::expr::Expr)>> {
        let mut visited = std::collections::HashSet::new();
        self.resolve_layer_provides_inner(layer_name, &mut visited)
    }

    fn resolve_layer_provides_inner(
        &self,
        layer_name: &str,
        visited: &mut std::collections::HashSet<String>,
    ) -> Option<Vec<(String, verum_ast::expr::Expr)>> {
        if !visited.insert(layer_name.to_string()) {
            // Cycle detected — skip to prevent stack overflow
            return None;
        }
        let layer = self.context_layers.get(layer_name)?;
        match layer.clone() {
            super::ContextLayer::Inline(entries) => Some(entries),
            super::ContextLayer::Composite(sub_layers) => {
                let mut all_provides = Vec::new();
                for sub_name in &sub_layers {
                    if let Some(sub_provides) = self.resolve_layer_provides_inner(sub_name, visited)
                    {
                        all_provides.extend(sub_provides);
                    }
                    // If sub-layer not found, silently skip (will be caught by type checker)
                }
                Some(all_provides)
            }
        }
    }

    /// Compiles a provide-scope statement.
    fn compile_provide_scope(
        &mut self,
        context: &str,
        value: &verum_ast::stmt::ProvidedValue,
        body: &verum_ast::Expr,
        demand: ResultDemand,
    ) -> CodegenResult<Option<Reg>> {
        // Compile value
        let value_reg = self
            .compile_expr(value)?
            .or_internal("provide-scope value has no value")?;

        let binding = self.context_provision(context, value, value_reg)?;

        // Create end label for body offset calculation
        let end_label = self.ctx.new_label("ctx_end");

        // Enter context scope - we'll patch the body_offset later
        self.ctx
            .emit_forward_context_provide(&end_label, binding);

        // CTX-HIJACK-TRIPWIRE-1 (T0240) legitimacy carve-out: inside a
        // `provide Ctx = v in { ... }` body the context is definitionally
        // available — `Ctx.method(...)` there is a context call and must
        // compile through CTX-SHADOWS-ALL-1 (CtxGet + dyn CallM on the
        // provided value), not fall to the static rungs (pre-fix these
        // bodies hit the same silent hijack the tripwire now rejects).
        // Scoped push/restore: only remove on exit when THIS provide
        // introduced the name (an enclosing `using [Ctx]` keeps it).
        let ctx_newly_required = self.ctx.required_contexts.insert(context.to_string());

        // Compile body (can be block expression or any expression)
        self.ctx.enter_scope();
        let result = self.compile_expr_with_demand(body, demand)?;
        let (_, defers) = self.ctx.exit_scope(false);

        if ctx_newly_required {
            self.ctx.required_contexts.remove(context);
        }

        // Emit defers
        for defer_instrs in defers {
            for instr in defer_instrs {
                self.ctx.emit(instr);
            }
        }

        // End context scope - define label for offset patching
        self.ctx.define_label(&end_label);
        self.ctx.emit(Instruction::CtxEnd);

        Ok(result)
    }

    /// Extract loop optimization hints (@unroll, @vectorize, @no_unroll, @no_vectorize, @simd)
    /// from statement attributes.
    fn extract_loop_hints_from_attrs(
        &self,
        attrs: &[verum_ast::decl::Attribute],
    ) -> crate::module::LoopHints {
        use crate::module::{LoopHints, LoopUnrollHint, VectorizeHint};
        let mut hints = LoopHints::default();
        for attr in attrs {
            match attr.name.as_str() {
                "unroll" => {
                    hints.unroll = Some(match &attr.args {
                        verum_common::Maybe::Some(args) if !args.is_empty() => {
                            if let Some(first) = args.first() {
                                match Self::attr_arg_as_ident(first).as_deref() {
                                    Some("full") => LoopUnrollHint::Full,
                                    _ => {
                                        // Try to parse as integer
                                        if let verum_ast::ExprKind::Literal(lit) = &first.kind {
                                            if let verum_ast::LiteralKind::Int(int_lit) = &lit.kind
                                            {
                                                LoopUnrollHint::Count(int_lit.value as u32)
                                            } else {
                                                LoopUnrollHint::Full
                                            }
                                        } else {
                                            LoopUnrollHint::Full
                                        }
                                    }
                                }
                            } else {
                                LoopUnrollHint::Full
                            }
                        }
                        _ => LoopUnrollHint::Full,
                    });
                }
                "no_unroll" => {
                    hints.unroll = Some(LoopUnrollHint::Disable);
                }
                "vectorize" | "simd" => {
                    hints.vectorize = Some(match &attr.args {
                        verum_common::Maybe::Some(args) if !args.is_empty() => {
                            if let Some(first) = args.first() {
                                match Self::attr_arg_as_ident(first).as_deref() {
                                    Some("force") => VectorizeHint::Force,
                                    Some("never") => VectorizeHint::Disable,
                                    _ => {
                                        if let verum_ast::ExprKind::Literal(lit) = &first.kind {
                                            if let verum_ast::LiteralKind::Int(int_lit) = &lit.kind
                                            {
                                                VectorizeHint::Width(int_lit.value as u32)
                                            } else {
                                                VectorizeHint::Enable
                                            }
                                        } else {
                                            VectorizeHint::Enable
                                        }
                                    }
                                }
                            } else {
                                VectorizeHint::Enable
                            }
                        }
                        _ => VectorizeHint::Enable,
                    });
                }
                "no_vectorize" => {
                    hints.vectorize = Some(VectorizeHint::Disable);
                }
                _ => {}
            }
        }
        hints
    }

    /// Extract branch likelihood hint (@likely, @unlikely) from statement attributes.
    fn extract_branch_hint_from_attrs(&self, attrs: &[verum_ast::decl::Attribute]) -> Option<bool> {
        for attr in attrs {
            match attr.name.as_str() {
                "likely" => return Some(true),
                "unlikely" => return Some(false),
                _ => {}
            }
        }
        None
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn test_statements_module_exists() {
        // Canary: module compiles and links. An empty body is enough —
        // if this file failed to compile, the test binary wouldn't link.
    }
}
