//! Type operands are declarations, never runtime values or guessed names.
use super::{CodegenError, CodegenResult, VbcCodegen};
use crate::{Instruction, Reg, intrinsics::registry::CodegenStrategy};
use verum_ast::Expr;

impl VbcCodegen {
    /// A property result has its own declaration; it does not inherit its receiver.
    pub(super) fn type_property_result(&self, expr: &Expr) -> Option<crate::types::TypeRef> {
        use crate::types::{TypeId, TypeRef};
        use verum_ast::{ExprKind, TypeProperty};
        let (ty, property) = match &expr.kind {
            ExprKind::TypeProperty { ty, property } => (ty.clone(), *property),
            ExprKind::Field { expr, field } => {
                let property = TypeProperty::from_str(field.as_str())?;
                let operand = self.declaration_property_operand(expr)?;
                (operand, property)
            }
            _ => return None,
        };
        Some(TypeRef::Concrete(match property {
            TypeProperty::Name => TypeId::TEXT,
            TypeProperty::Id => TypeId::U64,
            TypeProperty::IsSigned => TypeId::BOOL,
            TypeProperty::Size | TypeProperty::Alignment | TypeProperty::Stride | TypeProperty::Bits => TypeId::INT,
            TypeProperty::Min | TypeProperty::Max => return self.resolve_query_type(&ty).ok(),
        }))
    }

    /// Shared by both intrinsic spellings, before ordinary operand evaluation.
    pub(super) fn emit_type_operand_intrinsic(
        &mut self,
        strategy: &CodegenStrategy,
        args: &[Expr],
        dst: Reg,
    ) -> CodegenResult<bool> {
        if !matches!(
            strategy,
            CodegenStrategy::TypeLayout(_)
                | CodegenStrategy::TargetHasAtomic
                | CodegenStrategy::TypeIdentity
                | CodegenStrategy::TypeInspect(_)
        ) {
            return Ok(false);
        }
        let [_, operand] = args else {
            return Err(CodegenError::internal(
                "declaration query requires one type operand",
            ));
        };
        let ty = self
            .declaration_property_operand_in_scope(
                operand,
                self.ctx.current_source_module.as_deref(),
                true,
            )
            .ok_or_else(|| {
                CodegenError::internal("declaration query requires a type, not a runtime value")
            })?;
        let type_ref = self.resolve_query_type(&ty)?;
        let type_ref = match strategy {
            CodegenStrategy::TypeLayout(_) | CodegenStrategy::TargetHasAtomic => {
                crate::type_layout::declaration_witness(type_ref, &ty)
            }
            _ => type_ref,
        };
        let instruction = match strategy {
            CodegenStrategy::TypeLayout(property) => Instruction::TypeLayout {
                dst,
                type_ref,
                property: *property,
            },
            CodegenStrategy::TargetHasAtomic => Instruction::TargetHasAtomic { dst, type_ref },
            CodegenStrategy::TypeIdentity => Instruction::TypeIdentity { dst, type_ref },
            CodegenStrategy::TypeInspect(query) => Instruction::TypeInspect { dst, type_ref, query: *query },
            _ => unreachable!("selected above"),
        };
        self.ctx.emit(instruction);
        Ok(true)
    }

    pub(super) fn resolve_query_type(
        &self,
        ty: &verum_ast::Type,
    ) -> CodegenResult<crate::types::TypeRef> {
        let mut count_error = None;
        let type_ref = self.resolve_type_ref_scoped_with_count(
            ty,
            &self.ctx.current_generic_param_ids,
            true,
            self.ctx.current_source_module.as_deref(),
            &mut |count| match self.const_eval_i64(count) {
                Ok(value) => value.and_then(|value| u64::try_from(value).ok()),
                Err(error) => {
                    count_error = Some(error);
                    None
                }
            },
        );
        if let Some(error) = count_error {
            return Err(error);
        }
        let type_ref = type_ref?;
        let type_ref = self
            .resolve_declared_associated_types(&type_ref)
            .unwrap_or(type_ref);
        Ok(type_ref)
    }
}

/// Declaration-only client for analysis phases. A query never emits a body,
/// executes user code, or infers machine facts from the compiler host.
pub struct DeclarationQueries(verum_common::Heap<VbcCodegen>);

impl DeclarationQueries {
    /// Collect once per source unit. Each unit gets its own nominal identities.
    pub fn new(
        config: super::CodegenConfig,
        module: Option<&verum_ast::Module>,
    ) -> CodegenResult<Self> {
        let mut generator = verum_common::Heap::new(VbcCodegen::with_config(config));
        if let Some(module) = module {
            generator.collect_all_declarations(module)?;
            generator.resolve_pending_imports();
            generator.check_source_declaration_error()?;
            let owner = generator.source_file_owner(module, &generator.config.module_name);
            generator.ctx.current_source_module = Some(owner);
        }
        Ok(Self(generator))
    }

    /// A generic binder masks any equally named primitive. Its layout can
    /// be known only after substitution, never from its spelling.
    pub fn select_function(&mut self, function: Option<&verum_ast::FunctionDecl>) {
        let ids = &mut self.0.ctx.current_generic_param_ids;
        ids.clear();
        if let Some(function) = function {
            let (dense, shadow) = VbcCodegen::declaration_generic_param_maps(function, &[], &[]);
            ids.extend(dense);
            ids.extend(shadow);
        }
    }

    /// The caller checks its own runtime locals first. Known value receivers
    /// and explicit user constants must remain ordinary field accesses.
    pub fn field_operand(
        &self,
        base: &Expr,
        member: &str,
    ) -> CodegenResult<Option<verum_ast::Type>> {
        use verum_ast::ExprKind;
        let scope = self.0.current_count_module_scope();
        let owner = if let ExprKind::Path(path) = &base.kind {
            path.as_ident().map(|name| name.as_str())
        } else {
            None
        };
        if let Some(name) = owner
            && (self.0.is_value_receiver_binding(name)
                || self.0.source_module_owners.is_module(
                    name,
                    scope.unwrap_or_default(),
                    self.0.source_module_root(),
                ))
        {
            return Ok(None);
        }
        if crate::type_layout::word_property(member).is_some() {
            if let Some((ty, _)) = self.0.word_static_property(base, member, scope, true) {
                return Ok(Some(ty));
            }
            if self
                .0
                .fixed_numeric_operand(base, member, scope, true)
                .is_none()
                || owner.is_some_and(|name| {
                    self.0
                        .scoped_constant_binding(&format!("{name}.{member}"), scope, None, true)
                        .is_some()
                })
            {
                return Ok(None);
            }
        }
        let operand = self.0.declaration_property_operand(base);
        if operand.is_none()
            && let Some(name) = owner
        {
            return Err(CodegenError::with_span(
                super::CodegenErrorKind::InvalidSourceSignature(format!(
                    "unresolved declaration for {name}.{member}"
                )),
                base.span,
            ));
        }
        Ok(operand)
    }

    fn witness(&self, ty: &verum_ast::Type) -> CodegenResult<crate::types::TypeRef> {
        let resolved = self.0.resolve_query_type(ty)?;
        Ok(crate::type_layout::declaration_witness(resolved, ty))
    }

    fn machine(&self) -> CodegenResult<&crate::target_layout::TargetLayout> {
        self.0
            .config
            .target_layout
            .as_ref()
            .ok_or_else(|| CodegenError::internal("missing verified target layout"))
    }

    /// The same width, alignment, padding, aggregate and overflow rules as
    /// the interpreter and the native backend.
    pub fn layout(
        &self,
        ty: &verum_ast::Type,
        property: crate::instruction::LayoutProperty,
    ) -> CodegenResult<Option<u64>> {
        Ok(crate::type_layout::query_for_target_with(
            &self.witness(ty)?,
            property,
            self.machine()?,
            |id| self.0.type_by_id(id),
        ))
    }

    /// Preserve signedness and the full bound until the consumer selects
    /// its representation.
    pub fn bound(
        &self,
        ty: &verum_ast::Type,
        maximum: bool,
    ) -> CodegenResult<Option<crate::type_layout::NumericBound>> {
        Ok(crate::type_layout::numeric_bound_for_target_with(
            &self.witness(ty)?,
            maximum,
            self.machine()?,
            |id| self.0.type_by_id(id),
        ))
    }

    /// Evaluate a declaration's bounded scalar expression, not a function.
    pub fn count(&self, expr: &Expr) -> CodegenResult<Option<u64>> {
        Ok(self
            .0
            .const_eval_i64(expr)?
            .and_then(|value| u64::try_from(value).ok()))
    }
}
