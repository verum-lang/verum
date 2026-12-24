//! Ownership of temporary sums in refutable conditions.
use super::{CodegenError, CodegenResult, VbcCodegen};
use crate::codegen::registers::{BindingObservation, PatternAlias};
use crate::instruction::{Instruction, Reg};
use crate::types::{TypeKind, TypeRef};
use verum_ast::{Expr, ExprKind, Ident, Pattern, PatternKind, VariantPatternData};
use verum_common::{List, ResourceDiscipline, Set};

struct Field {
    name: verum_common::Text,
    register: Reg,
    field: u32,
    reads: BindingObservation,
}

pub(super) struct ConditionalSubject {
    register: Reg,
    declared: Option<TypeRef>,
    pub(super) failure: Option<String>,
    fields: List<Field>,
}

impl ConditionalSubject {
    pub(super) fn failure_label<'a>(&'a self, fallback: &'a str) -> &'a str {
        self.failure.as_deref().unwrap_or(fallback)
    }
}

impl VbcCodegen {
    /// Only direct, by-value bindings can take a slot of a retiring sum.
    /// Record patterns may rename, omit or reorder slots. The scrutinee's
    /// selected variant owns their positions, irrespective of pattern order.
    fn conditional_field_bindings<'a>(
        &self,
        pattern: &'a Pattern,
        ty: &TypeRef,
    ) -> CodegenResult<List<(u32, &'a Ident)>> {
        fn direct(pattern: &Pattern) -> Option<&Ident> {
            match &pattern.kind {
                PatternKind::Ident { name, by_ref: false, subpattern: None, .. } => Some(name),
                _ => None,
            }
        }

        let mut bindings = List::new();
        match &pattern.kind {
            PatternKind::Variant { data: Some(VariantPatternData::Tuple(parts)), .. } => {
                for (index, part) in parts.iter().enumerate() {
                    if let Some(name) = direct(part) {
                        bindings.push((index as u32, name));
                    }
                }
            }
            PatternKind::Record { path, fields, .. }
            | PatternKind::Variant { path, data: Some(VariantPatternData::Record { fields, .. }) } => {
                let path = self.resolve_variant_path_alias(&path.to_string().replace("::", "."));
                let variant = ty.base_type_id().and_then(|id| self.type_by_id(id))
                    .and_then(|owner| self.scrutinee_variant(owner, &path))
                    .ok_or_else(|| CodegenError::unsupported_expr(
                        "variant pattern does not belong to the scrutinee declaration"))?;
                let mut seen = Set::new();
                for field in fields {
                    let index = variant.fields.iter().position(|slot| {
                        self.ctx.strings.get(slot.name.0 as usize)
                            .is_some_and(|name| name == field.name.as_str())
                    }).ok_or_else(|| CodegenError::unsupported_expr(
                        "variant pattern field does not belong to the selected variant"))?;
                    if !seen.insert(index) {
                        return Err(CodegenError::unsupported_expr(
                            "a variant pattern cannot take the same field twice"));
                    }
                    let name = match &field.pattern {
                        None => Some(&field.name),
                        Some(part) => direct(part),
                    };
                    if let Some(name) = name {
                        bindings.push((index as u32, name));
                    }
                }
            }
            _ => {}
        }
        Ok(bindings)
    }

    /// Keep the evaluated shell in the lexical exit inventory. Both a normal
    /// pattern exit and an early return must release its remaining fields.
    pub(in crate::codegen) fn own_pattern_subject(&mut self, value: Reg, ty: &TypeRef) -> Reg {
        let name = self.ctx.new_label("$pattern_subject");
        let reg = self.ctx.define_var(&name, false);
        self.ctx.lookup_var_mut(&name).expect("new pattern subject").conditional_owner = true;
        let discipline = self.value_resource_discipline(ty);
        self.ctx.registers.value_uses.set_type(reg, ty.clone(), discipline);
        self.ctx.emit(Instruction::Mov { dst: reg, src: value });
        self.ctx.free_temp(value);
        reg
    }

    pub(super) fn conditional_pattern(
        term: &verum_ast::ConditionKind,
    ) -> Option<(&Pattern, &Expr)> {
        match term {
            verum_ast::ConditionKind::Let { pattern, value } => Some((pattern, value)),
            verum_ast::ConditionKind::Expr(Expr {
                kind:
                    ExprKind::Is {
                        expr,
                        pattern,
                        negated: false,
                    },
                ..
            }) if Self::pattern_has_bindings(pattern) => Some((pattern, expr)),
            _ => None,
        }
    }

    /// The mismatch edge only owns subjects already evaluated in this chain.
    /// The lexical owner also survives through the body and its abrupt exits.
    pub(super) fn bind_conditional_subject(
        &mut self,
        pattern: &Pattern,
        expr: &Expr,
        failure: &str,
    ) -> CodegenResult<ConditionalSubject> {
        let (value, ty) = self.compile_pattern_subject(expr)?;
        let owned = self.owns_pattern_temporary(expr, value) && ty
            .as_ref()
            .and_then(TypeRef::base_type_id)
            .and_then(|id| self.type_by_id(id))
            .is_some_and(|decl| decl.kind == TypeKind::Sum)
            && !matches!(ty, Some(TypeRef::Reference { .. }));
        let mut subject = ConditionalSubject {
            register: value,
            declared: None,
            failure: None,
            fields: List::new(),
        };
        if let Some(ty) = ty.as_ref().filter(|_| owned) {
            subject.register = self.own_pattern_subject(value, ty);
            subject.declared = Some(ty.clone());
            subject.failure = Some(self.ctx.new_label("condition_unmatched"));
        }
        let previous = self.enter_scrutinee_type_for_bind(expr, ty.as_ref(), std::iter::once(pattern));
        let test = self.ctx.alloc_temp();
        self.compile_pattern_test(pattern, subject.register, test)?;
        self.ctx
            .emit_forward_jump(subject.failure_label(failure), |offset| {
                Instruction::JmpNot { cond: test, offset }
            });
        self.ctx.free_temp(test);
        let bind_start = self.ctx.instructions.len();
        self.compile_pattern_bind_from_expr(pattern, subject.register, expr, ty.as_ref())?;
        self.exit_scrutinee_type_for_bind(previous);

        // A direct owned field can outlive its temporary shell, including an
        // unrestricted record with storage of its own.
        if let Some(ty) = subject
            .declared
            .as_ref()
            .filter(|ty| self.can_extract_sum_field(ty))
        {
            // The field and the binding must agree with the actual extraction.
            // A bare unit pattern, for example, can leave an outer binding
            // with the same name visible without introducing a new one.
            let extracted: Set<_> = self.ctx.instructions[bind_start..]
                .windows(2)
                .filter_map(|pair| match pair {
                    [Instruction::GetVariantData { dst: value, variant, field },
                     Instruction::Mov { dst, src }]
                        if *variant == subject.register && src == value => Some((*field, *dst)),
                    _ => None,
                })
                .collect();
            for (field, name) in self.conditional_field_bindings(pattern, ty)? {
                let Some(binding) = self.ctx.lookup_var(name.as_str()) else {
                    continue;
                };
                let reg = binding.reg;
                if extracted.contains(&(field, reg))
                    && binding.pattern_alias == Some(PatternAlias::Scrutinee)
                    && self
                        .ctx
                        .registers
                        .value_uses
                        .active
                        .get(&reg)
                        .is_some_and(|fact| {
                            fact.id == binding.binding_id
                                && (matches!(
                                    fact.discipline,
                                    ResourceDiscipline::Affine | ResourceDiscipline::Linear
                                ) || fact
                                    .declaration_type
                                    .as_ref()
                                    .is_some_and(|ty| self.declaration_requires_drop(ty)))
                        })
                    && let Some(reads) = self.ctx.registers.observe_binding_lookups(name.as_str())
                {
                    subject.fields.push(Field {
                        name: name.name.clone(),
                        register: reg,
                        field,
                        reads,
                    });
                }
            }
        }
        Ok(subject)
    }

    /// Later conditions can observe a field or shadow its name. Only a binding
    /// still unique after all conditions have passed takes its original slot.
    pub(super) fn acquire_conditional_fields(&mut self, subject: &ConditionalSubject) {
        for field in &subject.fields {
            if field.reads.was_observed() {
                continue;
            }
            let Some(binding) = self.ctx.lookup_var_mut(&field.name) else {
                continue;
            };
            if binding.reg != field.register {
                continue;
            }
            let is_mutable = binding.is_mutable;
            binding.pattern_alias = None;
            binding.conditional_owner = true;
            self.retire_variant_field(subject.register, field.field);
            if !is_mutable
                && self
                    .ctx
                    .registers
                    .value_uses
                    .active
                    .get(&field.register)
                    .and_then(|fact| fact.declaration_type.as_ref())
                    .is_some_and(|ty| self.can_extract_pattern_field(ty))
            {
                self.ctx.registers.track_return_owner(&field.name);
            }
        }
    }

    pub(super) fn retire_failed_condition(&mut self, subject: &ConditionalSubject) {
        if let (Some(label), Some(ty)) = (&subject.failure, &subject.declared) {
            self.ctx.define_label(label);
            self.emit_local_drop(subject.register, Some(ty));
        }
    }

    pub(super) fn release_condition_register(&mut self, subject: &ConditionalSubject) {
        if subject.declared.is_none() {
            self.ctx.free_temp(subject.register);
        }
    }

    pub(super) fn retire_conditional_owners(&mut self, outer_level: usize) {
        for binding in self.ctx.registers.conditional_owners_above(outer_level) {
            if let Some(ty) = self.ctx.registers.value_uses.captured_declaration(&binding) {
                self.emit_local_drop(binding.reg, Some(&ty));
            }
        }
    }
}
