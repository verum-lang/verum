//! A serialized default is a value plus its selected parameter's carrier.
//! The constant pool alone cannot distinguish Bool from Int or narrow integers
//! from the declaration's wide representation.
use super::context::ConstantEntry;
use super::{CodegenError, CodegenErrorKind, CodegenResult, VbcCodegen};
use crate::module::{ConstId, ParamDescriptor};
use crate::types::{TypeId, TypeRef};
use crate::{Instruction, Reg};
use verum_ast::literal::IntSuffix;
use verum_ast::{ExprKind, FunctionParam, FunctionParamKind, LiteralKind, UnOp};
use verum_common::well_known_types::type_names;

#[derive(Clone, Copy)]
enum IntegerValue {
    Signed(i128),
    Unsigned(u128),
}

fn invalid(ty: &TypeRef) -> CodegenError {
    CodegenError::new(CodegenErrorKind::InvalidSourceSignature(format!(
        "constant default does not inhabit its declared carrier {ty:?}"
    )))
}

fn suffix_matches_carrier(suffix: &IntSuffix, carrier: TypeId) -> bool {
    match suffix {
        IntSuffix::I8 => carrier == TypeId::I8,
        IntSuffix::I16 => carrier == TypeId::I16,
        IntSuffix::I32 => carrier == TypeId::I32,
        IntSuffix::I64 | IntSuffix::Isize => carrier == TypeId::INT || carrier == TypeId::I64,
        IntSuffix::I128 => carrier == TypeId::I128,
        IntSuffix::U8 => carrier == TypeId::U8,
        IntSuffix::U16 => carrier == TypeId::U16,
        IntSuffix::U32 => carrier == TypeId::U32,
        IntSuffix::U64 | IntSuffix::Usize => carrier == TypeId::U64,
        IntSuffix::U128 => carrier == TypeId::U128,
        IntSuffix::Custom(_) => false,
    }
}

const MAX_DEFAULT_ELABORATION_DEPTH: usize = 8;

/// Captured lexical declaration scope for evaluating non-literal default
/// argument expressions without capturing caller locals, caller modules,
/// caller return hints, or caller generic bindings (T2318).
#[derive(Clone)]
pub(super) struct DeclaredDefaultScope {
    pub(super) owner_module: Option<String>,
    pub(super) callable_parent: Option<crate::module::FunctionId>,
    pub(super) lexical_constants: Vec<super::ConstantScope>,
    pub(super) impl_receiver: Option<super::ImplReceiverWitness>,
    pub(super) impl_type_name: Option<String>,
    pub(super) source_substitution: super::source_substitution::SourceTypeSubstitution,
    pub(super) defaults: verum_common::List<Option<verum_ast::Expr>>,
}

impl VbcCodegen {
    /// Elaborate a non-literal default argument expression inside the callee's
    /// defining lexical scope while keeping instruction emission and temporary
    /// register allocation in the active caller frame.
    pub(super) fn with_default_argument_scope<T>(
        &mut self,
        callee_id: crate::module::FunctionId,
        scope: &DeclaredDefaultScope,
        lower: impl FnOnce(&mut Self) -> CodegenResult<T>,
    ) -> CodegenResult<T> {
        if self.active_default_elaborations.contains(&callee_id) {
            return Err(CodegenError::new(
                CodegenErrorKind::InvalidSourceSignature(
                    "cyclic default argument elaboration is not allowed".into(),
                ),
            ));
        }
        if self.active_default_elaborations.len() >= MAX_DEFAULT_ELABORATION_DEPTH {
            return Err(CodegenError::new(
                CodegenErrorKind::InvalidSourceSignature(
                    "default argument elaboration exceeded maximum nesting depth".into(),
                ),
            ));
        }
        self.active_default_elaborations.push(callee_id);
        let restore_names = self.ctx.registers.suspend_named_bindings();
        let saved = Box::new((
            std::mem::replace(
                &mut self.lexical_constant_scopes,
                scope.lexical_constants.clone(),
            ),
            std::mem::replace(&mut self.current_source_callable_parent, scope.callable_parent),
            self.ctx.current_function.take(),
            self.current_fn_lookup_name.take(),
            std::mem::take(&mut self.ctx.variable_types),
            std::mem::take(&mut self.ctx.constant_types),
            std::mem::take(&mut self.ctx.variable_type_names),
            std::mem::take(&mut self.ctx.reference_bindings),
            self.ctx.current_return_type_name.take(),
            self.ctx.current_return_type_full.take(),
            self.ctx.current_return_type_inner.take(),
            self.ctx.current_return_fn_arity.take(),
            self.ctx.expected_value_type.take(),
            self.ctx.expected_value_span.take(),
            self.ctx.expected_fn_value_arity.take(),
            std::mem::take(&mut self.ctx.current_generic_param_ids),
            std::mem::take(&mut self.ctx.generic_type_params),
            std::mem::take(&mut self.ctx.const_generic_params),
            std::mem::take(&mut self.ctx.generic_type_params_ordered),
            std::mem::replace(&mut self.current_impl_receiver, scope.impl_receiver.clone()),
            std::mem::replace(&mut self.ctx.current_impl_type_name, scope.impl_type_name.clone()),
        ));

        let result = self.with_protocol_source_scope(
            scope.owner_module.clone(),
            scope.source_substitution.clone(),
            None,
            lower,
        );

        let (
            constant_scopes,
            callable_parent,
            current_function,
            fn_lookup_name,
            variables,
            constants,
            names,
            references,
            ret_name,
            ret_full,
            ret_inner,
            ret_fn_arity,
            expected_val,
            expected_span,
            expected_fn_arity,
            ids,
            type_parameters,
            value_parameters,
            order,
            receiver,
            receiver_name,
        ) = *saved;
        self.ctx.current_impl_type_name = receiver_name;
        self.current_impl_receiver = receiver;
        self.ctx.generic_type_params_ordered = order;
        self.ctx.const_generic_params = value_parameters;
        self.ctx.generic_type_params = type_parameters;
        self.ctx.current_generic_param_ids = ids;
        self.ctx.expected_fn_value_arity = expected_fn_arity;
        self.ctx.expected_value_span = expected_span;
        self.ctx.expected_value_type = expected_val;
        self.ctx.current_return_fn_arity = ret_fn_arity;
        self.ctx.current_return_type_inner = ret_inner;
        self.ctx.current_return_type_full = ret_full;
        self.ctx.current_return_type_name = ret_name;
        self.ctx.reference_bindings = references;
        self.ctx.variable_type_names = names;
        self.ctx.constant_types = constants;
        self.ctx.variable_types = variables;
        self.current_fn_lookup_name = fn_lookup_name;
        self.ctx.current_function = current_function;
        self.current_source_callable_parent = callable_parent;
        self.lexical_constant_scopes = constant_scopes;
        restore_names(&mut self.ctx.registers);
        self.active_default_elaborations.pop();
        result
    }

    /// Choose the authoritative semantic carrier for a parameter's serialized
    /// default. Never consults textual `type_name` hints, and never infers an
    /// integer domain from the erased `TypeId::PTR` ABI slot.
    fn declared_default_carrier(
        &self,
        semantic_ty: Option<&TypeRef>,
        abi_ty: &TypeRef,
    ) -> Option<TypeRef> {
        if let Some(ty) = semantic_ty {
            return Some(ty.clone());
        }
        if *abi_ty == TypeRef::Concrete(TypeId::PTR) {
            return None;
        }
        Some(abi_ty.clone())
    }

    pub(super) fn param_default_const_id(
        &mut self,
        parameter: &FunctionParam,
        semantic_ty: Option<&TypeRef>,
        abi_ty: &TypeRef,
    ) -> CodegenResult<Option<ConstId>> {
        let FunctionParamKind::Regular {
            default_value: Some(expression),
            ..
        } = &parameter.kind
        else {
            return Ok(None);
        };
        let selected = self.declared_default_carrier(semantic_ty, abi_ty);
        // Open/generic carriers retain their source expression. This stage has
        // no instantiated type authority with which to serialize a constant.
        if selected.as_ref().is_some_and(TypeRef::is_generic) {
            return Ok(None);
        }
        let mut expression = expression;
        let mut negations = 0usize;
        let literal = loop {
            if negations > 128 {
                return Err(invalid(selected.as_ref().unwrap_or(abi_ty)));
            }
            match &expression.kind {
                ExprKind::Literal(literal) => break literal,
                ExprKind::Paren(inner) => expression = inner,
                ExprKind::Unary {
                    op: UnOp::Neg,
                    expr,
                } => {
                    negations += 1;
                    expression = expr;
                }
                _ => return Ok(None),
            }
        };
        let is_scalar_literal = match &literal.kind {
            LiteralKind::Int(integer) => {
                !integer.suffix.as_ref().is_some_and(IntSuffix::is_custom)
            }
            LiteralKind::Float(value) => !value
                .suffix
                .as_ref()
                .is_some_and(|suffix| suffix.is_custom()),
            LiteralKind::Bool(_) | LiteralKind::Text(_) => true,
            _ => false,
        };
        if !is_scalar_literal {
            // Aggregates, suffix-defined values and syntax-valued defaults use
            // their existing source lowering, never an invented constant kind.
            return Ok(None);
        }
        let Some(selected) = selected else {
            return Err(invalid(abi_ty));
        };
        let Some(TypeRef::Concrete(carrier)) = self
            .runtime_value_carrier(&selected)
            .filter(|ty| *ty != TypeRef::Concrete(TypeId::PTR))
        else {
            return Err(invalid(&selected));
        };
        let negate = negations % 2 == 1;
        let value = match &literal.kind {
            LiteralKind::Int(integer) => {
                if let Some(suffix) = &integer.suffix
                    && !suffix_matches_carrier(suffix, carrier)
                {
                    return Err(invalid(&selected));
                }
                // Parser integer nodes retain the nonnegative token magnitude
                // as a u128 bit pattern; unary minus is a separate AST node.
                // Materialized negative values use the same canonical shape.
                let mut value = IntegerValue::Unsigned(integer.value as u128);
                for _ in 0..negations {
                    value = match value {
                        IntegerValue::Signed(value) => IntegerValue::Signed(
                            value.checked_neg().ok_or_else(|| invalid(&selected))?,
                        ),
                        IntegerValue::Unsigned(value) if value == 1u128 << 127 => {
                            IntegerValue::Signed(i128::MIN)
                        }
                        IntegerValue::Unsigned(value) if value <= i128::MAX as u128 => {
                            IntegerValue::Signed(-(value as i128))
                        }
                        _ => return Err(invalid(&selected)),
                    };
                }
                Self::integer_default(value, carrier).ok_or_else(|| invalid(&selected))?
            }
            LiteralKind::Bool(value) if negations == 0 && carrier == TypeId::BOOL => {
                ConstantEntry::Int(i64::from(*value))
            }
            LiteralKind::Float(value) if carrier.is_float() => {
                ConstantEntry::Float(if negate { -value.value } else { value.value })
            }
            LiteralKind::Text(value) if negations == 0 && carrier == TypeId::TEXT => {
                return Ok(Some(self.ctx.add_const_string(value.as_str())));
            }
            _ => return Err(invalid(&selected)),
        };
        Ok(Some(self.intern_default(value)))
    }

    fn intern_default(&mut self, value: ConstantEntry) -> ConstId {
        match value {
            ConstantEntry::Int(value) => self.ctx.add_const_int(value),
            ConstantEntry::Int128 { raw, signed } => self.ctx.add_const_i128(raw, signed),
            ConstantEntry::Float(value) => self.ctx.add_const_float(value),
            _ => unreachable!("native scalar default"),
        }
    }

    fn integer_default(value: IntegerValue, carrier: TypeId) -> Option<ConstantEntry> {
        if carrier == TypeId::I128 {
            let raw = match value {
                IntegerValue::Signed(value) => value as u128,
                IntegerValue::Unsigned(value) if value <= i128::MAX as u128 => value,
                _ => return None,
            };
            return Some(ConstantEntry::Int128 { raw, signed: true });
        }
        if carrier == TypeId::U128 {
            let raw = match value {
                IntegerValue::Signed(value) if value >= 0 => value as u128,
                IntegerValue::Unsigned(value) => value,
                _ => return None,
            };
            return Some(ConstantEntry::Int128 { raw, signed: false });
        }
        // PTR also represents raw pointers and unresolved types. Its ABI
        // number cannot establish an integer domain or signedness; a textual
        // type hint cannot restore that lost authority.
        let name = carrier.well_known_name()?;
        if !carrier.is_integer() {
            return None;
        }
        let minimum = type_names::integer_limit(name, "MIN")?;
        let maximum = type_names::integer_limit(name, "MAX")?;
        let value = match value {
            IntegerValue::Signed(value) => value,
            IntegerValue::Unsigned(value) if value <= i128::MAX as u128 => value as i128,
            _ => return None,
        };
        (minimum <= value && value <= maximum).then_some(ConstantEntry::Int(value as i64))
    }

    pub(super) fn load_parameter_default(
        &mut self,
        dst: Reg,
        parameter: &ParamDescriptor,
        semantic_ty: Option<&TypeRef>,
        declared_has_default: Option<bool>,
    ) -> CodegenResult<(Instruction, TypeRef)> {
        if declared_has_default == Some(false) {
            return Err(invalid(semantic_ty.unwrap_or(&parameter.type_ref)));
        }
        let id = parameter
            .default
            .ok_or_else(|| invalid(semantic_ty.unwrap_or(&parameter.type_ref)))?;
        let value = self
            .ctx
            .constants
            .get(id.0 as usize)
            .cloned()
            .ok_or_else(|| invalid(semantic_ty.unwrap_or(&parameter.type_ref)))?;
        let selected = self
            .declared_default_carrier(semantic_ty, &parameter.type_ref)
            .ok_or_else(|| invalid(&parameter.type_ref))?;
        let Some(TypeRef::Concrete(carrier)) = self
            .runtime_value_carrier(&selected)
            .filter(|ty| *ty != TypeRef::Concrete(TypeId::PTR))
        else {
            return Err(invalid(&selected));
        };
        if carrier == TypeId::BOOL {
            let ConstantEntry::Int(value @ (0 | 1)) = value else {
                return Err(invalid(&selected));
            };
            return Ok((
                self.load_scalar_constant(dst, verum_ast::checked_const::Scalar::Bool(value == 1)),
                selected,
            ));
        }
        let normalized = match value {
            ConstantEntry::Int(value) => {
                // UInt64's established wire representation stores its exact
                // bit pattern in the signed 64-bit constant-pool slot.
                let value = if carrier == TypeId::U64 {
                    IntegerValue::Unsigned(value as u64 as u128)
                } else {
                    IntegerValue::Signed(value as i128)
                };
                Self::integer_default(value, carrier).ok_or_else(|| invalid(&selected))?
            }
            ConstantEntry::Int128 { raw, signed } => Self::integer_default(
                if signed {
                    IntegerValue::Signed(raw as i128)
                } else {
                    IntegerValue::Unsigned(raw)
                },
                carrier,
            )
            .ok_or_else(|| invalid(&selected))?,
            ConstantEntry::Float(_) if carrier.is_float() => {
                return Ok((
                    Instruction::LoadK {
                        dst,
                        const_id: id.0,
                    },
                    selected,
                ));
            }
            ConstantEntry::String(_) if carrier == TypeId::TEXT => {
                return Ok((
                    Instruction::LoadK {
                        dst,
                        const_id: id.0,
                    },
                    selected,
                ));
            }
            _ => return Err(invalid(&selected)),
        };
        Ok((
            Instruction::LoadK {
                dst,
                const_id: self.intern_default(normalized).0,
            },
            selected,
        ))
    }
}
