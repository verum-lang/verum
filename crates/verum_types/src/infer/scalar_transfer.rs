//! Diagnose scalar representation contradictions after contextual inference.
//! This check can reject a call only. It supplies no borrow, ownership or
//! value-validity evidence and never converts an unknown layout to a scalar.
use super::{
    TypeChecker,
    callable_properties::{direct_intrinsic_body, forwarded_parameter_index},
};
use crate::{Result, Type, TypeError};
use verum_ast::{FunctionDecl, Span};
use verum_vbc::{TypeId, TypeRef, intrinsics::registry::CodegenStrategy};

impl TypeChecker {
    pub(super) fn scalar_transfer_candidate(&self, span: Span) -> bool {
        let Some((_, source)) = self.type_registry.callable_declaration(span) else {
            return false;
        };
        if source.params.len() != 1 || source.is_async || source.extern_abi.is_some() {
            return false;
        }
        if source.body.is_none() {
            // Keep body-free candidates only. Their shape alone proves nothing.
            // Safety qualifiers describe the caller's obligations. Only the
            // paired executable member proves which operation actually runs.
            return source.generics.len() == 2;
        }
        matches!(direct_intrinsic_body(source), Some((op, [value]))
            if matches!(op.strategy, CodegenStrategy::ScalarBitcast)
                && forwarded_parameter_index(source, value) == Some(0))
    }

    fn concrete_scalar(&self, ty: &Type) -> Option<TypeRef> {
        if !self.forwarding_scalar(ty) {
            return None;
        }
        let name = match ty {
            Type::Named { path, .. } => path.as_ident()?.name.as_str(),
            _ => ty.primitive_name()?,
        };
        let id = TypeId::from_well_known_scalar_name(name)?;
        (id != TypeId::PTR).then_some(TypeRef::Concrete(id))
    }

    // Reject a structural non-scalar even when its ABI size is a machine
    // word. Leave aliases without a resolved declaration, type variables
    // and dependent applications for witness resolution.
    fn transfer_contradiction(&self, input: &Type, output: &Type) -> Option<&'static str> {
        let input = self.unifier.normalize_aliases(input);
        let output = self.unifier.normalize_aliases(output);
        for ty in [&input, &output] {
            if matches!(
                ty,
                Type::Text
                    | Type::Bool
                    | Type::Char
                    | Type::Unit
                    | Type::Reference { .. }
                    | Type::CheckedReference { .. }
                    | Type::UnsafeReference { .. }
                    | Type::Pointer { .. }
                    | Type::VolatilePointer { .. }
                    | Type::Ownership { .. }
                    | Type::Array { .. }
                    | Type::Slice { .. }
                    | Type::Tuple(_)
                    | Type::Function { .. }
                    | Type::Record(_)
                    | Type::Variant(_)
            ) {
                return Some("bitcast requires declared numeric scalars");
            }
        }
        let from = self.concrete_scalar(&input)?;
        let to = self.concrete_scalar(&output)?;
        verum_vbc::type_layout::scalar_bitcast_with(&from, &to, |_| None).err()
    }

    pub(super) fn check_scalar_transfers(&self) -> Result<()> {
        for &span in &self.source_type_registration.pending_scalar_calls {
            // Agreement on the exact target is required even if sites share a span.
            let Some((owner, declaration)) = self.type_registry.callable_declaration(span) else {
                continue;
            };
            let Some(Type::Function {
                params,
                return_type,
                ..
            }) = self.type_registry.lookup_call_target(span)
            else {
                continue;
            };
            let [input] = params.as_slice() else { continue };
            let (input, output) = (self.unifier.apply(input), self.unifier.apply(return_type));
            let Some(reason) = self.transfer_contradiction(&input, &output) else {
                continue;
            };
            // Never load a runtime member for a valid pair or unresolved call.
            if declaration.body.is_none()
                && !self
                    .core_metadata
                    .as_deref()
                    .is_some_and(|meta| meta.archived_scalar_transfer(owner, declaration).is_some())
            {
                continue;
            }
            return Err(TypeError::OtherWithCodeSpanned {
                code: "E0444".into(),
                msg: format!("{reason}: `{input}` to `{output}`").into(),
                span,
            });
        }
        Ok(())
    }
}
