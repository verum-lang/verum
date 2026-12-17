//! Receiver projections are not by themselves no-escape promises. Check
//! actual storage at the use site, including loans in both directions.
use super::*;
use crate::core_metadata::FieldAccess;
use verum_common::well_known_types::WellKnownType;

impl TypeChecker {
    pub(in crate::infer) fn archived_inputs_are_independent(
        &mut self,
        span: Span,
        receiver: &Type,
        place: &Expr,
        args: &[Expr],
    ) -> bool {
        if self.source_type_registration.checking_callable_evidence
            || self.type_registry.bound_member(span).is_some()
            || self.core_metadata.as_ref().is_none_or(|m| {
                m.version != crate::core_metadata::CORE_METADATA_VERSION
                    || m.receiver_projections.is_empty()
            })
            || !matches!(&place.kind, ExprKind::Path(path) if path.as_ident().is_some())
            || self.deref_adjustments.contains_key(&place.span)
        {
            return false;
        }
        // A coercion or a computed place can run another method with a
        // different write set. Restrict the proof to direct place borrows.
        let [input] = args else { return false };
        let ExprKind::Unary {
            op: UnOp::RefMut,
            expr,
        } = &input.kind
        else {
            return false;
        };
        matches!(&expr.kind, ExprKind::Path(path) if path.as_ident().is_some())
            && !self.deref_adjustments.contains_key(&input.span)
            && !self.deref_adjustments.contains_key(&expr.span)
            && self.check_projected_inputs(span, receiver).is_some()
    }

    fn check_projected_inputs(&mut self, span: Span, receiver: &Type) -> Option<()> {
        let (owner, method) = self.type_registry.callable_declaration(span)?;
        if method.body.is_some() {
            return None;
        }
        let Type::Function {
            params,
            return_type,
            contexts,
            ..
        } = self.type_registry.lookup_call_target(span)?
        else {
            return None;
        };
        let [
            Type::Reference {
                inner,
                mutable: true,
            },
        ] = params.as_slice()
        else {
            return None;
        };
        let (input, []) = self.conversion_nominal_head(inner)? else {
            return None;
        };
        let receiver = self.unifier.apply(receiver);
        if self
            .unifier
            .apply(self.type_registry.projection_receiver(span)?)
            != receiver
        {
            return None;
        }
        let (parent, _) = self.conversion_nominal_head(&receiver)?;
        let accesses = self
            .core_metadata
            .as_ref()?
            .checked_receiver_projection(owner, method, &parent, &input)?
            .clone();
        if contexts.as_ref().is_some_and(|cs| !cs.is_empty())
            || !self.protocol_dispatch_type_is_known(&receiver)
            || !self.protocol_dispatch_type_is_known(inner)
            || self.may_return_input_loan(return_type)
        {
            return None;
        }
        // Only an ordinary record with one shared nominal loan can use this
        // separation rule. Its loan could point into a receiver field, so
        // every projected type has to exclude this exact nominal target.
        let input_fields = self.resolve_to_record_type(inner)?;
        if input_fields.len() != 1 {
            return None;
        }
        let Type::Reference {
            inner: target,
            mutable: false,
        } = input_fields.values().next()?
        else {
            return None;
        };
        let (target_name, []) = self.conversion_nominal_head(target)? else {
            return None;
        };
        let target_decl = self
            .source_type_registration
            .completed_declaration(&target_name)?;
        if !matches!(target_decl.body, TypeDeclBody::Record(_)) {
            return None;
        }
        let fields = self.resolve_to_record_type(&receiver)?;
        if fields.len() != accesses.len() {
            return None;
        }
        for (name, access) in accesses {
            let field = fields.get(&name)?;
            match access {
                FieldAccess::Read if self.closed_write_storage(field, span) => (),
                FieldAccess::Exclusive
                    if self.exclusive_storage_is_separate(field, target, span) =>
                {
                    ()
                }
                FieldAccess::Shared if self.independent_callback(field, span) => (),
                _ => return None,
            }
        }
        Some(())
    }

    // A shared borrow of an opaque callback is usable here only under
    // a checked computational bound that forbids mutating its captures.
    // No argument or result can convey a reference to either place.
    pub(in crate::infer) fn independent_callback(&mut self, callback: &Type, span: Span) -> bool {
        let Type::Function {
            params,
            return_type,
            type_params,
            ..
        } = callback
        else {
            return false;
        };
        type_params.is_empty()
            && self.callable_excludes_mutation(callback)
            && params.iter().all(|p| self.forwarding_scalar(p))
            && !self.may_supply_call_borrow(return_type)
            && self.closed_write_storage(return_type, span)
    }

    fn exclusive_storage_is_separate(&mut self, field: &Type, target: &Type, span: Span) -> bool {
        if self.forwarding_scalar(field) {
            return true;
        }
        if !self.closed_write_storage(field, span) || self.types_equivalent(field, target) {
            return false;
        }
        // Backing storage can expose element addresses. Only an exact
        // language-owned list can project its concrete element declaration.
        let element = match self.conversion_nominal_head(field) {
            Some((owner, [element]))
                if self.declared_runtime_storage_carrier(&owner) == Some(WellKnownType::List) =>
            {
                element
            }
            _ => field,
        };
        if self.forwarding_scalar(element) {
            return true;
        }
        !self.types_equivalent(element, target)
            && self
                .conversion_nominal_head(element)
                .is_some_and(|(owner, parameters)| {
                    parameters.is_empty()
                        && self
                            .source_type_registration
                            .completed_declaration(&owner)
                            .is_some_and(|d| matches!(d.body, TypeDeclBody::Record(_)))
                })
            && self
                .resolve_to_record_type(element)
                .is_some_and(|fields| fields.values().all(|f| self.forwarding_scalar(f)))
    }
}
