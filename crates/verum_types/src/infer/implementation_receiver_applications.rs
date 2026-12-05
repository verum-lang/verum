use super::{TypeChecker, callable_properties::MAX_SOURCE_CALL_STEPS};
use crate::context::{ReceiverResultBinding, ReceiverResultRequirement};
use crate::protocol::ProtocolBound;
use crate::{Type, TypeError};
use verum_ast::decl::{ImplDecl, ImplItemKind};
use verum_ast::{Span, source_signature};
use verum_common::{List, Text};

fn invalid(site: Span, message: &str) -> TypeError {
    TypeError::OtherWithCodeSpanned {
        code: "E312".into(),
        msg: message.into(),
        span: site,
    }
}

impl TypeChecker {
    /// A generic caller may call any method of the selected implementation.
    /// Its nested where clauses can themselves select a conditional implementation.
    pub(super) fn check_instantiated_receiver_conditions(
        &mut self,
        receiver: &Type,
        bounds: &[ProtocolBound],
        site: Span,
    ) -> crate::Result<()> {
        if !self.protocol_dispatch_type_is_known(receiver) {
            return Ok(());
        }
        let mut pending: List<_> = bounds
            .iter()
            .cloned()
            .map(|b| (receiver.clone(), b))
            .collect();
        let mut visited = List::new();
        let mut remaining = MAX_SOURCE_CALL_STEPS;
        while let Some((subject, bound)) = pending.pop() {
            remaining = remaining
                .checked_sub(1)
                .ok_or_else(|| invalid(site, "too many nested implementation result conditions"))?;
            if bound.is_negative
                || !self.protocol_dispatch_type_is_known(&subject)
                || visited
                    .iter()
                    .any(|(ty, old)| ty == &subject && old == &bound)
            {
                continue;
            }
            let (declared, prerequisites) = {
                let registry = self.protocol_checker.read();
                let Some((implementation, substitution)) =
                    registry.find_impl_for_instantiation(&subject, &bound.protocol, &bound.args)
                else {
                    continue;
                };
                let declared = registry.source_for_selected_implementation(implementation);
                let mut prerequisites = List::new();
                for clause in &implementation.where_clauses {
                    if clause.bounds.len()
                        > remaining.saturating_sub(pending.len() + prerequisites.len())
                    {
                        return Err(invalid(
                            site,
                            "too many selected implementation prerequisites",
                        ));
                    }
                    let actual = clause
                        .try_apply_subst(&substitution)
                        .map_err(|why| invalid(site, why.as_str()))?;
                    prerequisites.extend(actual.bounds.into_iter().map(|b| (actual.ty.clone(), b)));
                }
                (declared, prerequisites)
            };
            if let Some((owner, block)) = declared
                && source_signature::needs_checked_implementation_applications(&block)
                && !self.schedule_evidence_receiver(&subject, &owner, &block, site)?
            {
                self.prove_selected_implementation_applications(&subject, &owner, &block, site)?;
            }
            visited.push((subject, bound));
            pending.extend(prerequisites);
        }
        Ok(())
    }

    pub(super) fn prove_selected_implementation_applications(
        &mut self,
        receiver: &Type,
        owner: &Text,
        block: &ImplDecl,
        site: Span,
    ) -> crate::Result<()> {
        self.prove_selected_member_applications(receiver, owner, block, None, site)
    }

    pub(super) fn prove_selected_member_applications(
        &mut self, receiver: &Type, owner: &Text, block: &ImplDecl, selected_method: Option<&Text>, site: Span,
    ) -> crate::Result<()> {
        if !source_signature::needs_checked_implementation_applications(block) {
            return Ok(());
        }
        let mut conditions = List::new();
        if let Some(packet) = source_signature::checked_implementation_applications(block) {
            conditions.extend(packet.iter().cloned());
        } else {
            for item in &block.items {
                if let ImplItemKind::Function(function) = &item.kind
                    && source_signature::binds_implementation_receiver(function)
                    && self.cfg_evaluator.should_include(&item.attributes)
                {
                    if function.body.is_none() {
                        return Err(invalid(
                            site,
                            "a body-free selected receiver requires checked consuming applications",
                        ));
                    }
                    conditions.extend(self.selected_source_applications(owner, function, site)?
                        .into_iter().map(|condition| condition.in_implementation_member(&function.name.name)));
                }
            }
        }
        conditions.sort();
        conditions.dedup();
        if conditions.is_empty() {
            return Ok(());
        }
        let selected = self.selected_implementation_receiver(receiver, owner, block, site)?;
        let (Type::Named { args, .. } | Type::Generic { args, .. }) = &selected else {
            return Ok(());
        };
        for condition in conditions {
            if let [verum_ast::ty::ConsumedApplicationPart::BorrowedInput { implementation_method, .. }] = condition.receiver.as_slice()
                && let Some(selected) = selected_method
                && implementation_method.as_ref() != Some(selected)
            { continue; }
            let subject = self
                .restore_selected_application(&condition.receiver, |i| {
                    args.get(usize::from(i)).cloned()
                })
                .ok_or_else(|| {
                    invalid(
                        site,
                        "the selected implementation has no matching receiver application",
                    )
                })?;
            let requirement = ReceiverResultRequirement {
                consuming_arguments: Some(condition.arguments),
                binding: ReceiverResultBinding::Application(condition.receiver),
                subject,
                protocol: condition.protocol,
                method: condition.method,
                input_name: None,
            };
            self.prove_receiver_result(&requirement, site)?;
        }
        Ok(())
    }
    pub(super) fn selected_implementation_receiver(
        &mut self, receiver: &Type, owner: &Text, block: &ImplDecl, site: Span,
    ) -> crate::Result<Type> {
        let selected = self.unifier.try_apply(receiver, site)?;
        let selected = {
            let registry = self.protocol_checker.read();
            let implementation = registry.source_impl(owner, block)?
                .ok_or_else(|| invalid(site, "the selected receiver has no source implementation"))?;
            let actual_head = self.conversion_nominal_head(&selected).map(|(name, _)| name);
            let declared_head = self.conversion_nominal_head(&implementation.for_type).map(|(name, _)| name);
            if actual_head.is_some() && actual_head == declared_head {
                selected
            } else {
                // The packet indexes the selected declaration. Either spelling
                // of a transparent alias may reorder or fix its arguments.
                let substitution = registry.instantiate_applicable_implementation(implementation, &selected, None)
                    .ok_or_else(|| invalid(site, "the receiver alias does not match the selected implementation"))?;
                implementation.for_type.try_apply_subst(&substitution)
                    .map_err(|why| invalid(site, why.as_str()))?
            }
        };
        Ok(selected)
    }
}
