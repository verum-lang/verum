//! A consuming default can rely on the selected borrowed member of an
//! associated item. The concrete receiver chooses both the item and the
//! member implementation when the default is called.
use crate::protocol::{ProtocolBound, WhereClause};
use crate::type_registry::BoundMember;
use crate::{Type, TypeChecker, TypeError, core_metadata::ReceiverKind, ty::RecordReceiver};
use verum_ast::{
    Expr, ExprKind, Span,
    ty::{ConsumedResultCondition, ConsumedResultSubject},
};
use verum_common::{List, Text};

impl TypeChecker {
    /// A declaration can defer a result only for a projection of its own rigid
    /// Self. The declaring protocol identifies the member independently of any
    /// other protocol that happens to use the same name.
    pub(in crate::infer) fn conditional_projected_result(
        &mut self,
        subject: &Type,
        protocol: &Text,
        method: &Text,
        site: Span,
        observation: Option<(&Text, &RecordReceiver, Span)>,
    ) -> bool {
        let Some((function, output)) = self.source_type_registration.consumed_mutation_scope else {
            return false;
        };
        if self.current_function_return_span != Some(output)
            || self.closure_return_depth().is_some()
        {
            return false;
        }
        let subject = self.unifier.apply(subject);
        let Some((receiver, name)) = subject.ordinary_projection() else {
            return false;
        };
        let Some(Type::Var(binder)) = &self.current_self_type else {
            return false;
        };
        if !self.unifier.is_rigid(*binder) || receiver != &Type::Var(*binder) {
            return false;
        }
        let member = Text::from(name);
        let premises = self.caller_protocol_premises();
        let Ok(Some(owner)) = self
            .protocol_checker
            .read()
            .associated_projection_owner(receiver, &member, &premises)
        else {
            return false;
        };
        let owner = self.path_to_string(&owner.protocol);
        // Reading a possibly overwritten payload is part of this proof only
        // when the selected receiver is the declaring protocol's projection.
        let local = match observation {
            Some((name, slot, read_span)) => {
                if !self.check_payload_origin_observation(slot, read_span) {
                    return false;
                }
                Some(name.clone())
            }
            None => None,
        };
        self.source_type_registration
            .projected_result_rechecks
            .insert(site, local);
        if self.source_type_registration.consumed_default_scope != Some((function, output)) {
            return false;
        }
        self.type_registry.retain_consumed_result_condition(
            function,
            ConsumedResultCondition {
                subject: ConsumedResultSubject::ReceiverProjection { owner, member },
                protocol: protocol.clone(),
                method: method.clone(),
            },
        );
        true
    }

    pub(in crate::infer) fn projected_member_payload(
        &mut self,
        receiver: &Expr,
        selected: &BoundMember,
        site: Span,
    ) -> Option<List<RecordReceiver>> {
        if !matches!(selected.kind, ReceiverKind::SelfMut | ReceiverKind::SelfRef)
            || !selected.arguments.is_empty()
        {
            return None;
        }
        let ExprKind::Path(path) = &receiver.kind else {
            return None;
        };
        let name = &path.as_ident()?.name;
        let slot = self.ctx.env.record_source(name, false)?;
        if !self.conditional_projected_result(
            &selected.receiver,
            &selected.protocol,
            &selected.name,
            site,
            Some((name, &slot, receiver.span)),
        ) {
            return None;
        }
        let mut origins = self.ctx.env.reference_candidates(name);
        origins.retain(|origin| origin != &slot);
        Some(origins)
    }

    pub(in crate::infer) fn select_consumed_projection(
        &mut self,
        receiver: &Type,
        enclosing: &Text,
        owner: &Text,
        member: &Text,
        site: Span,
    ) -> crate::Result<Type> {
        let invalid = || TypeError::OtherWithCodeSpanned {
            code: "E312".into(),
            msg: format!(
                "cannot establish that {enclosing} selects {owner}.{member} for {receiver}"
            )
            .into(),
            span: site,
        };
        let premise = WhereClause {
            ty: receiver.clone(),
            bounds: List::from_single(ProtocolBound::simple(Self::text_to_path(enclosing))),
        };
        let bound = self
            .protocol_checker
            .read()
            .associated_projection_owner(receiver, member, &[premise])
            .ok()
            .flatten()
            .filter(|bound| self.path_to_string(&bound.protocol) == *owner)
            .ok_or_else(invalid)?;
        self.load_protocol_bound_sources(receiver, std::slice::from_ref(&bound), &[], &Default::default(), site)?;
        let actual = self
            .protocol_checker
            .read()
            .resolve_associated_type_for_instantiation(
                receiver,
                &bound.protocol,
                &bound.args,
                member,
            )
            .map_err(|_| invalid())?;
        self.protocol_dispatch_type_is_known(&actual)
            .then_some(actual)
            .ok_or_else(invalid)
    }
}
