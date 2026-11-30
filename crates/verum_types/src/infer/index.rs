//! Subscripts on a universal receiver use the caller's exact Index application.
use super::TypeChecker;
use crate::{
    Result, Type, TypeError,
    protocol::{IndexResolution, ProtocolBound, ProtocolChecker},
    ty::{TypeVar, skolem},
};
use verum_ast::Span;
use verum_common::{List, Text, well_known_types::WellKnownProtocol};

impl TypeChecker {
    /// A value in a refined domain belongs to its immediate base domain.
    /// Transparent names can expose that edge. Unrelated domains have no edge.
    fn index_key_base(&self, key: &Type) -> Option<Type> {
        let mut current = std::borrow::Cow::Borrowed(key);
        for _ in 0..64 {
            if let Type::Refined { base, .. } = current.as_ref() {
                return Some((**base).clone());
            }
            current = std::borrow::Cow::Owned(self.expand_type_alias(&current)?);
        }
        None
    }

    pub(super) fn direct_place_index(
        &mut self, receiver: &Type, key: &Type, span: Span,
    ) -> Result<Option<IndexResolution>> {
        let mut candidate = std::borrow::Cow::Borrowed(key);
        for _ in 0..64 {
            let selected = self.exact_place_index(receiver, &candidate, span);
            if matches!(selected, Ok(Some(_))) { return selected; }
            let Some(base) = self.index_key_base(&candidate) else { return selected; };
            candidate = std::borrow::Cow::Owned(base);
        }
        Err(TypeError::InvalidIndex {
            message: "index key exceeds the refinement resolution limit".into(), span,
        })
    }

    fn exact_place_index(
        &mut self, receiver: &Type, key: &Type, span: Span,
    ) -> Result<Option<IndexResolution>> {
        let mut receiver = self.place_reference_head(self.unwrap_reference_type(receiver), span)?;
        for _ in 0..64 {
            if receiver.reference_parts().is_none() { break; }
            receiver = self.place_reference_head(self.unwrap_reference_type(&receiver), span)?;
        }
        if receiver.reference_parts().is_some() {
            return Err(TypeError::InvalidIndex { message: "index receiver exceeds the alias resolution limit".into(), span });
        }
        if let Some(output) = self.declared_list_element(&receiver) {
            return Ok(Some(IndexResolution { key: Type::Int, output }));
        }
        let Type::Var(variable) = receiver else {
            return Ok(self.protocol_checker.read().resolve_index_direct(&receiver, Some(key)));
        };
        if !self.unifier.is_rigid(variable) {
            return Ok(Some(IndexResolution { key: Type::Int, output: Type::Var(TypeVar::fresh()) }));
        }

        let role = WellKnownProtocol::Index;
        let name = self.source_operator_in(role.canonical_archive_modules()[0], role.as_str());
        let application = ProtocolBound::positive(Self::text_to_path(&name), List::from_single(key.clone()));
        let (mut premises, callables) = self.method_dispatch_premises(span)?;
        self.equality_projection_premises(&mut premises, span)?;
        let refusal = |cause: Text| TypeError::InvalidIndex {
            message: format!("indexing {receiver} requires {name}<{key}>: {cause}").into(), span,
        };
        self.prove_associated_bounds(&receiver, std::slice::from_ref(&application), &premises, &callables, span)
            .map_err(|cause| refusal(cause.to_string().into()))?;
        let registry = self.protocol_checker.read();
        let member = Text::from("Output");
        let environment = self.source_type_registration.proof_environment(&premises, &callables);
        let family = registry.resolve_owned_associated_family_in(&receiver, &application, &member, &[], environment)
            .map_err(refusal)?.ok_or_else(|| refusal("the selected application has no Output".into()))?;
        let mut output = family.result;
        if output.ordinary_projection().is_some_and(|(base, name)| base == &receiver && name == member.as_str())
            && !registry.has_unique_projection_owner(&receiver, &member, &premises).map_err(refusal)?
        {
            // The unqualified T.Output carrier cannot distinguish two keys.
            // Repeated uses of the same declared application share a rigid
            // witness for this body, while distinct applications stay apart.
            let outputs = self.source_type_registration.abstract_index_outputs.entry(variable).or_default();
            if let Some((_, prior)) = outputs.iter().find(|(owner, _)| registry.same_associated_owner(owner, &application)) {
                output = prior.clone();
            } else {
                output = skolem::fresh(span);
                outputs.push((application, output.clone()));
            }
        }
        Ok(Some(IndexResolution { key: key.clone(), output }))
    }

    /// Reads and assignment use the same producer for the key and element type.
    /// Writing through a user-defined dereference also requires its mutable path.
    pub(super) fn place_index_application(
        &mut self, receiver: &Type, key: &Type, mutable: bool, span: Span,
    ) -> Result<Option<(IndexResolution, usize)>> {
        let mut current = self.unwrap_reference_type(receiver).clone();
        let mut hops = 0;
        for _ in 0..=ProtocolChecker::MAX_DEREF_CHAIN {
            self.load_source_index_methods(&current, key)?;
            if let Some(contract) = self.direct_place_index(&current, key, span)? {
                return Ok(Some((contract, hops)));
            }
            let Some(target) = self.find_deref_target_type(&current, span)? else { break };
            if mutable { self.require_mutable_deref(&current, span)?; }
            if !current.is_transparent_carrier() { hops += 1; }
            current = self.unwrap_reference_type(&target).clone();
        }
        // A concrete read with another key retains its expected-key diagnostic.
        // Unification can erase a refinement, so it cannot witness membership
        // in a refined key domain that no selected application established.
        let expected = (!mutable).then(|| self.protocol_checker.read().resolve_index_with_hops(receiver)).flatten();
        if let Some((contract, _)) = &expected
            && self.index_key_base(&contract.key).is_some()
        {
            return Err(TypeError::InvalidIndex {
                message: format!("index key {key} does not establish the required domain {}", contract.key).into(), span,
            });
        }
        Ok(expected)
    }
}
