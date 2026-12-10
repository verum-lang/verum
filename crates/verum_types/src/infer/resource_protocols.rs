//! Source-level `Copy` and `Drop` apply to disjoint storage under their declared prerequisites.
use super::{TypeChecker, structural_clone::StructuralUse};
use crate::{
    Result, TypeError,
    protocol::{ProtocolBound, WhereClause},
    ty::{Type, TypeVar},
};
use verum_ast::Span;
use verum_common::{List, Map, Set, Text, well_known_types::WellKnownProtocol};

impl TypeChecker {
    pub(super) fn resource_protocol_role(identity: &str) -> Option<WellKnownProtocol> {
        let (owner, name) = identity.rsplit_once('.')?;
        let role = WellKnownProtocol::from_name(name)?;
        (matches!(role, WellKnownProtocol::Copy | WellKnownProtocol::Drop)
            && role.canonical_archive_modules().first() == Some(&owner))
        .then_some(role)
    }

    fn resource_bound(role: WellKnownProtocol) -> ProtocolBound {
        let owner = role.canonical_archive_modules()[0];
        let name = verum_common::qualified_name::qualify_module_name(owner, role.as_str());
        ProtocolBound::simple(Self::text_to_path(&name))
    }

    /// A rigid source parameter can carry shared loans even when its Copy
    /// witness guarantees that duplicating the value needs no exclusive loan.
    pub(super) fn parameter_has_copy_bound(&self, ty: &Type) -> bool {
        let Type::Var(var) = ty else { return false; };
        if !self.unifier.is_rigid(*var) { return false; }
        let Some(bounds) = self.type_var_bounds.get(var) else { return false; };
        let premise = WhereClause { ty: ty.clone(), bounds: bounds.clone() };
        self.protocol_checker.read().bound_follows_from_assumptions(
            ty,
            &Self::resource_bound(WellKnownProtocol::Copy),
            self.source_type_registration.proof_environment(std::slice::from_ref(&premise), &Map::new()),
        ).unwrap_or(false)
    }

    fn resource_nominal_key(&self, receiver: &Type) -> Option<Text> {
        self.conversion_nominal_head(receiver).map(|(name, _)| {
            if name.contains(".") {
                name
            } else {
                self.declared_type_key(&name)
            }
        })
    }

    pub(super) fn check_resource_protocol_declaration(
        &mut self,
        identity: &Text,
        receiver: &Type,
        assumptions: &[WhereClause],
        callables: &Map<TypeVar, Type>,
        span: Span,
    ) -> Result<()> {
        match Self::resource_protocol_role(identity) {
            Some(WellKnownProtocol::Copy) => {
                self.check_copy_witness(receiver, assumptions, callables, span)
            }
            Some(WellKnownProtocol::Drop) => {
                self.check_drop_witness(receiver, assumptions, callables, span)
            }
            _ => Ok(()),
        }
    }

    /// A marker for implicit duplication can only describe independently
    /// duplicable storage. Its own implementation is not evidence for a
    /// generic field or for any nested owner's cleanup operation.
    fn check_copy_witness(
        &mut self,
        receiver: &Type,
        assumptions: &[WhereClause],
        callables: &Map<TypeVar, Type>,
        span: Span,
    ) -> Result<()> {
        let copy = Self::resource_bound(WellKnownProtocol::Copy);
        let drop = Self::resource_bound(WellKnownProtocol::Drop);
        let mut permitted = Set::new();
        for variable in receiver.free_vars() {
            if self
                .prove_associated_bounds(
                    &Type::Var(variable),
                    std::slice::from_ref(&copy),
                    assumptions,
                    callables,
                    span,
                )
                .is_ok()
            {
                permitted.insert(variable);
            }
        }
        let refuse = |reason: Text| TypeError::OtherWithCodeSpanned {
            code: "E405".into(),
            msg: format!("cannot implement Copy for `{receiver}`: {reason}").into(),
            span,
        };
        if let Some(key) = self.resource_nominal_key(receiver)
            && self.ctx.lookup_type(&key).is_none()
            && self.ctx.lookup_type(&format!("__struct_fields_{key}")).is_none()
            && let Some(metadata) = self.core_metadata.clone()
            && let Some(desc) = Self::metadata_type_with_declaring_key(&metadata, &key)
        {
            self.register_metadata_resource_discipline(desc);
            if desc.source_declaration.is_some() {
                self.register_metadata_source_type(&key, desc);
            } else {
                let ty = self.type_descriptor_to_type(desc);
                self.ctx.define_type(key, ty);
            }
        }
        let mut owners = List::new();
        self.check_resource_layout(
            receiver,
            StructuralUse::CopyWitness,
            Some(&permitted),
            Some(&mut owners),
        )
        .map_err(&refuse)?;
        for (ty, key) in owners {
            if self.resource_implementations_may_overlap(
                &ty,
                Some(&key),
                &drop,
                assumptions,
                callables,
                span,
            )? {
                return Err(refuse(
                    format!("owned component `{ty}` can have a declared Drop implementation")
                        .into(),
                ));
            }
        }
        Ok(())
    }

    /// Check the other direction as well. A concrete `Drop for Wrapper<Int>`
    /// can overlap a generic `Copy for Wrapper<T>` precisely when its actual
    /// component meets the Copy implementation's own premises.
    fn check_drop_witness(
        &mut self,
        receiver: &Type,
        assumptions: &[WhereClause],
        callables: &Map<TypeVar, Type>,
        span: Span,
    ) -> Result<()> {
        let copy = Self::resource_bound(WellKnownProtocol::Copy);
        let key = self.resource_nominal_key(receiver);
        if self.resource_implementations_may_overlap(
            receiver,
            key.as_ref(),
            &copy,
            assumptions,
            callables,
            span,
        )? {
            return Err(TypeError::OtherWithCodeSpanned {
                code: "E405".into(),
                msg: format!(
                    "cannot implement Drop for `{receiver}`: the same storage implements Copy"
                )
                .into(),
                span,
            });
        }
        Ok(())
    }

    fn resource_implementations_may_overlap(
        &mut self,
        ty: &Type,
        key: Option<&Text>,
        required: &ProtocolBound,
        assumptions: &[WhereClause],
        callables: &Map<TypeVar, Type>,
        span: Span,
    ) -> Result<bool> {
        self.load_resource_implementations(ty, key, required, assumptions, callables, span)?;
        let expanded = self.staged_proof_receiver(ty, span)?;
        let fail = |msg| TypeError::OtherWithCodeSpanned {
            code: "E405".into(),
            msg,
            span,
        };
        let alternatives = self
            .protocol_checker
            .read()
            .resource_overlap_premises(
                expanded.as_ref().unwrap_or(ty),
                required,
                self.source_type_registration
                    .proof_environment(assumptions, callables),
            )
            .map_err(fail)?;
        for clauses in alternatives {
            let mut disjoint = false;
            'requirements: for clause in &clauses {
                for bound in &clause.bounds {
                    let mut opposite = bound.clone();
                    opposite.is_negative = !opposite.is_negative;
                    let closed = clause.ty.free_vars().is_empty()
                        && bound
                            .args
                            .iter()
                            .chain(bound.associated_types.values())
                            .all(|ty| ty.free_vars().is_empty());
                    if closed {
                        self.load_protocol_bound_sources(
                            &clause.ty,
                            std::slice::from_ref(bound),
                            &[],
                            callables,
                            span,
                        )?;
                        // A known cleanup excludes a Copy prerequisite even when another
                        // protocol inherits Copy, making open-world negation undecidable.
                        if !bound.is_negative
                            && Self::resource_protocol_role(&self.path_to_string(&bound.protocol))
                                == Some(WellKnownProtocol::Copy)
                        {
                            let drop = Self::resource_bound(WellKnownProtocol::Drop);
                            let key = self.resource_nominal_key(&clause.ty);
                            self.load_resource_implementations(
                                &clause.ty,
                                key.as_ref(),
                                &drop,
                                &[],
                                callables,
                                span,
                            )?;
                            let expanded = self.staged_proof_receiver(&clause.ty, span)?;
                            if self
                                .protocol_checker
                                .read()
                                .check_universal_bounds_in(
                                    expanded.as_ref().unwrap_or(&clause.ty),
                                    std::slice::from_ref(&drop),
                                    self.source_type_registration
                                        .proof_environment(&[], callables),
                                )
                                .is_ok()
                            {
                                disjoint = true;
                                break 'requirements;
                            }
                        }
                    }
                    let registry = self.protocol_checker.read();
                    let environment = self
                        .source_type_registration
                        .proof_environment(&clauses, callables);
                    if registry
                        .check_universal_bounds_in(
                            &clause.ty,
                            std::slice::from_ref(&opposite),
                            environment,
                        )
                        .is_ok()
                        || (closed
                            && !bound.is_negative
                            && registry.concrete_negative_bound(&clause.ty, bound)
                                == crate::specialization_selection::NegativeBoundResult::Satisfied)
                    {
                        disjoint = true;
                        break 'requirements;
                    }
                }
            }
            if !disjoint {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn load_resource_implementations(
        &mut self,
        ty: &Type,
        key: Option<&Text>,
        required: &ProtocolBound,
        assumptions: &[WhereClause],
        callables: &Map<TypeVar, Type>,
        span: Span,
    ) -> Result<()> {
        // The currently checked source can be an editor buffer or client
        // outside the import registry. Its own later implementation is visible.
        if let Some((owner, name)) = key.and_then(|key| key.rsplit_once('.'))
            && let Some((_, module)) = self
                .source_type_registration
                .local_declarations
                .iter()
                .rev()
                .find(|(path, _)| path.as_str() == owner)
                .cloned()
        {
            let protocol = self.path_to_string(&required.protocol);
            self.import_impl_blocks_for_type_in_module_selected(
                &module,
                name,
                owner,
                Some(&protocol),
            )?;
        }
        self.load_protocol_bound_sources(
            ty,
            std::slice::from_ref(required),
            assumptions,
            callables,
            span,
        )
    }
}
