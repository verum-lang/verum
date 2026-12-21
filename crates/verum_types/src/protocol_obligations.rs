//! Universal protocol obligations use declared variables and explicit assumptions.
//!
//! Inference may postpone a constraint. This boundary may not: every conditional
//! implementation used here needs evidence, and possible specializations must
//! preserve the same associated equalities under their intersection.
use super::implementation_match::{CandidateMatch, ConstraintEnvironment};
use super::{ProtocolBound, ProtocolChecker, ProtocolConstraints, ProtocolImpl, WhereClause};
use crate::{
    ty::{Substitution, Type, TypeVar},
    unify::Unifier,
};
use verum_common::{List, Map, Set, Text, ToText};

pub(super) const PROTOCOL_OBLIGATION_BUDGET: usize = 4096;

impl ProtocolChecker {
    /// Discover declaration-owned prerequisites for source loading. This does
    /// not prove the goal: the ordinary universal checker still validates all
    /// candidates, equalities, callable bounds and overlapping specializations.
    pub(crate) fn source_bound_requirements(
        &self,
        source_receiver: &Type,
        proof_receiver: &Type,
        bound: &ProtocolBound,
        environment: ConstraintEnvironment<'_>,
    ) -> Result<List<WhereClause>, Text> {
        let key = self.make_protocol_key(&bound.protocol);
        let mut requirements = List::new();
        if let Some(index) = self.impls_by_protocol.get(&key) {
            for index in index.candidates(proof_receiver, self.requires_unfiltered_type_candidates(proof_receiver)) {
                let implementation = &self.impls[index];
                if let CandidateMatch::Matched(substitution) = self.match_implementation_candidate_in_environment(
                    implementation, proof_receiver, Some(&bound.args), true, &environment,
                ) {
                    for clause in &implementation.where_clauses {
                        requirements.push(clause.try_apply_subst(&substitution)?);
                    }
                }
            }
        }
        if let Some(protocol) = self.get_protocol(&key)
            && let ProtocolConstraints::Declared {
                parameters, parameter_bounds, ..
            } = &protocol.constraints
            && parameters.len() == bound.args.len()
        {
            let substitution = protocol.constraints.application(source_receiver, &bound.args)?;
            for clause in parameter_bounds {
                requirements.push(clause.try_apply_subst(&substitution)?);
            }
            if !protocol.super_protocols.is_empty() {
                requirements.push(WhereClause {
                    // Loading an inherited witness needs the same declaring module.
                    ty: source_receiver.clone(),
                    bounds: protocol.super_protocols.iter()
                        .map(|bound| bound.try_apply_subst(&substitution))
                        .collect::<Result<List<_>, _>>()?,
                });
            }
        }
        Ok(requirements)
    }

    pub fn check_universal_bounds(
        &self,
        ty: &Type,
        bounds: &[ProtocolBound],
        assumptions: &[WhereClause],
    ) -> Result<(), Text> {
        self.check_universal_bounds_with_callables(ty, bounds, assumptions, &Default::default())
    }

    /// Prove in the declaration's complete protocol and callable environment.
    /// Callable premises retain their rigid owner identity and full contract.
    pub fn check_universal_bounds_with_callables(
        &self,
        ty: &Type,
        bounds: &[ProtocolBound],
        assumptions: &[WhereClause],
        callables: &verum_common::Map<TypeVar, Type>,
    ) -> Result<(), Text> {
        self.check_universal_bounds_in(ty, bounds, ConstraintEnvironment::new(assumptions, callables))
    }

    pub(crate) fn check_universal_bounds_in(
        &self, ty: &Type, bounds: &[ProtocolBound], environment: ConstraintEnvironment<'_>,
    ) -> Result<(), Text> {
        let mut context = Obligations::new(self, environment);
        for bound in bounds {
            context.check(ty, bound)?;
        }
        Ok(())
    }

    pub(super) fn bound_entails(&self, actual: &ProtocolBound, expected: &ProtocolBound) -> bool {
        self.paths_equal(&actual.protocol, &expected.protocol)
            && actual.is_negative == expected.is_negative
            && actual.args.len() == expected.args.len()
            && actual
                .args
                .iter()
                .zip(&expected.args)
                .all(|(a, b)| self.types_structurally_equal(a, b))
            && expected.associated_types.iter().all(|(name, expected)| {
                actual
                    .associated_types
                    .get(name)
                    .is_some_and(|actual| self.types_structurally_equal(actual, expected))
            })
    }

    /// An erased receiver supplies its declared interface, with each member's
    /// exact equality. This evidence grants no value-layout or copy permission.
    pub(super) fn dynamic_protocol_premises(
        &self,
        subject: &Type,
        remaining: &mut usize,
    ) -> Result<List<ProtocolBound>, Text> {
        if !matches!(subject, Type::DynProtocol { .. }) {
            return Ok(List::new());
        }
        let declared = self
            .object_protocol_bounds(subject)
            .ok_or_else(|| Text::from("dynamic receiver lacks a complete protocol declaration"))?;
        enum Visit {
            Enter(ProtocolBound),
            Leave(ProtocolBound),
        }
        let mut pending: List<_> = declared.into_iter().map(Visit::Enter).collect();
        let mut established = List::new();
        let mut completed: Map<Text, List<ProtocolBound>> = Map::new();
        let mut active = Set::new();
        while let Some(visit) = pending.pop() {
            let bound = match visit {
                Visit::Leave(bound) => {
                    let owner = self.make_protocol_key(&bound.protocol);
                    active.remove(&owner);
                    completed.entry(owner).or_default().push(bound.clone());
                    established.push(bound);
                    continue;
                }
                Visit::Enter(bound) => bound,
            };
            let owner = self.make_protocol_key(&bound.protocol);
            if bound.is_negative || active.contains(&owner) {
                return Err("dynamic protocol evidence has an invalid inheritance cycle".into());
            }
            if completed.get(&owner).is_some_and(|prior| {
                prior.iter().any(|prior| {
                    self.bound_entails(prior, &bound) && self.bound_entails(&bound, prior)
                })
            }) {
                continue;
            }
            if *remaining == 0 {
                return Err("dynamic protocol evidence budget exhausted".into());
            }
            *remaining -= 1;
            active.insert(owner.clone());
            let protocol = self.lookup_protocol(&bound.protocol).ok_or_else(|| {
                Text::from("dynamic protocol evidence references an unknown owner")
            })?;
            if !protocol.is_constraint() {
                return Err("a runtime context alone supplies no dynamic type bound".into());
            }
            let required = self.check_definition_object_safety(protocol).map_err(|errors| {
                if errors.iter().any(|e| {
                    matches!(
                        e,
                        crate::protocol::ObjectSafetyError::InvalidSuperProtocol { reason, .. }
                            if reason.as_str().contains("cyclic") || reason.as_str().contains("cycle")
                    )
                }) {
                    Text::from("dynamic protocol evidence has an invalid inheritance cycle")
                } else {
                    Text::from("dynamic protocol evidence requires object-safe inherited methods")
                }
            })?;
            if required
                .iter()
                .any(|name| !bound.associated_types.contains_key(name))
            {
                return Err(
                    "dynamic protocol evidence lacks a required associated equality".into(),
                );
            }
            let substitution = protocol.constraints.application(subject, &bound.args)?;
            pending.push(Visit::Leave(bound.clone()));
            for parent in &protocol.super_protocols {
                let mut parent = parent.try_apply_subst(&substitution)?;
                self.inherit_associated_equalities(subject, &bound, &mut parent)?;
                pending.push(Visit::Enter(parent));
            }
        }
        Ok(established)
    }

    /// A lexical premise can discharge a bound before concrete implementations
    /// are loaded, including inside the declaring protocol's own method header.
    pub(crate) fn bound_follows_from_assumptions(
        &self,
        subject: &Type,
        bound: &ProtocolBound,
        environment: ConstraintEnvironment<'_>,
    ) -> Result<bool, Text> {
        Obligations::new(self, environment).assumption(subject, bound)
    }

    /// Collect every proof of one applied protocol, including the equalities
    /// on inherited edges. Different paths must agree on each fixed member.
    pub(super) fn selected_assumption(
        &self, receiver: &Type, application: &ProtocolBound, environment: ConstraintEnvironment<'_>,
    ) -> Result<Option<ProtocolBound>, Text> {
        let mut selected: Option<ProtocolBound> = None;
        Obligations::new(self, environment).visit_assumptions(receiver, |subject, bound, _| {
            if self.types_structurally_equal(subject, receiver) && self.bound_entails(bound, application) {
                let selected = selected.get_or_insert_with(|| application.clone());
                for (member, value) in &bound.associated_types {
                    if let Some(prior) = selected.associated_types.get(member) {
                        if !self.types_structurally_equal(prior, value) {
                            return Err("symbolic family has conflicting associated equalities".into());
                        }
                    } else {
                        selected.associated_types.insert(member.clone(), value.clone());
                    }
                }
            }
            Ok(false)
        })?;
        Ok(selected)
    }

    pub(crate) fn projected_value_bounds(
        &self, subject: &Type, environment: ConstraintEnvironment<'_>,
    ) -> Result<List<ProtocolBound>, Text> {
        let mut obligations = Obligations::new(self, environment);
        let premises = obligations.projection_premises(subject)?;
        let mut bounds = List::new();
        for clause in premises.iter().filter(|clause| self.types_structurally_equal(&clause.ty, subject)) {
            for bound in &clause.bounds {
                if !bound.is_negative && !bounds.contains(bound) { bounds.push(bound.clone()); }
            }
        }
        Ok(bounds)
    }
}

struct Obligations<'a> {
    checker: &'a ProtocolChecker,
    environment: ConstraintEnvironment<'a>,
    active: Vec<(Type, ProtocolBound)>,
    remaining: usize,
}

impl<'a> Obligations<'a> {
    fn new(
        checker: &'a ProtocolChecker,
        environment: ConstraintEnvironment<'a>,
    ) -> Self {
        Self { checker, environment, active: Vec::new(), remaining: PROTOCOL_OBLIGATION_BUDGET }
    }
    fn same(&self, a: &Type, b: &Type) -> bool {
        self.checker.types_structurally_equal(a, b)
    }
    fn projection_premises(&mut self, ty: &Type) -> Result<std::borrow::Cow<'a, [WhereClause]>, Text> {
        // Eliminate only the projections on the goal's receiver path. Expanding
        // every associated member would diverge for protocols like Stream.Next: Stream.
        let mut path = Vec::new();
        let mut projected = ty;
        while let Some((receiver, member)) = projected.ordinary_projection() {
            self.remaining = self.remaining.checked_sub(1)
                .ok_or_else(|| Text::from("protocol projection budget exhausted"))?;
            path.push((projected, receiver, member));
            projected = receiver;
        }
        let mut assumptions = std::borrow::Cow::Borrowed(self.environment.protocols);
        for (projection, receiver, member) in path.into_iter().rev() {
            let mut environment = self.environment;
            environment.protocols = &assumptions;
            let bounds = self.checker.ordinary_projection_bounds(receiver, member, environment)?;
            if !bounds.is_empty() {
                assumptions.to_mut().push(WhereClause { ty: projection.clone(), bounds });
            }
        }
        Ok(assumptions)
    }

    fn assumption(&mut self, ty: &Type, expected: &ProtocolBound) -> Result<bool, Text> {
        let checker = self.checker;
        self.visit_assumptions(ty, |subject, actual, assumptions| {
            if checker.types_structurally_equal(subject, ty) && checker.bound_entails(actual, expected) {
                return Ok(true);
            }
            if checker.types_structurally_equal(subject, ty)
                && !actual.is_negative && !expected.is_negative
                && checker.paths_equal(&actual.protocol, &expected.protocol)
                && actual.args.len() == expected.args.len()
                && actual.args.iter().zip(&expected.args).all(|(a, b)| checker.types_structurally_equal(a, b))
            {
                let mut proved = true;
                for name in expected.associated_types.keys() {
                    let equations = checker.associated_premise_equations(
                        ty, expected, name, assumptions,
                    )?;
                    if equations.is_empty() || !equations.iter().all(|(a, b)| checker.types_structurally_equal(a, b)) {
                        proved = false;
                        break;
                    }
                }
                if proved { return Ok(true); }
            }
            Ok(false)
        })
    }

    fn visit_assumptions(
        &mut self, ty: &Type,
        mut visit: impl FnMut(&Type, &ProtocolBound, &[WhereClause]) -> Result<bool, Text>,
    ) -> Result<bool, Text> {
        let assumptions = self.projection_premises(ty)?;
        let mut pending: Vec<_> = assumptions
            .iter()
            .flat_map(|clause| {
                clause
                    .bounds
                    .iter()
                    .map(|bound| (clause.ty.clone(), bound.clone()))
            })
            .collect();
        pending.extend(self.checker.dynamic_protocol_premises(ty, &mut self.remaining)?.into_iter()
            .map(|bound| (ty.clone(), bound)));
        let mut seen: Vec<(Type, ProtocolBound)> = Vec::new();
        while let Some((subject, actual)) = pending.pop() {
            if visit(&subject, &actual, &assumptions)? { return Ok(true); }
            if actual.is_negative
                || seen.iter().any(|(prior, bound)| {
                    self.same(prior, &subject)
                        && self.checker.bound_entails(bound, &actual)
                        && self.checker.bound_entails(&actual, bound)
                })
            {
                continue;
            }
            if self.remaining == 0 {
                return Err("protocol assumption budget exhausted".into());
            }
            self.remaining -= 1;
            seen.push((subject.clone(), actual.clone()));
            let key = self.checker.make_protocol_key(&actual.protocol);
            let Some(protocol) = self.checker.get_protocol(&key) else {
                continue;
            };
            let ProtocolConstraints::Declared {
                parameters,
                parameter_bounds,
                ..
            } = &protocol.constraints
            else {
                continue;
            };
            if parameters.len() != actual.args.len() {
                continue;
            }
            let substitution = protocol.constraints.application(&subject, &actual.args)?;
            for inherited in &protocol.super_protocols {
                let mut inherited = inherited.try_apply_subst(&substitution)?;
                self.checker.inherit_associated_equalities(&subject, &actual, &mut inherited)?;
                pending.push((subject.clone(), inherited));
            }
            for clause in parameter_bounds {
                let subject = clause.ty.try_apply_subst(&substitution)?;
                for bound in &clause.bounds {
                    pending.push((subject.clone(), bound.try_apply_subst(&substitution)?));
                }
            }
        }
        Ok(false)
    }
    fn check(&mut self, ty: &Type, bound: &ProtocolBound) -> Result<(), Text> {
        if let Some(protocol) = self.checker.lookup_protocol(&bound.protocol)
            && let ProtocolConstraints::Declared { callable_bounds, .. } = &protocol.constraints
            && !callable_bounds.is_empty()
        {
            let scope = protocol.constraints.application(ty, &bound.args)?;
            self.checker.check_declared_callable_domains(callable_bounds, &scope, self.environment.callables)?;
        }
        if self.assumption(ty, bound)? {
            return Ok(());
        }
        if self.remaining == 0 || self.active.len() >= 64 {
            return Err("protocol obligation budget exhausted".into());
        }
        self.remaining -= 1;
        if self
            .active
            .iter()
            .any(|(prior_ty, prior_bound)| self.same(prior_ty, ty) && prior_bound == bound)
        {
            return Err("recursive protocol obligation has no independent evidence".into());
        }
        if bound.is_negative {
            return Err("negative universal bounds require an explicit negative assumption".into());
        }
        self.active.push((ty.clone(), bound.clone()));
        let result = self.check_implementations(ty, bound);
        self.active.pop();
        result
    }
    fn check_implementations(&mut self, ty: &Type, bound: &ProtocolBound) -> Result<(), Text> {
        let key = self.checker.make_protocol_key(&bound.protocol);
        let candidates = self
            .checker
            .impls_by_protocol
            .get(&key)
            .map(|index| index.candidates(ty, self.checker.requires_unfiltered_type_candidates(ty)))
            .unwrap_or_default();
        let mut covering = false;
        let mut first_unsatisfied = None;
        'candidate: for index in candidates {
            let implementation = &self.checker.impls[index];
            let overlap = match self.checker.match_implementation_candidate_in_environment(
                implementation,
                ty,
                Some(&bound.args),
                false,
                &self.environment,
            ) {
                CandidateMatch::Matched(substitution) => substitution,
                CandidateMatch::Disjoint => continue,
                CandidateMatch::Unknown => {
                    return Err(format!(
                        "cannot establish disjointness of a competing implementation of `{}` for `{}` while proving `{}: {}`",
                        implementation.protocol,
                        implementation.for_type.to_text(),
                        ty.to_text(),
                        bound.protocol,
                    ).into());
                }
            };
            // A fixed nominal prerequisite can rule out a blanket
            // implementation before its associated assignments are compared.
            if !bound.associated_types.is_empty() {
                for clause in &implementation.where_clauses {
                    let requirement = clause.ty.try_apply_subst(&overlap)?;
                    for prerequisite in &clause.bounds {
                        let prerequisite = prerequisite.try_apply_subst(&overlap)?;
                        if self.checker.disjoint_nominal_requirement(&requirement, &prerequisite, self.environment)? {
                            continue 'candidate;
                        }
                    }
                }
            }
            // A case that can become applicable after instantiation cannot be
            // discarded merely because its where clause is currently unknown.
            self.check_equalities(implementation, bound, &overlap)?;
            if let CandidateMatch::Matched(substitution) = self
                .checker
                .match_implementation_candidate_in_environment(implementation, ty, Some(&bound.args), true, &self.environment)
            {
                let mut evidence = self
                    .checker
                    .check_implementation_callable_bounds_in_environment(implementation, &substitution, &self.environment);
                for clause in &implementation.where_clauses {
                    if evidence.is_err() { break; }
                    let clause_ty = clause.ty.try_apply_subst(&substitution)?;
                    for required in &clause.bounds {
                        let required = required.try_apply_subst(&substitution)?;
                        evidence = self.check(&clause_ty, &required);
                        if evidence.is_err() { break; }
                    }
                }
                match evidence {
                    Ok(()) => covering = true,
                    Err(cause) => { first_unsatisfied.get_or_insert(cause); }
                }
            }
        }
        if !covering {
            let mut message = format!(
                "no implementation proves {}: {} under its declared assumptions",
                ty.to_text(),
                bound.protocol
            );
            if let Some(cause) = first_unsatisfied {
                message.push_str(" because ");
                message.push_str(&cause);
            }
            return Err(message.into());
        }
        let protocol = self
            .checker
            .get_protocol(&key)
            .ok_or_else(|| Text::from("protocol declaration is unavailable"))?;
        let ProtocolConstraints::Declared {
            parameters,
            parameter_bounds,
            ..
        } = &protocol.constraints
        else {
            return Err("protocol constraints lack their declaration-owned telescope".into());
        };
        if parameters.len() != bound.args.len() {
            return Err("protocol obligation has incomplete type arguments".into());
        }
        let substitution = protocol.constraints.application(ty, &bound.args)?;
        for clause in parameter_bounds {
            let subject = clause.ty.try_apply_subst(&substitution)?;
            for required in &clause.bounds {
                self.check(&subject, &required.try_apply_subst(&substitution)?)?;
            }
        }
        for inherited in &protocol.super_protocols {
            let mut inherited = inherited.try_apply_subst(&substitution)?;
            self.checker.inherit_associated_equalities(ty, bound, &mut inherited)?;
            self.check(ty, &inherited)?;
        }
        Ok(())
    }
    fn check_equalities(
        &self,
        implementation: &ProtocolImpl,
        bound: &ProtocolBound,
        substitution: &Substitution,
    ) -> Result<(), Text> {
        for (name, expected) in &bound.associated_types {
            let actual = if let Some(actual) = implementation.associated_types.get(name) {
                self.checker.equality_assignment(implementation, actual, substitution, self.environment)?
            } else {
                let key = self.checker.make_protocol_key(&bound.protocol);
                let protocol = self
                    .checker
                    .get_protocol(&key)
                    .ok_or_else(|| Text::from("protocol declaration is unavailable"))?;
                let ProtocolConstraints::Declared {
                    parameters,
                    ..
                } = &protocol.constraints
                else {
                    return Err("associated default lacks its declaration-owned telescope".into());
                };
                let Some(associated) = protocol.associated_types.get(name) else {
                    // The inherited obligation below checks the assignment on
                    // its actual parent implementation and instantiated key.
                    self.checker.validate_equality_member(
                        &implementation.for_type.try_apply_subst(substitution)?, bound, name,
                    )?;
                    continue;
                };
                if !associated.type_params.is_empty()
                    || parameters.len() != implementation.protocol_args.len()
                {
                    return Err("associated default requires complete declaration arguments".into());
                }
                let default = associated.default.as_ref().ok_or_else(|| {
                    Text::from(format!(
                        "implementation omits the associated type `{name}` required by an equality"
                    ))
                })?;
                let receiver = implementation.for_type.try_apply_subst(substitution)?;
                let arguments = implementation.protocol_args.iter().map(|arg| arg.try_apply_subst(substitution))
                    .collect::<Result<List<_>, _>>()?;
                let owner = protocol.constraints.application(&receiver, &arguments)?;
                default.try_apply_subst(&owner)?
            };
            let expected = expected.try_apply_subst(substitution)?;
            if !self.same(&actual, &expected) {
                return Err(format!(
                    "potential implementation of {} sets {name} = {}, expected {}",
                    bound.protocol,
                    actual.to_text(),
                    expected.to_text()
                )
                .into());
            }
        }
        Ok(())
    }
}

#[cfg(test)]
#[path = "../tests/unit/dynamic_protocol_evidence.rs"]
mod dynamic_protocol_evidence_tests;
