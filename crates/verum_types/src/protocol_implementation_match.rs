//! One rigid implementation matcher shared by proof obligations and family applications.
use super::{ProtocolChecker, ProtocolImpl, WhereClause};
use crate::ty::{Substitution, SubstitutionExt, Type};
use std::borrow::Cow;
use verum_ast::Span;
use verum_ast::method_dispatch::ReceiverKind;

/// A borrowed slice method can view fixed array storage without changing its
/// element type. An owned receiver still has to match the declaration exactly.
pub(crate) fn inherent_receiver_view<'a>(
    pattern: &Type,
    actual: &'a Type,
    receiver: Option<ReceiverKind>,
) -> Cow<'a, Type> {
    match (pattern, actual, receiver) {
        (
            Type::Slice { .. },
            Type::Array { element, .. },
            Some(ReceiverKind::SelfRef | ReceiverKind::SelfMut),
        ) => Cow::Owned(Type::Slice { element: element.clone() }),
        _ => Cow::Borrowed(actual),
    }
}

/// Checked lexical premises used by both candidate inference and final proof.
/// Candidate-owned variables may be inferred; caller declarations remain rigid.
#[derive(Clone, Copy)]
pub(crate) struct ConstraintEnvironment<'a> {
    pub protocols: &'a [WhereClause],
    pub callables: &'a verum_common::Map<crate::ty::TypeVar, Type>,
    pub local_heads: Option<&'a super::DeclarationHeads>,
    pub pending_protocol: Option<super::AssociatedDeclarationHeader<'a>>,
    nested_equalities: u8,
}

impl<'a> ConstraintEnvironment<'a> {
    pub fn new(protocols: &'a [WhereClause], callables: &'a verum_common::Map<crate::ty::TypeVar, Type>) -> Self {
        Self { protocols, callables, local_heads: None, pending_protocol: None, nested_equalities: 0 }
    }

    /// Component traversal runs on its own work queue. Only a proof of a
    /// component's conditional implementation can re-enter equality checking.
    pub(super) fn nested_equality(mut self) -> Result<Self, verum_common::Text> {
        if self.nested_equalities >= 16 {
            return Err("associated equality proof exceeds nested obligation limit".into());
        }
        self.nested_equalities += 1;
        Ok(self)
    }

    pub(crate) fn with_source_declarations(
        mut self, heads: Option<&'a super::DeclarationHeads>,
        pending_protocol: Option<super::AssociatedDeclarationHeader<'a>>,
    ) -> Self {
        self.local_heads = heads;
        self.pending_protocol = pending_protocol;
        self
    }

    /// Reachable premise owners carry their whole declared contracts. Follow
    /// protocol subjects as well as callable outputs until neither adds a
    /// variable; no variable is introduced by an implementation requirement.
    fn extend_variables(&self, variables: &mut verum_common::Set<crate::ty::TypeVar>) {
        loop {
            let before = variables.len();
            extend_callable_variables(variables, self.callables);
            for clause in self.protocols {
                if !clause.ty.free_vars().iter().all(|variable| variables.contains(variable)) { continue; }
                for bound in &clause.bounds {
                    if bound.is_negative { continue; }
                    for argument in bound.args.iter().chain(bound.associated_types.values()) {
                        variables.extend(argument.free_vars());
                    }
                }
            }
            if before == variables.len() { break; }
        }
    }
}

impl ProtocolChecker {
    /// A conditional member declared for this constructor takes precedence over
    /// implicit operations on its layout. A blanket for an unrelated protocol
    /// cannot reserve a method name on every value.
    pub(crate) fn nominal_method_bounds(
        &self,
        receiver: &Type,
        method: &verum_common::Text,
        environment: ConstraintEnvironment<'_>,
    ) -> Result<verum_common::List<super::ProtocolBound>, verum_common::Text> {
        let mut bounds = verum_common::List::new();
        let Some(actual) = self.resolve_alias_head(receiver) else { return Ok(bounds); };
        let Some(head) = super::ImplOverlapIndex::nominal_head(&actual) else { return Ok(bounds); };
        let mut indices = verum_common::List::new();
        for index in self.impls_by_protocol.values() {
            index.extend_nominal_candidates(&head, &mut indices);
        }
        indices.sort_unstable();
        for index in indices {
            let implementation = &self.impls[index];
            if !implementation.methods.contains_key(method)
                || (implementation.where_clauses.is_empty() && implementation.type_param_fn_bounds.is_empty())
                || !self.resolve_alias_head(&implementation.for_type).is_some_and(|ty|
                    super::ImplOverlapIndex::nominal_head(&ty).as_ref() == Some(&head))
            {
                continue;
            }
            let CandidateMatch::Matched(substitution) = self.match_implementation_candidate_in_environment(
                implementation, receiver, None, true, &environment,
            ) else { continue; };
            let bound = super::ProtocolBound::positive(implementation.protocol.clone(), implementation.protocol_args.clone())
                .try_apply_subst(&substitution)?;
            if !bounds.contains(&bound) {
                bounds.push(bound);
            }
        }
        Ok(bounds)
    }

    /// Applicability of the selected inherent declaration. This is a private
    /// inference probe, not evidence for its callable or protocol conditions;
    /// the selected call still discharges those in the caller's inference frame.
    pub(crate) fn inherent_receiver_matches(
        &self,
        scheme: &crate::context::TypeScheme,
        actual: &Type,
        mut rigid_variables: verum_common::Map<crate::TypeVar, crate::unify::RigidVar>,
    ) -> bool {
        let Some(declaration) = &scheme.impl_self_type else {
            // A callable signature alone does not establish an implementation
            // receiver. Argument coercion cannot recover missing evidence.
            return false;
        };
        if declaration.has_value_inference() { return false; }
        let Ok(instance) = scheme.try_instantiate() else { return false; };
        let Some(pattern) = &instance.impl_self_type else { return false; };
        let Some(resolved) = self.resolve_alias_head(actual) else { return false; };
        let mut actual = resolved.as_ref();
        // Reading or consuming a refined value can use its carrier's operations.
        // A mutable receiver could store a value outside the original predicate.
        // Generic and refined receiver patterns still match the actual type.
        if matches!(scheme.receiver_kind, Some(verum_ast::method_dispatch::ReceiverKind::SelfRef
            | verum_ast::method_dispatch::ReceiverKind::SelfValue))
            && self.resolve_alias_head(pattern).is_some_and(|pattern|
                !matches!(pattern.as_ref(), Type::Refined { .. } | Type::Var(_)))
        {
            while let Type::Refined { base, .. } = actual { actual = base; }
        }
        for variable in pattern.free_vars() {
            if !instance.fresh_vars.contains(&variable) {
                rigid_variables.entry(variable).or_insert_with(|| crate::unify::RigidVar {
                    name: format!("parameter{}", variable.id()).into(),
                    bounded: false,
                    fn_bound: None,
                });
            }
        }
        let actual = inherent_receiver_view(pattern, actual, scheme.receiver_kind);
        let Some((matcher, pattern, actual)) = self.receiver_matcher(
            pattern, actual.as_ref(), rigid_variables,
        ) else { return false; };
        if !self.matched_receiver_is_exact(&matcher, &pattern, &actual) { return false; }
        let receiver_values = pattern.value_ids();
        instance.value_parameters.iter()
            .filter(|parameter| matches!(parameter,
                Type::Meta { value: crate::ty::ValueTerm::Inference(id), .. }
                    if receiver_values.contains(id)))
            .all(|parameter| matched_value_domain(&matcher, parameter))
    }

    /// Shared first step for inherent and protocol implementation candidates.
    /// Only declared binders have been freshened by the caller. Captures and
    /// lexical parameters keep their identities, aliases come from this registry,
    /// and probing cannot change the caller's substitutions or obligations.
    fn receiver_matcher(
        &self,
        pattern: &Type,
        actual: &Type,
        rigid_variables: verum_common::Map<crate::TypeVar, crate::unify::RigidVar>,
    ) -> Option<(crate::Unifier, Type, Type)> {
        let mut matcher = self.fresh_proof_matcher();
        matcher.exit_rigid_scope(rigid_variables);
        let pattern = self.resolve_alias_head(pattern)?.into_owned();
        let actual = self.resolve_alias_head(actual)?.into_owned();
        if !self.resolved_heads_equal(&pattern, &actual) {
            matcher.unify(&pattern, &actual, Span::default()).ok()?;
        }
        Some((matcher, pattern, actual))
    }

    fn matched_receiver_is_exact(
        &self, matcher: &crate::Unifier, pattern: &Type, actual: &Type,
    ) -> bool {
        let (Ok(pattern), Ok(actual)) = (
            matcher.try_apply(pattern, Span::default()),
            matcher.try_apply(actual, Span::default()),
        ) else { return false; };
        self.types_structurally_equal(&pattern, &actual)
    }

    pub(crate) fn instantiate_applicable_implementation(
        &self,
        implementation: &ProtocolImpl,
        ty: &Type,
        args: Option<&[Type]>,
    ) -> Option<Substitution> {
        self.instantiate_applicable_implementation_in_environment(
            implementation, ty, args, ConstraintEnvironment::new(&[], &Default::default()),
        )
    }

    pub(super) fn instantiate_applicable_implementation_in_environment(
        &self,
        implementation: &ProtocolImpl,
        ty: &Type,
        args: Option<&[Type]>,
        environment: ConstraintEnvironment<'_>,
    ) -> Option<Substitution> {
        let CandidateMatch::Matched(substitution) =
            self.match_implementation_candidate_in_environment(implementation, ty, args, true, &environment)
        else {
            return None;
        };
        self.check_implementation_callable_bounds_in_environment(implementation, &substitution, &environment)
            .ok()?;
        for clause in &implementation.where_clauses {
            let subject = clause.ty.try_apply_subst(&substitution).ok()?;
            let bounds = clause
                .bounds
                .iter()
                .map(|bound| bound.try_apply_subst(&substitution))
                .collect::<Result<verum_common::List<_>, _>>()
                .ok()?;
            // A closed goal uses the concrete implementation registry, including
            // its negative-bound rules. A caller parameter must instead satisfy
            // every condition in its declared lexical proof environment.
            let universal = !subject.free_vars().is_empty() || bounds.iter().any(|bound| {
                bound.args.iter().chain(bound.associated_types.values())
                    .any(|argument| !argument.free_vars().is_empty())
            });
            if universal {
                self.check_universal_bounds_in(&subject, &bounds, environment).ok()?;
            } else {
                self.check_bounds(&subject, &bounds).ok()?;
            }
        }
        Some(substitution)
    }

    /// Each matching cleanup/copy head contributes a conjunction of premises.
    /// Both declarations' binders are instantiated by the same head match.
    pub(crate) fn resource_overlap_premises(
        &self, receiver: &Type, required: &super::ProtocolBound, environment: ConstraintEnvironment<'_>,
    ) -> Result<verum_common::List<verum_common::List<WhereClause>>, verum_common::Text> {
        let mut alternatives = verum_common::List::new();
        let key = self.make_protocol_key(&required.protocol);
        let Some(index) = self.impls_by_protocol.get(&key) else { return Ok(alternatives); };
        let mut remaining = 4096usize;
        for candidate in index.candidates(receiver, self.requires_unfiltered_type_candidates(receiver)) {
            let declaration = &self.impls[candidate];
            match self.match_implementation_candidate_in_environment(
                declaration, receiver, Some(&required.args), false, &environment,
            ) {
                CandidateMatch::Disjoint => continue,
                CandidateMatch::Unknown => return Ok(verum_common::List::from_single(verum_common::List::new())),
                CandidateMatch::Matched(substitution) => {
                    let mut clauses = verum_common::List::new();
                    for premise in environment.protocols.iter().chain(&declaration.where_clauses) {
                        remaining = remaining.checked_sub(1 + premise.bounds.len())
                            .ok_or_else(|| verum_common::Text::from("resource applicability proof budget exhausted"))?;
                        clauses.push(premise.try_apply_subst(&substitution)?);
                    }
                    if clauses.is_empty() { return Ok(verum_common::List::from_single(clauses)); }
                    alternatives.push(clauses);
                }
            }
        }
        Ok(alternatives)
    }

    pub(super) fn match_implementation_candidate(
        &self,
        implementation: &ProtocolImpl,
        ty: &Type,
        args: Option<&[Type]>,
        rigid: bool,
    ) -> CandidateMatch {
        self.match_implementation_candidate_in_environment(implementation, ty, args, rigid, &ConstraintEnvironment::new(&[], &Default::default()))
    }

    pub(super) fn match_implementation_candidate_in_environment(
        &self,
        implementation: &ProtocolImpl,
        ty: &Type,
        args: Option<&[Type]>,
        rigid: bool,
        environment: &ConstraintEnvironment<'_>,
    ) -> CandidateMatch {
        // A declaration parameter is rigid until its own telescope instantiates
        // it. An inference hole in a declared head has no such authority. A
        // proof query likewise cannot choose its missing value from a candidate.
        if implementation.for_type.has_value_inference()
            || implementation
                .protocol_args
                .iter()
                .any(Type::has_value_inference)
            || (rigid
                && (ty.has_value_inference()
                    || args.is_some_and(|args| args.iter().any(Type::has_value_inference))))
        {
            return CandidateMatch::Unknown;
        }
        let heads = HeadComparison { checker: self, local: environment.local_heads };
        if args.is_some_and(|args| implementation.protocol_args.len() != args.len())
            || heads.disjoint(&implementation.for_type, ty)
            || args.is_some_and(|args| {
                implementation
                    .protocol_args
                    .iter()
                    .zip(args)
                    .any(|(a, b)| heads.disjoint(a, b))
            })
        {
            return CandidateMatch::Disjoint;
        }
        match self.try_match_candidate(implementation, ty, args, rigid, environment) {
            Some(substitution) => CandidateMatch::Matched(substitution),
            None if heads.repeated_head_is_disjoint(implementation, ty, args) => CandidateMatch::Disjoint,
            None => CandidateMatch::Unknown,
        }
    }
    fn try_match_candidate(
        &self,
        implementation: &ProtocolImpl,
        ty: &Type,
        args: Option<&[Type]>,
        rigid: bool,
        environment: &ConstraintEnvironment<'_>,
    ) -> Option<Substitution> {
        let mut variables = implementation.for_type.free_vars();
        for ty in &implementation.protocol_args {
            variables.extend(ty.free_vars());
        }
        for ty in implementation.associated_types.values() {
            variables.extend(ty.free_owner_variables());
        }
        for clause in &implementation.where_clauses {
            variables.extend(clause.ty.free_vars());
            for bound in &clause.bounds {
                for ty in bound.args.iter().chain(bound.associated_types.values()) {
                    variables.extend(ty.free_vars());
                }
            }
        }
        for (variable, bound) in &implementation.type_param_fn_bounds {
            variables.insert(*variable);
            variables.extend(bound.free_vars());
        }
        let fresh = crate::context::instantiate_binders(&implementation.parameters, &[]).ok()?;
        // Free variables absent from the declared telescope are rigid captures,
        // never implicit quantifiers. Only owned binders receive fresh holes.
        variables.retain(|variable| !fresh.contains_key(variable));
        if rigid {
            variables.extend(ty.free_vars());
            for argument in args.into_iter().flatten() {
                variables.extend(argument.free_vars());
            }
        }
        if rigid {
            for clause in environment.protocols {
                variables.extend(clause.ty.free_vars());
                for bound in &clause.bounds {
                    for argument in bound.args.iter().chain(bound.associated_types.values()) {
                        variables.extend(argument.free_vars());
                    }
                }
            }
            environment.extend_variables(&mut variables);
        }
        let rigid_variables = variables.into_iter().map(|variable| (
            variable,
            crate::unify::RigidVar {
                name: format!("parameter{}", variable.id()).into(),
                bounded: false,
                fn_bound: None,
            },
        )).collect();
        let pattern = implementation.for_type.try_apply_subst(&fresh).ok()?;
        let (mut matcher, pattern, actual) =
            self.receiver_matcher(&pattern, ty, rigid_variables)?;
        let ty = &actual;
        for (pattern, actual) in implementation
            .protocol_args
            .iter()
            .zip(args.into_iter().flatten())
        {
            let pattern = pattern.try_apply_subst(&fresh).ok()?;
            if !self.types_structurally_equal(&pattern, actual) {
                matcher.unify(&pattern, actual, Span::default()).ok()?;
            }
        }
        // Callable and associated equations share a worklist: either can
        // determine an owner needed by the other. Only actual premises supply
        // equations; the final proof still checks every implementation bound.
        let fresh_type_holes: verum_common::Set<_> =
            fresh.values().flat_map(Type::free_vars).collect();
        let mut pending_callables: Vec<_> = implementation.type_param_fn_bounds.iter().collect();
        let mut pending_equalities = Vec::new();
        for clause in &implementation.where_clauses {
            let subject = clause.ty.try_apply_subst(&fresh).ok()?;
            for bound in &clause.bounds {
                if bound.is_negative { continue; }
                let bound = bound.try_apply_subst(&fresh).ok()?;
                for name in bound.associated_types.keys() {
                    pending_equalities.push((subject.clone(), bound.clone(), name.clone()));
                }
            }
        }
        loop {
            let before = pending_callables.len() + pending_equalities.len();
            let mut blocked = Vec::new();
            for (owner, bound) in pending_callables {
                let actual = matcher.try_apply(
                    &Type::Var(*owner).try_apply_subst(&fresh).ok()?, Span::default(),
                ).ok()?;
                let Some(actual) = callable_contract(&actual, environment.callables) else {
                    blocked.push((owner, bound));
                    continue;
                };
                let required = if bound.contains_type(|ty| ty.ordinary_projection().is_some()) {
                    let owners = fresh.compose(matcher.get_substitution()).ok()?;
                    let applied = bound.try_apply_subst(&owners).ok()?;
                    if applied.contains_type(|ty| {
                        ty.ordinary_projection().is_some_and(|(subject, _)| {
                            subject.free_vars().iter().any(|var| fresh_type_holes.contains(var))
                        })
                    }) {
                        // A declared equality can determine this owner on the next pass.
                        blocked.push((owner, bound));
                        continue;
                    }
                    self.implementation_callable_type(bound, &owners, implementation, *environment)
                        .ok()?
                } else {
                    bound.try_apply_subst(&fresh).ok()?
                };
                let (
                    Type::Function { params: actual_params, return_type: actual_result, .. },
                    Type::Function { params: required_params, return_type: required_result, .. },
                ) = (actual, &required) else { return None; };
                if actual_params.len() != required_params.len() { return None; }
                for (required, actual) in required_params.iter().zip(actual_params)
                    .chain(std::iter::once((required_result.as_ref(), actual_result.as_ref())))
                {
                    matcher.unify(required, actual, Span::default()).ok()?;
                }
            }
            pending_callables = blocked;
            let mut blocked = Vec::new();
            for (subject, bound, name) in pending_equalities {
                let actual_subject = matcher.try_apply(&subject, Span::default()).ok()?;
                if actual_subject.free_vars().iter().any(|var| fresh_type_holes.contains(var)) {
                    blocked.push((subject, bound, name));
                    continue;
                }
                let required = bound.try_apply_subst(matcher.get_substitution()).ok()?;
                let mut equations = self.associated_premise_equations(
                    &actual_subject, &required, &name, environment.protocols,
                ).ok()?;
                let value = required.associated_types.get(&name)?;
                if equations.is_empty()
                    && value.free_vars().iter().any(|variable| fresh_type_holes.contains(variable))
                    && actual_subject.free_vars().is_empty()
                    && !actual_subject.has_value_inference()
                    && required.args.iter().all(|arg| arg.free_vars().is_empty() && !arg.has_value_inference())
                {
                    // This binder occurs in an equality, outside the implementation head.
                    // Only the selected declaration can fix it for a concrete receiver.
                    let owner = super::ProtocolBound::positive(required.protocol.clone(), required.args.clone());
                    let application = self.resolve_owned_associated_family_in(
                        &actual_subject, &owner, &name, &[], environment.nested_equality().ok()?,
                    ).ok()?;
                    if let Some(application) = application {
                        equations.push((value.clone(), application.result));
                    }
                }
                if equations.is_empty() {
                    blocked.push((subject, bound, name));
                    continue;
                }
                for (required, actual) in equations {
                    matcher.unify(&required, &actual, Span::default()).ok()?;
                    if !self.types_structurally_equal(
                        &matcher.try_apply(&required, Span::default()).ok()?,
                        &matcher.try_apply(&actual, Span::default()).ok()?,
                    ) { return None; }
                }
            }
            pending_equalities = blocked;
            if pending_callables.len() + pending_equalities.len() == before { break; }
        }
        if !pending_callables.is_empty() { return None; }
        // Each value domain belongs to the declaration, not to the inferred
        // argument. Keep it while applying the selected substitution.
        for parameter in &implementation.parameters {
            let crate::context::GenericBinder::Value(parameter) = parameter else {
                continue;
            };
            let required = parameter.try_apply_subst(&fresh).ok()?;
            if !matched_value_domain(&matcher, &required) { return None; }
        }
        // Unification also serves inference/coercion. A proof match additionally
        // requires exact equality after substitution, so coercions are not evidence.
        if !self.matched_receiver_is_exact(&matcher, &pattern, ty) { return None; }
        for (pattern, actual) in implementation
            .protocol_args
            .iter()
            .zip(args.into_iter().flatten())
        {
            if !self.types_structurally_equal(
                &matcher
                    .try_apply(&pattern.try_apply_subst(&fresh).ok()?, Span::default())
                    .ok()?,
                &matcher.try_apply(actual, Span::default()).ok()?,
            ) {
                return None;
            }
        }
        let mut substitution = matcher.get_substitution().clone();
        for (variable, fresh_variable) in &fresh {
            let argument = matcher.try_apply(fresh_variable, Span::default()).ok()?;
            if argument
                .free_vars()
                .iter()
                .any(|variable| fresh_type_holes.contains(variable))
            {
                // The head and declared premise equations did not determine
                // this parameter. It cannot escape as an arbitrary output type.
                return None;
            }
            substitution.insert(*variable, argument);
        }
        for (variable, fresh_variable) in &fresh.value_bindings {
            substitution.value_bindings.insert(
                *variable,
                matcher.try_apply(fresh_variable, Span::default()).ok()?,
            );
        }
        Some(substitution)
    }
}

/// Retain the declaration's scalar sort and domain after inference; a value
/// payload or runtime base type alone cannot establish a const argument.
fn matched_value_domain(matcher: &crate::Unifier, parameter: &Type) -> bool {
    let Ok(actual) = matcher.try_apply(parameter, Span::default()) else { return false; };
    let mut required = parameter.clone();
    let Type::Meta { ty, .. } = &mut required else { return false; };
    let Ok(domain) = matcher.try_apply(ty, Span::default()) else { return false; };
    **ty = domain;
    crate::value_parameter_domain::argument_satisfies_domain(&required, &actual, Type::clone)
}

/// Failure to elaborate a match is not evidence that two domains are disjoint.
pub(super) enum CandidateMatch {
    Matched(Substitution),
    Disjoint,
    Unknown,
}

struct HeadComparison<'a> {
    checker: &'a ProtocolChecker,
    local: Option<&'a super::DeclarationHeads>,
}

impl HeadComparison<'_> {
    fn disjoint(&self, a: &Type, b: &Type) -> bool {
        self.compare(a, b, &mut |_, _| false)
    }

    /// All occurrences of a quantified implementation parameter must denote one
    /// type. A clash between two closed occurrences is evidence even when each
    /// receiver or argument, considered on its own, could match the implementation.
    fn repeated_head_is_disjoint(
        &self, implementation: &ProtocolImpl, receiver: &Type, args: Option<&[Type]>,
    ) -> bool {
        let mut known = verum_common::Map::<crate::TypeVar, Type>::new();
        let mut observe = |variable, actual: &Type| {
            if !implementation.parameters.contains(&crate::context::GenericBinder::Type(variable))
                || actual.has_value_inference() || !actual.free_vars().is_empty()
            {
                return false;
            }
            if let Some(prior) = known.get(&variable) {
                return self.disjoint(prior, actual);
            }
            known.insert(variable, actual.clone());
            false
        };
        std::iter::once((&implementation.for_type, receiver))
            .chain(implementation.protocol_args.iter().zip(args.into_iter().flatten()))
            .any(|(pattern, actual)| self.compare(pattern, actual, &mut observe))
    }

    fn compare(
        &self,
        a: &Type,
        b: &Type,
        observe: &mut impl FnMut(crate::TypeVar, &Type) -> bool,
    ) -> bool {
        let checker = self.checker;
        let (Some(left), Some(right)) = (checker.resolve_alias_head(a), checker.resolve_alias_head(b))
        else { return false };
        let (a, b) = (left.as_ref(), right.as_ref());
        if let Type::Var(variable) = a { return observe(*variable, b); }
        if checker.resolved_heads_equal(a, b) {
            return false;
        }
        if checker.declared_heads_are_disjoint_in(a, b, self.local) { return true; }
        if let Some(compatible) = ProtocolChecker::compare_reference_applications(a, b,
            |left, right| !self.compare(left, right, observe))
        { return !compatible; }
        if let Some(overlap) = ProtocolChecker::sequence_heads_overlap(a, b,
            |left, right| !self.compare(left, right, observe))
        { return !overlap; }
        match (a, b) {
            (Type::Named { path: a, args: aa }, Type::Named { path: b, args: ba }) => {
                !checker.paths_equal(a, b)
                    || aa.len() != ba.len()
                    || aa
                        .iter()
                        .zip(ba)
                        .any(|(a, b)| self.compare(a, b, observe))
            }

            (Type::Generic { name: a, args: aa }, Type::Generic { name: b, args: ba })
                if !a.starts_with("::") && !b.starts_with("::") =>
            {
                a != b
                    || aa.len() != ba.len()
                    || aa
                        .iter()
                        .zip(ba)
                        .any(|(a, b)| self.compare(a, b, observe))
            }
            (
                Type::Function { params: a, return_type: ar, .. },
                Type::Function { params: b, return_type: br, .. },
            ) => a.len() != b.len()
                || a.iter().zip(b).any(|(a, b)| self.compare(a, b, observe))
                || self.compare(ar, br, observe),
            (Type::Function { .. }, Type::Record(_) | Type::Variant(_) | Type::Tuple(_))
            | (Type::Record(_) | Type::Variant(_) | Type::Tuple(_), Type::Function { .. }) => true,
            (Type::Tuple(a), Type::Tuple(b)) => {
                a.len() != b.len()
                    || a.iter()
                        .zip(b)
                        .any(|(a, b)| self.compare(a, b, observe))
            }
            (
                Type::Unit | Type::Bool | Type::Int | Type::Float | Type::Char | Type::Text,
                Type::Unit | Type::Bool | Type::Int | Type::Float | Type::Char | Type::Text,
            ) => a != b,
            _ => false,
        }
    }
}

impl ProtocolChecker {
    fn callable_value_domains_match(&self, actual: &Type, required: &Type) -> bool {
        let (
            Type::Function { params: actual_params, return_type: actual_result, .. },
            Type::Function { params: required_params, return_type: required_result, .. },
        ) = (actual, required) else {
            return false;
        };
        // Value coercions require an explicit callable adapter.
        actual_params.len() == required_params.len()
            && actual_params.iter().zip(required_params).all(|(a, b)| self.types_structurally_equal(a, b))
            && self.types_structurally_equal(actual_result, required_result)
    }

    /// Establish the protocol parameter's callable domain under rigid caller premises.
    pub(crate) fn check_declared_callable_domains(
        &self,
        requirements: &[(Type, Type)],
        scope: &Substitution,
        premises: &verum_common::Map<crate::ty::TypeVar, Type>,
    ) -> Result<(), verum_common::Text> {
        for (subject, required) in requirements {
            let subject = subject.try_apply_subst(scope)?;
            let required = required.try_apply_subst(scope)?;
            let actual = callable_contract(&subject, premises).ok_or_else(||
                verum_common::Text::from("protocol argument lacks its declared callable contract")
            )?;
            if !self.callable_value_domains_match(actual, &required)
                || !crate::subtype::Subtyping::new().is_subtype(actual, &required)
            {
                return Err("protocol argument does not establish its declared callable contract".into());
            }
        }
        Ok(())
    }

    /// Head matching does not prove an implementation's callable conditions.
    /// This judgment uses resolved contracts; it never infers a missing owner.
    pub(super) fn check_implementation_callable_bounds_in_environment(
        &self,
        implementation: &ProtocolImpl,
        substitution: &Substitution,
        environment: &ConstraintEnvironment<'_>,
    ) -> Result<(), verum_common::Text> {
        let mut permitted = implementation
            .for_type
            .try_apply_subst(substitution)?
            .free_vars();
        for argument in &implementation.protocol_args {
            permitted.extend(argument.try_apply_subst(substitution)?.free_vars());
        }
        environment.extend_variables(&mut permitted);
        for (variable, requirement) in &implementation.type_param_fn_bounds {
            let actual = Type::Var(*variable).try_apply_subst(substitution)?;
            let actual = callable_contract(&actual, environment.callables).ok_or_else(||
                verum_common::Text::from("callable implementation condition has no declared function evidence"))?;
            let required = self.implementation_callable_type(
                requirement, substitution, implementation, *environment,
            )?;
            if !matches!(actual, Type::Function { .. })
                || !matches!(required, Type::Function { .. })
            {
                return Err(
                    "callable implementation condition lacks a resolved function contract".into(),
                );
            }
            if actual
                .free_vars()
                .iter()
                .chain(required.free_vars().iter())
                .any(|variable| !permitted.contains(variable))
            {
                return Err(
                    "callable implementation condition contains an undetermined owner variable"
                        .into(),
                );
            }
            if !self.callable_value_domains_match(actual, &required) {
                return Err(
                    "callable implementation condition requires an unproved value conversion"
                        .into(),
                );
            }
            if !crate::subtype::Subtyping::new().is_subtype(actual, &required) {
                return Err(
                    "callable implementation condition is not established by its actual contract"
                        .into(),
                );
            }
        }
        Ok(())
    }
}

/// A callable premise describes operations on its owner, not equality of the
/// owner's representation with a function value. Resolve only an exact bound
/// variable, without specializing the variable or following spelling aliases.
fn callable_contract<'a>(actual: &'a Type, premises: &'a verum_common::Map<crate::ty::TypeVar, Type>) -> Option<&'a Type> {
    match actual {
        Type::Function { .. } => Some(actual),
        Type::Var(variable) => premises.get(variable).filter(|ty| matches!(ty, Type::Function { .. })),
        _ => None,
    }
}

/// Follow only contracts owned by reachable declaration variables. The visited
/// set bounds cyclic/higher-order premises and preserves every caller variable
/// as rigid evidence, including outputs absent from the nominal receiver head.
fn extend_callable_variables(
    variables: &mut verum_common::Set<crate::ty::TypeVar>,
    premises: &verum_common::Map<crate::ty::TypeVar, Type>,
) {
    let mut pending: Vec<_> = variables.iter().copied().collect();
    while let Some(variable) = pending.pop() {
        if let Some(contract) = premises.get(&variable) {
            for dependency in contract.free_vars() {
                if variables.insert(dependency) { pending.push(dependency); }
            }
        }
    }
}

#[cfg(test)]
#[path = "../tests/unit/inherent_receiver_matcher.rs"]
mod inherent_receiver_matcher_tests;
