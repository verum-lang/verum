use crate::decl::FunctionDecl;
use crate::ty::{
    ConsumedApplicationCondition, ConsumedApplicationPart, GenericParamKind, WhereClause,
    WherePredicate, WherePredicateKind,
};
use verum_common::List;

pub fn checked_consumed_applications(
    function: &FunctionDecl,
) -> Option<&[ConsumedApplicationCondition]> {
    function
        .generic_where_clause
        .iter()
        .flat_map(|clause| &clause.predicates)
        .find_map(|predicate| {
            if let WherePredicateKind::ConsumedApplications(conditions) = &predicate.kind {
                Some(conditions.as_slice())
            } else {
                None
            }
        })
}

pub fn set_checked_consumed_applications(
    function: &mut FunctionDecl,
    conditions: &[ConsumedApplicationCondition],
) {
    let mut conditions = List::from(conditions);
    conditions.sort();
    conditions.dedup();
    let span = function.span;
    let clause = function
        .generic_where_clause
        .get_or_insert_with(|| WhereClause::empty(span));
    if let Some(predicate) = clause
        .predicates
        .iter_mut()
        .find(|predicate| matches!(predicate.kind, WherePredicateKind::ConsumedApplications(_)))
    {
        predicate.kind = WherePredicateKind::ConsumedApplications(conditions);
    } else {
        clause.predicates.push(WherePredicate {
            kind: WherePredicateKind::ConsumedApplications(conditions),
            span,
        });
    }
}

/// The exact declaration lookup owns identifier spelling and visibility. At
/// the carrier boundary every nominal is a qualified path of nonempty names.
fn qualified(name: &str) -> bool {
    name.contains('.') && name.split('.').all(|segment| !segment.is_empty())
}

pub(super) fn valid(function: &FunctionDecl, conditions: &[ConsumedApplicationCondition]) -> bool {
    // A consuming protocol default has no free-function telescope. Its empty
    // marker attests that the checked body also tracked scalar-result mutation.
    if function.is_method() && function.generics.is_empty() {
        return conditions.is_empty() && super::needs_checked_consumed_default(function);
    }
    valid_function_parts(function, conditions, true)
}

pub(super) fn valid_receivers(
    function: &FunctionDecl,
    conditions: &[ConsumedApplicationCondition],
) -> bool {
    valid_function_parts(function, conditions, false)
}

pub fn application_builtin(name: &str) -> bool {
    use verum_common::well_known_types::type_names;
    matches!(name, type_names::TEXT | type_names::UNIT | type_names::NEVER)
        || (name.as_bytes().first().is_some_and(u8::is_ascii_uppercase)
            && !type_names::primitive_identity_spellings(name).is_empty())
}

pub(super) fn has_builtin(conditions: &[ConsumedApplicationCondition]) -> bool {
    conditions.iter().any(|condition| condition.receiver.iter().any(|part| matches!(part, ConsumedApplicationPart::Builtin(_))))
}

pub(super) fn has_borrowed_input(conditions: &[ConsumedApplicationCondition]) -> bool {
    conditions.iter().any(|condition| {
        condition
            .receiver
            .iter()
            .any(|part| matches!(part, ConsumedApplicationPart::BorrowedInput { .. }))
    })
}

fn valid_function_parts(
    function: &FunctionDecl,
    conditions: &[ConsumedApplicationCondition],
    borrowed: bool,
) -> bool {
    if !function
        .generics
        .iter()
        .any(|binder| matches!(binder.kind, GenericParamKind::Type { .. }))
    {
        return false;
    }
    valid_application_parts(
        conditions,
        |name| borrowed && name.is_none(),
        |index| {
            function
                .generics
                .get(usize::from(index))
                .is_some_and(|binder| matches!(binder.kind, GenericParamKind::Type { .. }))
        },
    )
}

pub fn binds_implementation_receiver(function: &FunctionDecl) -> bool {
    function.generics.is_empty() && matches!(function.params.first().map(|p| &p.kind),
        Some(crate::decl::FunctionParamKind::SelfRefMut))
}

/// Only a direct type parameter in the selected nominal receiver is an input
/// to an implementation's consuming applications.
pub fn implementation_receiver_slots(implementation: &crate::decl::ImplDecl) -> Option<verum_common::Set<usize>> {
    use crate::decl::ImplKind;
    use crate::ty::TypeKind;
    let ImplKind::Protocol { for_type, .. } = &implementation.kind else { return None };
    let TypeKind::Generic { base, args } = &for_type.kind else { return None };
    if !matches!(base.kind, TypeKind::Path(_)) { return None; }
    let binders: verum_common::Set<_> = implementation.generics.iter().filter_map(|parameter| match &parameter.kind {
        GenericParamKind::Type { name, .. } => Some(name.name.clone()), _ => None,
    }).collect();
    let mut names = verum_common::Set::new();
    let mut slots = verum_common::Set::new();
    for (index, arg) in args.iter().enumerate() {
        let ty = arg.type_for_declared_slot()?;
        if let TypeKind::Path(path) = &ty.kind && let Some(name) = path.as_ident()
            && binders.contains(&name.name) {
            if !names.insert(name.name.clone()) { return None; }
            slots.insert(index);
        }
    }
    (!slots.is_empty()).then_some(slots)
}

pub fn needs_checked_implementation_applications(implementation: &crate::decl::ImplDecl) -> bool {
    implementation_receiver_slots(implementation).is_some() && implementation.items.iter().any(|item|
        matches!(&item.kind, crate::decl::ImplItemKind::Function(function) if binds_implementation_receiver(function)))
}

pub fn checked_implementation_applications(
    implementation: &crate::decl::ImplDecl,
) -> Option<&[ConsumedApplicationCondition]> {
    implementation.generic_where_clause.iter().flat_map(|clause| &clause.predicates)
        .find_map(|predicate| match &predicate.kind {
            WherePredicateKind::ImplementationReceiverApplications(conditions) => Some(conditions.as_slice()),
            _ => None,
        })
}

pub fn set_checked_implementation_applications(
    implementation: &mut crate::decl::ImplDecl, mut conditions: List<ConsumedApplicationCondition>,
) {
    conditions.sort();
    conditions.dedup();
    let span = implementation.span;
    let clause = implementation.generic_where_clause.get_or_insert_with(|| WhereClause::empty(span));
    let kind = WherePredicateKind::ImplementationReceiverApplications(conditions);
    if let Some(predicate) = clause.predicates.iter_mut()
        .find(|p| matches!(p.kind, WherePredicateKind::ImplementationReceiverApplications(_))) {
        predicate.kind = kind;
    } else {
        clause.predicates.push(WherePredicate { kind, span });
    }
}

pub(super) fn valid_implementation_applications(
    implementation: &crate::decl::ImplDecl, conditions: &[ConsumedApplicationCondition],
) -> bool {
    if !implementation.items.iter().any(|item|
        matches!(&item.kind, crate::decl::ImplItemKind::Function(f) if binds_implementation_receiver(f))) {
        return false;
    }
    let Some(slots) = implementation_receiver_slots(implementation) else { return false; };
    let members: verum_common::Set<_> = implementation.items.iter().filter_map(|item| match &item.kind {
        crate::decl::ImplItemKind::Function(function) if binds_implementation_receiver(function) => Some(function.name.as_str()),
        _ => None,
    }).collect();
    valid_application_parts(conditions, |name| name.is_some_and(|name| members.contains(&name.as_str())), |index| slots.contains(&usize::from(index)))
}

fn valid_application_parts(
    conditions: &[ConsumedApplicationCondition], borrowed: impl Fn(Option<&verum_common::Text>) -> bool, valid_parameter: impl Fn(u16) -> bool,
) -> bool {
    if conditions.windows(2).any(|pair| pair[0] >= pair[1]) { return false; }
    let mut remaining = super::MAX_NODES;
    let mut depths = List::new();
    for condition in conditions {
        let Some(next) = remaining.checked_sub(condition.receiver.len().saturating_add(1)) else {
            return false;
        };
        remaining = next;
        if let [ConsumedApplicationPart::BorrowedInput { parameter, projection, implementation_method }] = condition.receiver.as_slice() {
            let path = |name: &str| qualified(name) && name.split('.').all(super::forwarded_borrow::identifier);
            if !borrowed(implementation_method.as_ref()) || condition.arguments != 0 || !valid_parameter(*parameter)
                || !path(&condition.protocol) || !super::forwarded_borrow::identifier(&condition.method)
                || projection.as_ref().is_some_and(|(owner, member)| !path(owner) || !super::forwarded_borrow::identifier(member))
            { return false; }
            continue;
        }
        if !matches!(condition.receiver.last(), Some(ConsumedApplicationPart::Nominal { arguments, .. }) if *arguments > 0)
            || !qualified(condition.protocol.as_str())
            || condition.method.is_empty()
            || condition.method.contains(".")
        {
            return false;
        }
        depths.clear();
        let mut uses_binder = false;
        for part in &condition.receiver {
            let depth = match part {
                ConsumedApplicationPart::BorrowedInput { .. } => return false,
                ConsumedApplicationPart::Builtin(name) => {
                    if !application_builtin(name) { return false; }
                    1usize
                }
                ConsumedApplicationPart::Parameter(index) => {
                    if !valid_parameter(*index) {
                        return false;
                    }
                    uses_binder = true;
                    1usize
                }
                ConsumedApplicationPart::Nominal { owner, arguments } => {
                    let Some(first) = depths.len().checked_sub(usize::from(*arguments)) else {
                        return false;
                    };
                    if !qualified(owner.as_str()) {
                        return false;
                    }
                    let depth = 1 + depths.as_slice()[first..]
                        .iter()
                        .copied()
                        .max()
                        .unwrap_or(0);
                    if depth > super::MAX_DEPTH {
                        return false;
                    }
                    depths.truncate(first);
                    depth
                }
            };
            depths.push(depth);
        }
        if depths.len() != 1 || !uses_binder {
            return false;
        }
    }
    true
}
