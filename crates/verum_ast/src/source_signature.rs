//! Declaration-owned signatures that retain source universe binders.
//!
//! These checks establish a bounded, closed annotation carrier, not that its
//! constraints hold. Consumers must elaborate it in the declaring module and
//! instantiate its quantified levels independently at each use.

mod cubical_glue;
pub use cubical_glue::{CubicalGlueParameters, cubical_glue_parameters};
mod semantic_identity;
pub use semantic_identity::semantically_equal_signatures;
mod scoped_borrows;
pub use scoped_borrows::{ScopedBorrowOperands, scoped_borrow_operands, scoped_borrow_positions};
mod nominal_pure_outputs;
pub use nominal_pure_outputs::{NominalChecks, NominalPureOutputs, can_supply_nominal_pure_output, source_supplies_pure_value};
mod pure_writes;
pub use pure_writes::{PureWriteEvidence, check_pure_write_evidence, needs_pure_write_evidence, pure_write_evidence, set_pure_write_evidence};
mod callable_results;
pub use callable_results::{checked_callable_results, needs_checked_callable_results, needs_pure_callable_results, has_protocol_pure_callable_results, mark_protocol_pure_callable_results, set_checked_callable_results};
mod borrowed_callback_results;
pub use borrowed_callback_results::{
    BorrowedCallbackResult, borrowed_callback_parameters, borrowed_callback_parameters_with_owner,
    can_publish_borrowed_callback_results, checked_borrowed_callback_results,
    nested_callback_parameters, nested_callback_parameters_with_owner, returns_callback_parameter,
    set_checked_borrowed_callback_results, checked_captured_callback_results,
    set_checked_captured_callback_results,
};
mod delegated_receiver;
pub use delegated_receiver::{DelegatedReceiverResult, can_delegate_receiver_result, checked_delegated_results,
    needs_checked_delegated_results, set_checked_delegated_results};
mod consumed_applications;
pub use consumed_applications::{binds_implementation_receiver, checked_implementation_applications, implementation_receiver_slots, needs_checked_implementation_applications, set_checked_implementation_applications};
mod borrowed_parameter_results;
pub use borrowed_parameter_results::{
    awaited_applications, awaited_factory_binder, has_checked_parameter_await, needs_checked_parameter_await, nominal_await_binders, set_checked_awaited_parameter_results,
    checked_borrowed_parameter_results, checked_static_borrowed_parameter_results, checked_implementation_parameter_results, needs_checked_parameter_writes,
    set_checked_borrowed_parameter_results, set_checked_static_borrowed_parameter_results, set_checked_implementation_parameter_results,
};
mod forwarded_borrow;
pub use forwarded_borrow::{
    BorrowedCallField, ForwardedBorrowedCall, ForwardedReceiver, checked_forwarded_borrowed_call,
    set_checked_forwarded_borrowed_call,
};
mod consumed_results;
mod receiver_origin;
pub use receiver_origin::{
    SharedReceiverOrigin, can_publish_shared_receiver_origin, checked_shared_receiver_origin,
    set_checked_shared_receiver_origin,
};
mod shared_receiver_mappers;
pub use shared_receiver_mappers::{
    SharedReceiverMapper, can_publish_payload_only_inputs, can_publish_shared_receiver_mappers,
    checked_payload_only_inputs, checked_shared_receiver_mappers, set_checked_payload_only_inputs,
    set_checked_shared_receiver_mappers,
};
mod receiver_writes;
mod result_factory;
pub use consumed_applications::{application_builtin, checked_consumed_applications, set_checked_consumed_applications};
pub use consumed_results::{
    checked_consumed_results, has_checked_consumed_receiver_borrows, has_consuming_input, needs_checked_consumed_default, needs_checked_consumed_results,
    needs_checked_slot_applications, protocol_type_parameters, set_checked_consumed_results,
};
pub use receiver_writes::{
    ReceiverWriteContract, checked_receiver_writes, result_mutator_parameters,
    set_checked_receiver_writes, unary_mutator,
};
pub use result_factory::{
    ResultFactory, checked_result_factory, result_factory_parameter, set_checked_result_factory,
};

use crate::decl::{FunctionDecl, FunctionParamKind};
use crate::ty::{
    GenericParam, GenericParamKind, TypeBound, TypeBoundKind, TypeKind, UniverseLevelExpr,
    WherePredicateKind,
};
use crate::visitor::{Visitor, walk_expr, walk_type};
use serde::Serialize;
use verum_common::{List, Map, Text};

type Result<T> = std::result::Result<T, Text>;

/// The operation is an opaque declaration label, never a request to invoke
/// an intrinsic. A bare marker carries no operation and remains advisory.
/// Check the same representation in source and in body-free signatures.
pub fn runtime_stub_operation(function: &FunctionDecl) -> Result<Option<&Text>> {
    let mut markers = function
        .attributes
        .iter()
        .filter(|attr| attr.is_named("stub_runtime"));
    let Some(marker) = markers.next() else {
        return Ok(None);
    };
    if markers.next().is_some() {
        return Err("duplicate @stub_runtime on a function".into());
    }
    let Some(args) = &marker.args else {
        return Ok(None);
    };
    if let [argument] = args.as_slice()
        && let crate::ExprKind::Path(path) = &argument.kind
        && let Some(ident) = path.as_ident()
        && !ident.name.is_empty()
        && ident
            .name
            .chars()
            .enumerate()
            .all(|(index, c)| c == '_' || c.is_alphabetic() || (index != 0 && c.is_numeric()))
    {
        return Ok(Some(&ident.name));
    }
    Err(
        "@stub_runtime requires one operation identifier, e.g. @stub_runtime(MISSING_OPERATION)"
            .into(),
    )
}

/// Determine whether a source signature needs the universe-preserving carrier.
/// The executable function body is neither inspected nor cloned.
pub fn signature_uses_universes(function: &FunctionDecl) -> Result<bool> {
    check_size(function)?;
    let mut scan = SignatureScan::new(false);
    scan.visit_function(function);
    scan.finish().map(|_| scan.uses_universes)
}

/// Semantic distinctions a reader must preserve when replaying a header.
#[derive(Debug)]
pub struct SourceConstraintFeatures {
    pub classified_predicates: bool,
    pub receiver_results: bool,
    pub callable_results: bool,
    pub pure_callable_results: bool,
    pub pure_writes: bool,
    pub consumed_results: bool,
    pub consumed_call_arguments: bool,
    pub consumed_applications: bool,
    pub borrowed_callback_results: bool,
    pub retained_callback_results: bool,
    pub nested_callback_results: bool,
    pub captured_callback_results: bool,
    pub callable_inputs: bool,
    pub tuple_inputs: bool,
    pub pure_callables: bool,
    pub scoped_borrows: bool,
    pub scoped_receiver: bool,
    pub consumed_factory_result: bool,
    pub receiver_writes: bool,
    pub borrowed_parameter_results: bool,
    pub static_borrowed_parameter_results: bool,
    pub implementation_parameter_results: bool,
    pub shared_receiver_origin: bool,
    pub shared_receiver_mappers: bool,
    pub payload_only_inputs: bool,
    pub forwarded_borrowed_call: bool,
    pub reborrowed_field_call: bool,
    pub consumed_receiver_borrows: bool,
    pub awaited_parameter_results: bool,
    pub borrowed_input_applications: bool,
    pub delegated_receiver_results: bool,
    pub implementation_receiver_applications: bool,
    pub awaited_factory_results: bool,
    pub nominal_awaited_results: bool,
    pub builtin_receiver_arguments: bool,
    pub consumed_receiver_results: bool,
}

pub fn signature_constraint_features(function: &FunctionDecl) -> Result<SourceConstraintFeatures> {
    check_size(function)?;
    let mut scan = SignatureScan::new(false);
    scan.visit_function(function);
    scan.finish()?;
    Ok(scan.constraint_features())
}

/// Requirements refer to the declaring function's type binders, never to a
/// checker-local inference variable or to a source location in another unit.
pub fn checked_receiver_results(
    function: &FunctionDecl,
) -> Option<&[crate::ty::ReceiverResultCondition]> {
    function
        .generic_where_clause
        .iter()
        .flat_map(|clause| &clause.predicates)
        .find_map(|predicate| match &predicate.kind {
            WherePredicateKind::ReceiverResults(requirements) => Some(requirements.as_slice()),
            _ => None,
        })
}

/// A checked declaration can be imported without its body. A legacy
/// executable may still carry an earlier, unelaborated source header.
pub fn validate_published_source_signature(function: &FunctionDecl, is_method: bool) -> Result<()> {
    validate_source_signature(function, is_method)?;
    check_pure_write_evidence(function, is_method)?;
    if !is_method
        && needs_checked_receiver_results(function)
        && checked_receiver_results(function).is_none()
    {
        return Err(format!(
            "{} lacks checked receiver-result evidence; rebuild from its declaring source",
            function.name.name
        )
        .into());
    }
    if ((!is_method && needs_checked_callable_results(function))
        || (needs_pure_callable_results(function) && !has_protocol_pure_callable_results(function)))
        && checked_callable_results(function).is_none()
    {
        return Err(format!("{} lacks checked callable-result evidence; rebuild from its declaring source", function.name.name).into());
    }
    if !is_method && needs_checked_consumed_results(function) && checked_consumed_results(function).is_none() {
        return Err(format!("{} lacks checked consumed-result evidence; rebuild from its declaring source", function.name.name).into());
    }
    if !is_method && !borrowed_callback_parameters(function).is_empty()
        && checked_borrowed_callback_results(function).is_none()
    {
        return Err(format!("{} lacks checked borrowed callback input evidence; rebuild from its declaring source", function.name.name).into());
    }
    if !is_method
        && (needs_checked_consumed_results(function) || needs_checked_slot_applications(function))
        && checked_consumed_applications(function).is_none()
    {
        return Err(format!("{} lacks checked applied consuming-receiver evidence; rebuild from its declaring source", function.name.name).into());
    }
    if !is_method && needs_checked_consumed_results(function) && checked_borrowed_parameter_results(function).is_none() {
        return Err(format!("{} lacks checked borrowed parameter-result evidence; rebuild from its declaring source", function.name.name).into());
    }
    if !is_method
        && !result_mutator_parameters(function).is_empty()
        && checked_receiver_writes(function).is_none()
    {
        return Err(format!(
            "{} lacks checked result mutator requirements; rebuild from its declaring source",
            function.name.name
        )
        .into());
    }
    Ok(())
}

/// Copy checked typechecker evidence predicates from a validated published
/// `source` signature onto a freshly-parsed `target` signature of the same
/// declaring source, preserving predicate order so `semantically_equal_signatures`
/// verifies exact source-written agreement.
pub fn copy_checked_signature_evidence(target: &mut FunctionDecl, source: &FunctionDecl) {
    let Some(source_clause) = &source.generic_where_clause else {
        return;
    };
    let span = target.span;
    for predicate in &source_clause.predicates {
        if is_checked_evidence_predicate(&predicate.kind) {
            let clause = target
                .generic_where_clause
                .get_or_insert_with(|| crate::ty::WhereClause::empty(span));
            clause.predicates.push(crate::ty::WherePredicate {
                kind: predicate.kind.clone(),
                span,
            });
        }
    }
}

/// Source constraints visible to diagnostics before and after type checking.
/// Keep checked evidence in the AST for validation, publication and lowering.
pub fn declared_where_predicates(
    clause: Option<&crate::ty::WhereClause>,
) -> impl Iterator<Item = &crate::ty::WherePredicate> {
    clause
        .into_iter()
        .flat_map(|clause| clause.predicates.iter())
        .filter(|predicate| !is_checked_evidence_predicate(&predicate.kind))
}

fn is_checked_evidence_predicate(kind: &WherePredicateKind) -> bool {
    match kind {
        WherePredicateKind::Type { .. }
        | WherePredicateKind::Meta { .. }
        | WherePredicateKind::Value { .. }
        | WherePredicateKind::Ensures { .. } => false,
        WherePredicateKind::ReceiverResults(_)
        | WherePredicateKind::CallableResults(_)
        | WherePredicateKind::ConsumedResults(_)
        | WherePredicateKind::ConsumedApplications(_)
        | WherePredicateKind::BorrowedCallbackResults(_)
        | WherePredicateKind::BorrowedParameterResults(_)
        | WherePredicateKind::ConsumedReceiverResults(_)
        | WherePredicateKind::StaticBorrowedParameterResults(_)
        | WherePredicateKind::ImplementationParameterResults(_)
        | WherePredicateKind::ForwardedBorrowedCall(_)
        | WherePredicateKind::AwaitedParameterResults { .. }
        | WherePredicateKind::ImplementationReceiverApplications(_)
        | WherePredicateKind::RetainedCallbackResults(_)
        | WherePredicateKind::NestedCallbackResults(_)
        | WherePredicateKind::ConsumedFactoryResult(_)
        | WherePredicateKind::ReceiverWrites(_)
        | WherePredicateKind::SharedReceiverOrigin(_)
        | WherePredicateKind::SharedReceiverMappers(_)
        | WherePredicateKind::PayloadOnlyInputs(_)
        | WherePredicateKind::ReborrowedFieldCall(_)
        | WherePredicateKind::ConsumedReceiverBorrows
        | WherePredicateKind::DelegatedReceiverResults(_)
        | WherePredicateKind::CapturedCallbackResults { .. }
        | WherePredicateKind::PureCallableResults(_)
        | WherePredicateKind::ProtocolPureCallableResults
        | WherePredicateKind::CheckedPureWrites
        | WherePredicateKind::ProtocolPureWrites
        | WherePredicateKind::CheckedPureOutput => true,
    }
}

pub fn set_checked_receiver_results(
    function: &mut FunctionDecl,
    conditions: &[crate::ty::ReceiverResultCondition],
) {
    let span = function.span;
    let mut conditions: List<_> = conditions.iter().cloned().collect();
    conditions.sort();
    conditions.dedup();
    let clause = function
        .generic_where_clause
        .get_or_insert_with(|| crate::ty::WhereClause::empty(span));
    if let Some(predicate) = clause
        .predicates
        .iter_mut()
        .find(|predicate| matches!(predicate.kind, WherePredicateKind::ReceiverResults(_)))
    {
        predicate.kind = WherePredicateKind::ReceiverResults(conditions);
        return;
    }
    clause.predicates.push(crate::ty::WherePredicate {
        kind: WherePredicateKind::ReceiverResults(conditions),
        span,
    });
}

/// A reusable computation can duplicate an owned factory input, or an input
/// it receives when invoked. A body-free declaration must distinguish a
/// checked empty condition from the absence of that evidence.
pub fn needs_checked_receiver_results(function: &FunctionDecl) -> bool {
    let Some(output) = function.return_type.as_ref() else {
        return false;
    };
    if function.generics.is_empty()
        || function.is_method()
        || function.extern_abi.is_some()
        || matches!(
            output.kind,
            TypeKind::Unit
                | TypeKind::Never
                | TypeKind::Bool
                | TypeKind::Int
                | TypeKind::Float
                | TypeKind::Char
                | TypeKind::Text
        )
    {
        return false;
    }
    let positive = |bounds: &[TypeBound]| {
        bounds.iter().any(|bound| {
            matches!(
                bound.kind,
                TypeBoundKind::Protocol(_) | TypeBoundKind::GenericProtocol(_)
            )
        })
    };
    let mut bounded = verum_common::Set::new();
    for parameter in &function.generics {
        if let GenericParamKind::Type { name, bounds, .. } = &parameter.kind
            && positive(bounds)
        {
            bounded.insert(name.name.clone());
        }
    }
    if let Some(clause) = &function.generic_where_clause {
        for predicate in &clause.predicates {
            if let WherePredicateKind::Type { ty, bounds } = &predicate.kind
                && let TypeKind::Path(path) = &ty.kind
                && let Some(parameter) = path.as_ident()
                && positive(bounds)
            {
                bounded.insert(parameter.name.clone());
            }
        }
    }
    if bounded.is_empty() {
        return false;
    }
    let names_bound = |ty: &crate::Type| {
        matches!(&ty.kind,
        TypeKind::Path(path) if path.as_ident().is_some_and(|id| bounded.contains(&id.name)))
    };
    if function.params.iter().any(|parameter| {
        matches!(&parameter.kind,
        FunctionParamKind::Regular { ty, .. } if names_bound(ty))
    }) {
        return true;
    }

    // Nominal applications can store a callable with an invocation parameter
    // drawn from their type arguments. For a bare callable the parameter
    // types are directly available in the header.
    let mut pending = List::from_single((output, false));
    let mut remaining = MAX_NODES;
    while let Some((ty, input)) = pending.pop() {
        let Some(next) = remaining.checked_sub(1) else {
            return true;
        };
        remaining = next;
        if input && names_bound(ty) {
            return true;
        }
        match &ty.kind {
            TypeKind::Generic { args, .. } if args.len() <= remaining => {
                pending.extend(args.iter().filter_map(|arg| match arg {
                    crate::ty::GenericArg::Type(arg) => Some((arg, true)),
                    _ => None,
                }))
            }
            TypeKind::Function {
                params,
                return_type,
                ..
            } if params.len() < remaining => {
                pending.extend(params.iter().map(|param| (param, true)));
                pending.push((return_type.as_ref(), false));
            }
            TypeKind::Tuple(items) if items.len() <= remaining => {
                pending.extend(items.iter().map(|item| (item, input)))
            }
            TypeKind::Generic { .. } | TypeKind::Function { .. } | TypeKind::Tuple(_) => {
                return true;
            }
            _ => {}
        }
        if pending.len() > remaining {
            return true;
        }
    }
    false
}

pub fn type_declaration_constraint_features(declaration: &crate::TypeDecl) -> Result<SourceConstraintFeatures> {
    check_type_declaration_size(declaration)?;
    let mut scan = SignatureScan::new(false);
    scan.visit_type_decl(declaration);
    scan.finish()?;
    Ok(scan.constraint_features())
}

pub fn implementation_constraint_features(
    declaration: &crate::decl::ImplDecl,
) -> Result<SourceConstraintFeatures> {
    Ok(scan_source_associated_implementation(declaration)?.constraint_features())
}

/// Detect universe annotations in an independently declared type, such as a
/// static or constant annotation, without interpreting rendered names.
pub fn type_uses_universes(ty: &crate::Type) -> Result<bool> {
    Budget::new().visit(ty, 0).map_err(|error| error.0)?;
    let mut scan = SignatureScan::new(false);
    scan.visit_type(ty);
    scan.finish().map(|_| scan.uses_universes)
}

/// Detect universe semantics in a legacy cached type declaration. A cache may
/// refuse this declaration when it lacks a structured carrier; guessing from
/// rendered names or silently treating levels as ordinary type slots is unsound.
pub fn type_declaration_uses_universes(declaration: &crate::TypeDecl) -> Result<bool> {
    check_type_declaration_size(declaration)?;
    let mut scan = SignatureScan::new(false);
    scan.visit_type_decl(declaration);
    scan.finish().map(|_| scan.uses_universes)
}

/// Defaults belong to their source telescope, including its lexical scope and
/// prior binders. Value kinds, sorts and refinements likewise cannot be inferred
/// from runtime type slots. Keep every nominal value telescope for exact
/// application elaboration. Generic bounds and where predicates define the
/// domain of every nominal application, even when its runtime layout is erased.
/// Records own their field annotations; tuple, newtype and unit declarations
/// also own callable constructors. Neither the annotation scope nor the
/// constructor telescope can be recovered from ABI layout.
pub fn type_declaration_needs_semantic_carrier(declaration: &crate::TypeDecl) -> Result<bool> {
    let universes = type_declaration_uses_universes(declaration)?;
    let mut scan = SignatureScan::new(false);
    scan.visit_type_decl(declaration);
    scan.finish()?;
    Ok(universes
        || synchronous_cleanup_alias(declaration)?
        || !matches!(declaration.visibility, crate::Visibility::Public | crate::Visibility::Private)
        || scan.uses_applied_projection
        || scan.uses_applied_dynamic
        || scan.uses_rank_two
        || scan.uses_tuple_inputs
        || scan.uses_callable_inputs
        || scan.uses_pure_callables
        || scan.uses_scoped_borrows
        || scan.uses_callable_contexts
        || scan.uses_refinements
        || matches!(&declaration.body, crate::TypeDeclBody::Protocol(_) | crate::TypeDeclBody::Coinductive(_)
            | crate::TypeDeclBody::Record(_) | crate::TypeDeclBody::Tuple(_) | crate::TypeDeclBody::Newtype(_) | crate::TypeDeclBody::Unit)
        || matches!(&declaration.body, crate::TypeDeclBody::Alias(target)
            if crate::ty::CubicalTypePrimitive::of_target(target).is_some()
                || alias_has_target_word(target))
        || declaration.has_application_bounds()
        || declaration.generics.iter().any(|param| matches!(&param.kind,
            GenericParamKind::Type { default: Some(_), .. }
            | GenericParamKind::Meta { .. } | GenericParamKind::Const { .. })))
}

// A numeric carrier does not encode whether a scalar or array element
// follows the target pointer width. Keep the original type in this case,
// just as for other declarations that cannot round-trip through ABI facts.
fn alias_has_target_word(mut target: &crate::Type) -> bool {
    use crate::ty::TypeKind;
    loop {
        match &target.kind {
            TypeKind::Array { element, .. } => target = element,
            TypeKind::Refined { base, .. } => target = base,
            TypeKind::Path(path) => {
                return path.as_ident().is_some_and(|name| {
                    verum_common::well_known_types::type_names::is_pointer_width_integer_type(&name.name)
                });
            }
            _ => return false,
        }
    }
}

/// Only a private alias can require this ownership proof. The attribute
/// specifies a requirement on values, never evidence that they meet it.
/// Check the same shape on source admission and decoded declarations.
pub fn synchronous_cleanup_alias(declaration: &crate::TypeDecl) -> Result<bool> {
    let mut markers = declaration.attributes.iter().filter(|attr| attr.is_named("sync_cleanup"));
    let Some(marker) = markers.next() else { return Ok(false); };
    if marker.args.is_some() || markers.next().is_some()
        || declaration.visibility != crate::Visibility::Private
        || !declaration.generics.is_empty() || !declaration.value_params.is_empty()
        || declaration.resource_modifier.is_some()
        || !matches!(&declaration.body, crate::TypeDeclBody::Alias(target)
            if matches!(target.kind, crate::ty::TypeKind::Function {
                is_async: false, calling_convention: None, ..
            }))
    {
        return Err("@sync_cleanup takes no arguments and requires a private, non-generic synchronous function alias".into());
    }
    Ok(true)
}

/// Preserve declaration semantics that the runtime descriptor erases. Protocol
/// methods retain their signatures; executable bodies never enter the carrier.
pub fn source_type_declaration(declaration: &crate::TypeDecl) -> Result<Option<crate::TypeDecl>> {
    if !type_declaration_needs_semantic_carrier(declaration)
        .map_err(|message| type_declaration_error(declaration, message))?
    {
        return Ok(None);
    }
    validate_type_declaration(declaration, true)
        .map_err(|message| type_declaration_error(declaration, message))?;
    Ok(Some(copy_type_declaration(declaration)))
}

// A primitive or reference cannot denote a free carrier or the interval.
// A type application or qualified path still needs the owner's namespace.
fn cannot_be_cubical_variable(ty: &crate::Type) -> bool {
    use crate::ty::TypeKind;
    matches!(ty.kind, TypeKind::Bool | TypeKind::Int | TypeKind::Float | TypeKind::Char
        | TypeKind::Text | TypeKind::Reference { .. } | TypeKind::CheckedReference { .. }
        | TypeKind::UnsafeReference { .. } | TypeKind::Tuple(_) | TypeKind::Unit | TypeKind::Never)
}

fn possible_cubical_carrier(ty: &crate::Type, carrier: &crate::Ident) -> bool {
    if let crate::TypeKind::Path(path) = &ty.kind && path.segments.len() == 1 {
        return path.as_ident().is_some_and(|id| id.name == carrier.name);
    }
    !cannot_be_cubical_variable(ty)
}

/// Extract the carrier and endpoint domains of the kernel's path constructor.
/// Direct domains can be checked in a standalone interface. Type applications
/// require elaboration in the declaring module, where their aliases are known.
pub fn cubical_path_parameters(declaration: &crate::TypeDecl) -> Result<Option<(&crate::Ident, [&crate::Type; 2])>> {
    use crate::{FunctionParamKind, TypeDeclBody, ty::CubicalTypePrimitive};
    let TypeDeclBody::Alias(target) = &declaration.body else { return Ok(None) };
    if CubicalTypePrimitive::of_target(target) != Some(CubicalTypePrimitive::Path) {
        return Ok(None);
    }
    let carrier = match declaration.generics.as_slice() {
        [parameter] => match &parameter.kind {
            GenericParamKind::Type { name, .. } => Some(name),
            _ => None,
        },
        _ => None,
    }.ok_or_else(|| Text::from("a cubical path requires one carrier type parameter"))?;
    let [left, right] = declaration.value_params.as_slice() else {
        return Err("a cubical path requires two endpoint parameters".into());
    };
    let (FunctionParamKind::Regular { ty: left, .. }, FunctionParamKind::Regular { ty: right, .. }) =
        (&left.kind, &right.kind) else {
        return Err("a cubical path requires two ordinary endpoint parameters".into());
    };
    for endpoint in [left, right] {
        if !possible_cubical_carrier(endpoint, carrier) {
            return Err("each cubical path endpoint must have its declared carrier type".into());
        }
    }
    Ok(Some((carrier, [left, right])))
}

/// Validate a complete decoded declaration before replay. This establishes
/// bounded syntax and lexical level closure, not its typing or proof obligations.
/// Executable method bodies and nominal universe parameters are refused;
/// consumers must not fall back to erased metadata on failure.
pub fn validate_source_type_declaration(declaration: &crate::TypeDecl) -> Result<()> {
    validate_type_declaration(declaration, false)
        .map_err(|message| type_declaration_error(declaration, message))
}

/// A protocol's callable-result contract belongs to the selecting declaration.
pub fn validate_protocol_pure_callable_results(declaration: &crate::TypeDecl) -> Result<()> {
    if let crate::TypeDeclBody::Protocol(body) | crate::TypeDeclBody::Coinductive(body) = &declaration.body {
        for item in &body.items {
            if let crate::decl::ProtocolItemKind::Function { decl, .. } = &item.kind {
                let expected = if body.declared_default_methods.contains(&decl.name.name) {
                    PureWriteEvidence::supplied(decl)
                } else {
                    PureWriteEvidence::Protocol
                };
                let evidence = pure_write_evidence(decl);
                // An abstract protocol imposes an obligation on its future
                // implementation. Older abstract headers supply no body.
                let abstract_requirement = expected == PureWriteEvidence::Protocol && evidence.is_none();
                if needs_pure_write_evidence(decl) && evidence != Some(expected) && !abstract_requirement {
                    return Err(format!("{} lacks its declared purity contract; rebuild from source", decl.name.name).into());
                }
            }
            if let crate::decl::ProtocolItemKind::Function { decl, .. } = &item.kind
                && needs_pure_callable_results(decl) != has_protocol_pure_callable_results(decl)
            {
                return Err(format!("{} lacks its declared protocol callable-result contract; rebuild from source", decl.name.name).into());
            }
        }
    }
    Ok(())
}

/// A checked library must distinguish an unconditional default from a missing
/// result contract. Older executable modules can still be decoded on their own.
pub fn validate_published_source_type_declaration(declaration: &crate::TypeDecl) -> Result<()> {
    validate_source_type_declaration(declaration)?;
    validate_protocol_pure_callable_results(declaration)?;
    if let crate::TypeDeclBody::Protocol(body) | crate::TypeDeclBody::Coinductive(body) = &declaration.body
    {
        for item in &body.items {
            if let crate::decl::ProtocolItemKind::Function { decl, .. } = &item.kind
                && body.declared_default_methods.contains(&decl.name.name)
                && result_factory_parameter(decl).is_some() && checked_result_factory(decl).is_none()
            {
                return Err(format!("default method {} lacks its checked static result factory", decl.name.name).into());
            }
            if let crate::decl::ProtocolItemKind::Function { decl, .. } = &item.kind
                && body.declared_default_methods.contains(&decl.name.name)
                && !borrowed_callback_parameters(decl).is_empty()
                && checked_borrowed_callback_results(decl).is_none()
            {
                return Err(format!("{}.{} lacks checked borrowed callback input evidence; rebuild from its declaring source", declaration.name.name, decl.name.name).into());
            }
            if let crate::decl::ProtocolItemKind::Function { decl, .. } = &item.kind
                && declaration.generics.is_empty()
                && body.declared_default_methods.contains(&decl.name.name)
                && needs_checked_consumed_default(decl)
            {
                let missing = if checked_consumed_results(decl).is_none() {
                    "consumed-result"
                } else if checked_consumed_applications(decl).is_none() {
                    "mutating consumed-receiver"
                } else if !decl.generic_where_clause.iter().flat_map(|clause| &clause.predicates)
                    .any(|predicate| matches!(predicate.kind, WherePredicateKind::ConsumedReceiverResults(_))) {
                    "projected receiver-result"
                } else if !result_mutator_parameters(decl).is_empty() && checked_receiver_writes(decl).is_none() {
                    "result mutator"
                } else {
                    continue;
                };
                return Err(format!("{}.{} lacks checked {missing} evidence; rebuild from its declaring source",
                    declaration.name.name, decl.name.name).into());
            }
        }
    }
    Ok(())
}

fn validate_type_declaration(
    declaration: &crate::TypeDecl,
    allow_source_bodies: bool,
) -> Result<()> {
    use crate::decl::{ProtocolItemKind, TypeDeclBody};
    check_type_declaration_size(declaration)?;
    cubical_path_parameters(declaration)?;
    cubical_glue_parameters(declaration).map_err(|(message, _)| message)?;
    synchronous_cleanup_alias(declaration)?;
    let name = declaration.name.name.as_str();
    if name.is_empty() || name.contains('.') || name.contains("::") {
        return Err("nominal carrier name must be a nonempty unqualified source identifier".into());
    }
    if declaration
        .generics
        .iter()
        .any(|parameter| matches!(parameter.kind, GenericParamKind::Level { .. }))
    {
        return Err("nominal universe parameters require unsupported level instantiation".into());
    }
    if let TypeDeclBody::Protocol(body) | TypeDeclBody::Coinductive(body) = &declaration.body
        && !body.declared_default_methods.is_empty()
    {
        let mut names: std::collections::HashSet<_> = body.items.iter().filter_map(|item| match &item.kind {
            ProtocolItemKind::Function { decl, .. } => Some(&decl.name.name),
            _ => None,
        }).collect();
        if !body.declared_default_methods.iter().all(|name| names.remove(name)) {
            return Err("retained default must identify one declared protocol method".into());
        }
    }
    if !allow_source_bodies {
        if let TypeDeclBody::Protocol(body) | TypeDeclBody::Coinductive(body) = &declaration.body {
            for item in &body.items {
                if let ProtocolItemKind::Function { decl, default_impl } = &item.kind {
                    if decl.body.is_some() || default_impl.is_some() {
                        return Err(format!(
                            "method `{}` must not contain an executable body in metadata",
                            decl.name.name
                        )
                        .into());
                    }
                }
            }
        }
    }
    let mut scan = SignatureScan::new(true);
    scan.visit_type_decl(declaration);
    scan.finish()?;
    supported(&scan, false)
}

fn type_declaration_error(declaration: &crate::TypeDecl, message: Text) -> Text {
    format!("type declaration `{}`: {message}", declaration.name.name).into()
}

fn copy_type_declaration(declaration: &crate::TypeDecl) -> crate::TypeDecl {
    use crate::decl::{ProtocolBody, ProtocolItem, ProtocolItemKind, TypeDeclBody};
    let body = match &declaration.body {
        TypeDeclBody::Protocol(body) | TypeDeclBody::Coinductive(body) => {
            let copied = ProtocolBody {
                is_context: body.is_context,
                declared_default_methods: body.items.iter().filter_map(|item| match &item.kind {
                    ProtocolItemKind::Function { decl, default_impl } if decl.body.is_some()
                        || default_impl.is_some() || body.declared_default_methods.contains(&decl.name.name) => Some(decl.name.name.clone()),
                    _ => None,
                }).collect(),
                extends: body.extends.clone(),
                generic_where_clause: body.generic_where_clause.clone(),
                items: body
                    .items
                    .iter()
                    .map(|item| match &item.kind {
                        ProtocolItemKind::Function { decl, .. } => ProtocolItem {
                            kind: ProtocolItemKind::Function {
                                decl: copy_function_signature(decl),
                                default_impl: None,
                            },
                            span: item.span,
                        },
                        _ => item.clone(),
                    })
                    .collect(),
            };
            if matches!(declaration.body, TypeDeclBody::Protocol(_)) {
                TypeDeclBody::Protocol(copied)
            } else {
                TypeDeclBody::Coinductive(copied)
            }
        }
        body => body.clone(),
    };
    crate::TypeDecl {
        visibility: declaration.visibility.clone(),
        name: declaration.name.clone(),
        generics: declaration.generics.clone(),
        attributes: declaration.attributes.clone(),
        body,
        value_params: declaration.value_params.clone(),
        resource_modifier: declaration.resource_modifier,
        generic_where_clause: declaration.generic_where_clause.clone(),
        meta_where_clause: declaration.meta_where_clause.clone(),
        span: declaration.span,
    }
}

/// Capture the entire declaration signature, with only its executable body
/// removed. Ordinary signatures retain their established metadata path.
pub fn source_signature(function: &FunctionDecl, is_method: bool) -> Result<Option<FunctionDecl>> {
    check_size(function)?;
    let mut needs = SignatureScan::new(false);
    needs.visit_function(function);
    needs.finish()?;
    let has_owned_parameter_header = function.generics.iter().any(|parameter| matches!(
        parameter.kind, GenericParamKind::Meta { .. } | GenericParamKind::Const { .. } | GenericParamKind::Lifetime { .. }
    ));
    let has_type_equalities = function.generic_where_clause.as_ref().is_some_and(|clause|
        clause.predicates.iter().any(|predicate| matches!(&predicate.kind,
            crate::ty::WherePredicateKind::Type { bounds, .. }
                if bounds.iter().any(|bound| matches!(bound.kind, crate::ty::TypeBoundKind::Equality(_))))));
    if !needs_pure_write_evidence(function) && !needs.uses_pure_writes && !needs.uses_scoped_borrows && !needs.uses_universes && !needs.uses_applied_projection && !needs.uses_applied_dynamic && !needs.uses_rank_two
        && !needs.uses_callable_contexts && !needs.requires_constraint_classification
        && !needs.uses_tuple_inputs && !needs.uses_callable_inputs && !needs.uses_pure_callables && !has_owned_parameter_header && !has_type_equalities && !needs.uses_receiver_result && !needs.uses_callable_result && !needs.uses_consumed_result && !needs.uses_consumed_applications && !needs.uses_borrowed_callback_results && !needs.uses_retained_callback_results && !needs.uses_nested_callback_results && !needs.uses_captured_callback_results && !needs.uses_consumed_factory_result && !needs.uses_receiver_writes && !needs.uses_borrowed_parameter_results
        && !needs.uses_static_borrowed_parameter_results && !needs.uses_implementation_parameter_results && !needs.uses_forwarded_borrowed_call
        && !needs.uses_shared_receiver_origin
        && !needs.uses_shared_receiver_mappers
        && !needs.uses_payload_only_inputs
    {
        return Ok(None);
    }
    let mut scan = SignatureScan::new(true);
    scan.visit_function(function);
    scan.finish()?;
    supported(&scan, is_method || function.is_method())?;
    // Do not clone the body just to discard it: it is outside the carrier's
    // size budget and can contain arbitrarily larger executable syntax.
    Ok(Some(copy_function_signature(function)))
}

/// Capture a bounded declaration even when ordinary ABI metadata would suffice.
/// The executable body is neither traversed nor cloned; the retained signature
/// passes the same validation required of decoded source metadata.
pub fn capture_source_signature(function: &FunctionDecl, is_method: bool) -> Result<FunctionDecl> {
    check_size(function)?;
    let signature = copy_function_signature(function);
    validate_source_signature(&signature, is_method)?;
    Ok(signature)
}

fn copy_function_signature(function: &FunctionDecl) -> FunctionDecl {
    FunctionDecl {
        visibility: function.visibility.clone(),
        is_async: function.is_async,
        is_meta: function.is_meta,
        stage_level: function.stage_level,
        is_pure: function.is_pure,
        is_generator: function.is_generator,
        is_cofix: function.is_cofix,
        is_unsafe: function.is_unsafe,
        is_transparent: function.is_transparent,
        extern_abi: function.extern_abi.clone(),
        is_variadic: function.is_variadic,
        name: function.name.clone(),
        generics: function.generics.clone(),
        params: function.params.clone(),
        return_type: function.return_type.clone(),
        throws_clause: function.throws_clause.clone(),
        std_attr: function.std_attr.clone(),
        contexts: function.contexts.clone(),
        generic_where_clause: function.generic_where_clause.clone(),
        meta_where_clause: function.meta_where_clause.clone(),
        decreases: function.decreases.clone(),
        requires: function.requires.clone(),
        ensures: function.ensures.clone(),
        attributes: function.attributes.clone(),
        body: None,
        span: function.span,
    }
}

/// Validate a decoded universe signature before using any of its annotations.
/// A body, free/wrong-kind level reference, unsupported binding scope or universe
/// kind bound, or budget failure is an error; it must not activate a lossy
/// metadata fallback.
pub fn validate_source_signature(function: &FunctionDecl, is_method: bool) -> Result<()> {
    if !is_method && has_protocol_pure_callable_results(function) {
        return Err("a protocol callable-result contract requires a protocol member".into());
    }
    if function.body.is_some() {
        return Err("source signature must not contain a function body".into());
    }
    check_size(function)?;
    let mut scan = SignatureScan::new(true);
    scan.visit_function(function);
    scan.finish()?;
    supported(&scan, is_method || function.is_method())
}

fn supported(scan: &SignatureScan, is_method: bool) -> Result<()> {
    if scan.universe_in_rank_two {
        return Err("universe-bearing rank-2 signatures are not supported in metadata".into());
    }
    if is_method && scan.uses_borrowed_parameter_results && !scan.uses_awaited_parameter_results {
        return Err("borrowed parameter-result requirements belong to free function declarations".into());
    }
    if !is_method && scan.uses_shared_receiver_origin {
        return Err("a shared receiver origin needs a selected implementation method".into());
    }
    if !is_method && scan.uses_shared_receiver_mappers {
        return Err("shared receiver mappers need a selected implementation method".into());
    }
    if is_method && scan.uses_payload_only_inputs {
        return Err("payload-only inputs belong to free function declarations".into());
    }
    if !is_method && scan.uses_forwarded_borrowed_call {
        return Err("a forwarded borrowed call needs a declaring protocol implementation".into());
    }
    if !is_method && (scan.uses_static_borrowed_parameter_results || scan.uses_implementation_parameter_results) {
        return Err("static borrowed parameter-result requirements need a declaring implementation".into());
    }
    Ok(())
}

struct SignatureScan {
    validate: bool,
    uses_universes: bool,
    uses_applied_projection: bool,
    uses_applied_dynamic: bool,
    uses_rank_two: bool,
    uses_callable_contexts: bool,
    requires_constraint_classification: bool,
    uses_receiver_result: bool,
    uses_callable_result: bool,
    uses_pure_callable_result: bool,
    uses_pure_writes: bool,
    uses_consumed_result: bool,
    uses_consumed_call_arguments: bool,
    uses_consumed_applications: bool,
    uses_borrowed_callback_results: bool,
    uses_retained_callback_results: bool,
    uses_nested_callback_results: bool,
    uses_captured_callback_results: bool,
    uses_callable_inputs: bool,
    uses_tuple_inputs: bool,
    uses_pure_callables: bool,
    uses_scoped_borrows: bool,
    uses_scoped_receiver: bool,
    uses_consumed_factory_result: bool,
    uses_receiver_writes: bool,
    uses_borrowed_parameter_results: bool,
    uses_static_borrowed_parameter_results: bool,
    uses_implementation_parameter_results: bool,
    uses_shared_receiver_origin: bool,
    uses_shared_receiver_mappers: bool,
    uses_payload_only_inputs: bool,
    uses_forwarded_borrowed_call: bool,
    uses_reborrowed_field_call: bool,
    uses_consumed_receiver_borrows: bool,
    uses_awaited_parameter_results: bool,
    uses_borrowed_input_applications: bool,
    uses_delegated_receiver_results: bool,
    uses_implementation_receiver_applications: bool,
    uses_awaited_factory_results: bool,
    uses_nominal_awaited_results: bool,
    uses_builtin_receiver_arguments: bool,
    uses_consumed_receiver_results: bool,
    uses_refinements: bool,
    universe_in_rank_two: bool,
    rank_two_depth: usize,
    type_bound_depth: usize,
    nominal_depth: usize,
    direct_nominal_method: bool,
    scopes: List<Map<Text, bool>>,
    error: Option<Text>,
}

impl SignatureScan {
    fn constraint_features(&self) -> SourceConstraintFeatures {
        SourceConstraintFeatures {
            classified_predicates: self.requires_constraint_classification,
            receiver_results: self.uses_receiver_result,
            callable_results: self.uses_callable_result,
            pure_callable_results: self.uses_pure_callable_result,
            pure_writes: self.uses_pure_writes,
            consumed_results: self.uses_consumed_result,
            consumed_call_arguments: self.uses_consumed_call_arguments,
            consumed_applications: self.uses_consumed_applications,
            borrowed_callback_results: self.uses_borrowed_callback_results,
            retained_callback_results: self.uses_retained_callback_results,
            nested_callback_results: self.uses_nested_callback_results,
            captured_callback_results: self.uses_captured_callback_results,
            callable_inputs: self.uses_callable_inputs,
            tuple_inputs: self.uses_tuple_inputs,
            pure_callables: self.uses_pure_callables,
            scoped_borrows: self.uses_scoped_borrows,
            scoped_receiver: self.uses_scoped_receiver,
            consumed_factory_result: self.uses_consumed_factory_result,
            receiver_writes: self.uses_receiver_writes,
            borrowed_parameter_results: self.uses_borrowed_parameter_results,
            static_borrowed_parameter_results: self.uses_static_borrowed_parameter_results,
            implementation_parameter_results: self.uses_implementation_parameter_results,
            shared_receiver_origin: self.uses_shared_receiver_origin,
            shared_receiver_mappers: self.uses_shared_receiver_mappers,
            payload_only_inputs: self.uses_payload_only_inputs,
            forwarded_borrowed_call: self.uses_forwarded_borrowed_call,
            reborrowed_field_call: self.uses_reborrowed_field_call,
            consumed_receiver_borrows: self.uses_consumed_receiver_borrows,
            awaited_parameter_results: self.uses_awaited_parameter_results,
            borrowed_input_applications: self.uses_borrowed_input_applications,
            delegated_receiver_results: self.uses_delegated_receiver_results,
            implementation_receiver_applications: self.uses_implementation_receiver_applications,
            awaited_factory_results: self.uses_awaited_factory_results,
            nominal_awaited_results: self.uses_nominal_awaited_results,
            builtin_receiver_arguments: self.uses_builtin_receiver_arguments,
            consumed_receiver_results: self.uses_consumed_receiver_results,
        }
    }

    fn new(validate: bool) -> Self {
        Self {
            validate,
            uses_universes: false,
            uses_applied_projection: false,
            uses_applied_dynamic: false,
            uses_rank_two: false,
            uses_callable_contexts: false,
            requires_constraint_classification: false,
            uses_receiver_result: false,
            uses_callable_result: false,
            uses_pure_callable_result: false,
            uses_pure_writes: false,
            uses_consumed_result: false,
            uses_consumed_call_arguments: false,
            uses_consumed_applications: false,
            uses_borrowed_callback_results: false,
            uses_retained_callback_results: false,
            uses_nested_callback_results: false,
            uses_captured_callback_results: false,
            uses_callable_inputs: false,
            uses_tuple_inputs: false,
            uses_pure_callables: false,
            uses_scoped_borrows: false,
            uses_scoped_receiver: false,
            uses_consumed_factory_result: false,
            uses_receiver_writes: false,
            uses_borrowed_parameter_results: false,
            uses_static_borrowed_parameter_results: false,
            uses_implementation_parameter_results: false,
            uses_shared_receiver_origin: false,
            uses_shared_receiver_mappers: false,
            uses_payload_only_inputs: false,
            uses_forwarded_borrowed_call: false,
            uses_reborrowed_field_call: false,
            uses_consumed_receiver_borrows: false,
            uses_awaited_parameter_results: false,
            uses_borrowed_input_applications: false,
            uses_delegated_receiver_results: false,
            uses_implementation_receiver_applications: false,
            uses_awaited_factory_results: false,
            uses_nominal_awaited_results: false,
            uses_builtin_receiver_arguments: false,
            uses_consumed_receiver_results: false,
            uses_refinements: false,
            universe_in_rank_two: false,
            rank_two_depth: 0,
            type_bound_depth: 0,
            nominal_depth: 0,
            direct_nominal_method: false,
            scopes: List::new(),
            error: None,
        }
    }
    fn finish(&self) -> Result<()> {
        self.error.clone().map_or(Ok(()), Err)
    }
    fn fail(&mut self, message: impl Into<Text>) {
        if self.error.is_none() {
            self.error = Some(message.into());
        }
    }
    fn universe(&mut self) {
        self.uses_universes = true;
        self.universe_in_rank_two |= self.rank_two_depth != 0;
        if self.validate && self.type_bound_depth != 0 {
            // Lexical closure alone does not establish the formation judgment
            // promised by a kind bound, even for a concrete universe level.
            self.fail("universe-containing type bounds require unsupported formation checking");
        }
    }
    fn declared_inputs(&mut self, parameters: &[crate::Type], tuple: bool) {
        let mut names = verum_common::Set::new();
        for parameter in parameters {
            if let TypeKind::CallableInput { name, domain } = &parameter.kind {
                if tuple { self.uses_tuple_inputs = true; } else { self.uses_callable_inputs = true; }
                if name.name.is_empty() || !names.insert(name.name.clone()) {
                    self.fail(if tuple { "empty or duplicate tuple component binding" } else { "empty or duplicate value input in a callable type" });
                }
                self.visit_type(domain);
            } else {
                self.visit_type(parameter);
            }
        }
    }

    fn bound(&self, name: &Text) -> Option<bool> {
        self.scopes
            .iter()
            .rev()
            .find_map(|scope| scope.get(name).copied())
    }
    fn push_generics(&mut self, parameters: &List<GenericParam>) {
        let mut names = Map::new();
        for parameter in parameters {
            let name = match &parameter.kind {
                GenericParamKind::Type { name, .. }
                | GenericParamKind::HigherKinded { name, .. }
                | GenericParamKind::KindAnnotated { name, .. }
                | GenericParamKind::Const { name, .. }
                | GenericParamKind::Meta { name, .. }
                | GenericParamKind::Context { name }
                | GenericParamKind::Level { name } => &name.name,
                GenericParamKind::Lifetime { .. } => continue,
            };
            let is_level = matches!(parameter.kind, GenericParamKind::Level { .. });
            if is_level {
                self.universe();
                if self.validate && self.nominal_depth != 0 {
                    self.fail("universe binders inside nominal declarations require unsupported level instantiation");
                }
            }
            if names.insert(name.clone(), is_level).is_some() && self.validate {
                self.fail(format!(
                    "duplicate generic binder `{name}` in source signature"
                ));
            }
        }
        self.scopes.push(names);
        for parameter in parameters {
            match &parameter.kind {
                GenericParamKind::Type {
                    bounds, default, ..
                } => {
                    self.bounds(bounds);
                    if let Some(ty) = default {
                        self.visit_type(ty);
                    }
                }
                GenericParamKind::HigherKinded { bounds, .. }
                | GenericParamKind::KindAnnotated { bounds, .. } => self.bounds(bounds),
                GenericParamKind::Const { ty, .. } => self.visit_type(ty),
                GenericParamKind::Meta { ty, refinement, .. } => {
                    self.visit_type(ty);
                    if let Some(expr) = refinement {
                        self.visit_expr(expr);
                    }
                }
                _ => {}
            }
        }
    }
    fn generic_where_clause(&mut self, clause: Option<&crate::ty::WhereClause>) {
        if let Some(clause) = clause {
            // Older parsers stored bare type equations as Value predicates.
            // Without the original source this cannot be distinguished from
            // an intentional value condition. Explicit meta clauses have a
            // separate carrier and do not pass through this entry point.
            self.requires_constraint_classification |= clause.predicates.iter()
                .any(|predicate| matches!(predicate.kind, WherePredicateKind::Value { .. }));
            self.visit_where_clause(clause);
        }
    }
    fn bounds(&mut self, bounds: &List<TypeBound>) {
        self.type_bound_depth += 1;
        for bound in bounds {
            match &bound.kind {
                TypeBoundKind::Callable(ty) => {
                    self.requires_constraint_classification = true;
                    if self.validate && !matches!(ty.kind.callable_form(), TypeKind::Function { .. } | TypeKind::Rank2Function { .. }) {
                        self.fail("callable bound requires a function signature");
                    }
                    let saved = std::mem::take(&mut self.type_bound_depth);
                    self.visit_type(ty);
                    self.type_bound_depth = saved;
                }
                TypeBoundKind::Equality(ty) | TypeBoundKind::GenericProtocol(ty) => {
                    self.requires_constraint_classification |= matches!(&bound.kind, TypeBoundKind::Equality(_))
                        && matches!(ty.kind.callable_form(), TypeKind::Function { .. } | TypeKind::Rank2Function { .. });
                    // An exact function type can contain result universes;
                    // the legacy A: Type(u) carrier instead requests unsupported
                    // formation checking and remains an honest refusal.
                    if matches!(ty.kind.callable_form(), TypeKind::Function { .. }) {
                        let saved = std::mem::take(&mut self.type_bound_depth);
                        self.visit_type(ty);
                        self.type_bound_depth = saved;
                    } else {
                        self.visit_type(ty);
                    }
                }
                TypeBoundKind::AssociatedTypeEquality { eq_type, .. } => self.visit_type(eq_type),
                TypeBoundKind::AssociatedTypeBound { bounds, .. } => self.bounds(bounds),
                _ => {}
            }
        }
        self.type_bound_depth -= 1;
    }
    fn context(&mut self, context: &crate::context::ContextRequirement) {
        for ty in &context.args {
            self.visit_type(ty);
        }
        if let Some(condition) = &context.condition {
            self.visit_expr(condition);
        }
        for transform in &context.transforms {
            for argument in &transform.args {
                self.visit_expr(argument);
            }
        }
    }
    fn attributes(&mut self, attributes: &List<crate::attr::Attribute>) {
        for attribute in attributes {
            if let Some(arguments) = &attribute.args {
                for argument in arguments {
                    self.visit_expr(argument);
                }
            }
        }
    }
    fn record_fields(&mut self, fields: &List<crate::decl::RecordField>) {
        for field in fields {
            self.visit_type(&field.ty);
            self.attributes(&field.attributes);
            if let Some(default) = &field.default_value {
                self.visit_expr(default);
            }
        }
    }
    fn variants(&mut self, variants: &List<crate::decl::Variant>) {
        for variant in variants {
            if self.validate
                && variant
                    .generic_params
                    .iter()
                    .any(|parameter| matches!(parameter.kind, GenericParamKind::Level { .. }))
            {
                self.fail(
                    "constructor universe parameters require unsupported level instantiation",
                );
            }
            self.push_generics(&variant.generic_params);
            self.attributes(&variant.attributes);
            if let Some(clause) = &variant.where_clause {
                self.visit_where_clause(clause);
            }
            match &variant.data {
                Some(crate::decl::VariantData::Tuple(types)) => {
                    for ty in types {
                        self.visit_type(ty);
                    }
                }
                Some(crate::decl::VariantData::Record(fields)) => self.record_fields(fields),
                None => {}
            }
            if let Some((from, to)) = &variant.path_endpoints {
                self.visit_expr(from);
                self.visit_expr(to);
            }
            self.scopes.pop();
        }
    }
    fn level(&mut self, level: &UniverseLevelExpr) {
        match level {
            UniverseLevelExpr::Variable(name)
                if self.validate && self.bound(&name.name) != Some(true) =>
            {
                self.fail(format!(
                    "unbound or wrong-kind universe binder `{}` in source signature",
                    name.name
                ));
            }
            UniverseLevelExpr::Max(a, b) => {
                self.level(a);
                self.level(b);
            }
            UniverseLevelExpr::Succ(level) => self.level(level),
            _ => {}
        }
    }
}

impl Visitor for SignatureScan {
    fn visit_axiom(&mut self, axiom: &crate::decl::AxiomDecl) {
        self.push_generics(&axiom.generics);
        self.attributes(&axiom.attributes);
        for parameter in &axiom.params {
            self.attributes(&parameter.attributes);
            self.visit_function_param(parameter);
        }
        if let Some(ty) = &axiom.return_type {
            self.visit_type(ty);
        }
        self.visit_expr(&axiom.proposition);
        self.generic_where_clause(axiom.generic_where_clause.as_ref());
        if let Some(clause) = &axiom.meta_where_clause {
            self.visit_where_clause(clause);
        }
        self.scopes.pop();
    }
    fn visit_where_predicate(&mut self, predicate: &crate::ty::WherePredicate) {
        match &predicate.kind {
            WherePredicateKind::Type { ty, bounds } => {
                self.type_bound_depth += 1;
                self.visit_type(ty);
                self.bounds(bounds);
                self.type_bound_depth -= 1;
            }
            WherePredicateKind::Meta { constraint } => self.visit_expr(constraint),
            WherePredicateKind::Value { predicate } => self.visit_expr(predicate),
            WherePredicateKind::Ensures { postcondition } => self.visit_expr(postcondition),
            WherePredicateKind::ReceiverResults(_) => {
                self.fail("a receiver-result requirement belongs to a function's generic where clause");
            }
            WherePredicateKind::CallableResults(_) | WherePredicateKind::PureCallableResults(_)
            | WherePredicateKind::ProtocolPureCallableResults => {
                self.fail("a callable-result requirement belongs to a function's generic where clause");
            }
            WherePredicateKind::CheckedPureWrites | WherePredicateKind::ProtocolPureWrites | WherePredicateKind::CheckedPureOutput => {
                self.fail("a pure write contract belongs to a function's generic where clause");
            }
            WherePredicateKind::ReceiverWrites(_) => self.fail("a receiver write contract belongs to its callable declaration"),
            WherePredicateKind::ConsumedFactoryResult(_) => self.fail("a selected static factory belongs to a method declaration"),
            WherePredicateKind::SharedReceiverOrigin(_) => {
                self.fail("shared receiver origin belongs to the method generic where clause");
            }
            WherePredicateKind::SharedReceiverMappers(_) => {
                self.fail("shared receiver mappers belong to the method generic where clause");
            }
            WherePredicateKind::PayloadOnlyInputs(_) => {
                self.fail("payload-only inputs belong to the function generic where clause");
            }
            WherePredicateKind::ForwardedBorrowedCall(_) | WherePredicateKind::ConsumedReceiverBorrows | WherePredicateKind::ReborrowedFieldCall(_) => {
                self.fail("a forwarded borrowed call belongs to the method's generic where clause");
            }
            WherePredicateKind::BorrowedCallbackResults(_) | WherePredicateKind::RetainedCallbackResults(_) | WherePredicateKind::NestedCallbackResults(_) | WherePredicateKind::CapturedCallbackResults { .. } => {
                self.fail("a borrowed callback result belongs to a function's generic where clause");
            }
            WherePredicateKind::ImplementationReceiverApplications(_) | WherePredicateKind::DelegatedReceiverResults(_) => {
                self.fail("consuming receiver applications belong to the selected protocol implementation");
            }
            WherePredicateKind::ConsumedResults(_) | WherePredicateKind::ConsumedReceiverResults(_) | WherePredicateKind::ConsumedApplications(_) | WherePredicateKind::BorrowedParameterResults(_) | WherePredicateKind::AwaitedParameterResults { .. } | WherePredicateKind::StaticBorrowedParameterResults(_) | WherePredicateKind::ImplementationParameterResults(_) => {
                self.fail("a consuming-result requirement belongs to a function's generic where clause");
            }
        }
    }
    fn visit_type_decl(&mut self, declaration: &crate::TypeDecl) {
        use crate::decl::{ProtocolItemKind, TypeDeclBody};
        if self.validate && self.nominal_depth != 0 {
            self.fail(
                "nested type declarations in nominal signature expressions are not supported",
            );
        }
        self.nominal_depth += 1;
        self.push_generics(&declaration.generics);
        self.attributes(&declaration.attributes);
        for parameter in &declaration.value_params {
            self.attributes(&parameter.attributes);
            self.visit_function_param(parameter);
        }
        self.generic_where_clause(declaration.generic_where_clause.as_ref());
        if let Some(clause) = &declaration.meta_where_clause {
            self.visit_where_clause(clause);
        }
        match &declaration.body {
            TypeDeclBody::Protocol(body) | TypeDeclBody::Coinductive(body) => {
                self.generic_where_clause(body.generic_where_clause.as_ref());
                for ty in &body.extends {
                    self.visit_type(ty);
                }
                for item in &body.items {
                    match &item.kind {
                        ProtocolItemKind::Function { decl, .. } => {
                            self.direct_nominal_method = true;
                            self.visit_function(decl);
                        }
                        ProtocolItemKind::Type {
                            type_params,
                            bounds,
                            where_clause,
                            default_type,
                            ..
                        } => {
                            self.push_generics(type_params);
                            self.bounds(bounds);
                            self.generic_where_clause(where_clause.as_ref());
                            if let Some(ty) = default_type {
                                self.visit_type(ty);
                            }
                            self.scopes.pop();
                        }
                        ProtocolItemKind::Const { ty, .. } => self.visit_type(ty),
                        ProtocolItemKind::Axiom(axiom) => self.visit_axiom(axiom),
                    }
                }
            }
            TypeDeclBody::Alias(ty) | TypeDeclBody::Newtype(ty) => self.visit_type(ty),
            TypeDeclBody::Record(fields) => self.record_fields(fields),
            TypeDeclBody::Variant(variants) | TypeDeclBody::Inductive(variants) => {
                self.variants(variants)
            }
            TypeDeclBody::Tuple(types) | TypeDeclBody::SigmaTuple(types) => {
                for ty in types {
                    self.visit_type(ty);
                }
            }
            TypeDeclBody::Quotient { base, relation } => {
                self.visit_type(base);
                self.visit_expr(relation);
            }
            TypeDeclBody::Unit => {}
        }
        self.scopes.pop();
        self.nominal_depth -= 1;
    }
    fn visit_function(&mut self, function: &FunctionDecl) {
        if let Err(message) = runtime_stub_operation(function) {
            self.fail(message);
        }
        self.uses_pure_callable_result |= needs_pure_callable_results(function);
        match scoped_borrow_operands(function) {
            Ok(operands) => {
                self.uses_scoped_borrows |= !operands.is_empty();
                self.uses_scoped_receiver |= operands.receiver;
            }
            Err((_, message)) => self.fail(message),
        }
        let direct_nominal_method = std::mem::take(&mut self.direct_nominal_method);
        if self.validate
            && self.nominal_depth != 0
            && !direct_nominal_method
            && function.body.is_some()
        {
            self.fail("nested function bodies in nominal signature expressions are not supported");
        }
        self.push_generics(&function.generics);
        for parameter in &function.params {
            self.attributes(&parameter.attributes);
            if let FunctionParamKind::Regular {
                pattern,
                ty,
                default_value,
            } = &parameter.kind
            {
                self.visit_pattern(pattern);
                self.visit_type(ty);
                if let Some(value) = default_value {
                    self.visit_expr(value);
                }
            }
        }
        if let Some(ty) = &function.return_type {
            self.visit_type(ty);
        }
        if let Some(throws) = &function.throws_clause {
            for ty in &throws.error_types {
                self.visit_type(ty);
            }
        }
        for context in &function.contexts {
            self.context(context);
        }
        if let Some(clause) = &function.generic_where_clause {
            let mut saw_pure_writes = false;
            let mut saw_receiver_results = false;
            let mut saw_callable_results = false;
            let mut saw_consumed_results = false;
            let mut saw_consumed_receiver_borrows = false;
            let mut consuming_method_contract = false;
            let mut saw_consumed_applications = false;
            let mut saw_borrowed_callback_results = false;
            let mut saw_factory_result = false;
        let mut saw_receiver_writes = false;
            let mut saw_borrowed_parameter_results = false;
            let mut saw_shared_receiver_origin = false;
            let mut saw_shared_receiver_mappers = false;
            let mut saw_payload_only_inputs = false;
        let mut saw_forwarded_borrowed_call = false;
            for predicate in &clause.predicates {
                if let WherePredicateKind::ReceiverResults(requirements) = &predicate.kind {
                    self.uses_receiver_result = true;
                    if self.validate
                        && (saw_receiver_results
                            || requirements.windows(2).any(|pair| pair[0] >= pair[1])
                            || requirements.iter().any(|requirement| {
                                !matches!(
                                    function
                                        .generics
                                        .get(usize::from(requirement.parameter))
                                        .map(|parameter| &parameter.kind),
                                    Some(GenericParamKind::Type { .. })
                                ) || !requirement.protocol.contains(".")
                                    || requirement.protocol.as_str().split('.').any(str::is_empty)
                                    || requirement.method.is_empty()
                                    || requirement.method.contains(".")
                            }))
                    {
                        self.fail("invalid or duplicate receiver-result requirement in the function telescope");
                    }
                    saw_receiver_results = true;
                } else if matches!(predicate.kind, WherePredicateKind::CheckedPureWrites | WherePredicateKind::ProtocolPureWrites | WherePredicateKind::CheckedPureOutput) {
                    self.uses_pure_writes = true;
                    if saw_pure_writes || !pure_writes::valid_evidence_scope(function, &predicate.kind) {
                        self.fail("unexpected or duplicate pure write contract");
                    }
                    saw_pure_writes = true;
                } else if matches!(predicate.kind, WherePredicateKind::ProtocolPureCallableResults) {
                    if saw_callable_results || !needs_pure_callable_results(function) {
                        self.fail("invalid or duplicate protocol callable-result contract");
                    }
                    saw_callable_results = true;
                } else if let WherePredicateKind::CallableResults(conditions)
                    | WherePredicateKind::PureCallableResults(conditions) = &predicate.kind
                {
                    self.uses_callable_result = true;
                    let pure_contract = matches!(predicate.kind, WherePredicateKind::PureCallableResults(_));
                    self.uses_pure_callable_result |= pure_contract;
                    if self.validate && (saw_callable_results
                        || pure_contract != needs_pure_callable_results(function)
                        || !callable_results::valid_callable_results(function, conditions)) {
                        self.fail("invalid or duplicate callable-result requirement in the function telescope");
                    }
                    saw_callable_results = true;
                } else if let WherePredicateKind::ConsumedResults(conditions) | WherePredicateKind::ConsumedReceiverResults(conditions) = &predicate.kind {
                    let checked_projections = matches!(predicate.kind, WherePredicateKind::ConsumedReceiverResults(_));
                    consuming_method_contract = checked_projections;
                    self.uses_consumed_receiver_results |= checked_projections;
                    self.uses_consumed_result = true;
                    self.uses_consumed_call_arguments |= function.is_method() && function.params.len() > 1
                        || conditions.iter().any(|condition| matches!(condition.subject,
                            crate::ty::ConsumedResultSubject::ParameterCall { .. }));
                    if self.validate && (saw_consumed_results || (checked_projections && !needs_checked_consumed_default(function)) || !consumed_results::valid(function, conditions, checked_projections)) {
                        self.fail("invalid or duplicate consuming-result requirement in the function telescope");
                    }
                    saw_consumed_results = true;
                } else if matches!(predicate.kind, WherePredicateKind::ConsumedReceiverBorrows) {
                    self.uses_consumed_receiver_borrows = true;
                    self.uses_delegated_receiver_results |= matches!(
                        consumed_results::consuming_input(function),
                        Some(consumed_results::ConsumingInput::Nominal)
                    );
                    if self.validate && saw_consumed_receiver_borrows {
                        self.fail("invalid or duplicate consuming receiver borrow attestation");
                    }
                    saw_consumed_receiver_borrows = true;
                } else if let WherePredicateKind::ConsumedApplications(conditions) = &predicate.kind {
                    self.uses_consumed_applications = true;
                    self.uses_builtin_receiver_arguments |= consumed_applications::has_builtin(conditions);
                    self.uses_borrowed_input_applications |= consumed_applications::has_borrowed_input(conditions);
                    if self.validate && (saw_consumed_applications || !consumed_applications::valid(function, conditions)) {
                        self.fail("invalid or duplicate applied consuming receiver in a function declaration");
                    }
                    saw_consumed_applications = true;
                } else if let WherePredicateKind::ReceiverWrites(contract) = &predicate.kind {
                    self.uses_receiver_writes = true;
                    if self.validate && (saw_receiver_writes || !receiver_writes::valid(function, contract)) {
                        self.fail("invalid or duplicate receiver write contract in the function telescope");
                    }
                    saw_receiver_writes = true;
                } else if let WherePredicateKind::ConsumedFactoryResult(fact) = &predicate.kind {
                    self.uses_consumed_factory_result = true;
                    if self.validate && (saw_factory_result || !result_factory::valid(function, fact)) {
                        self.fail("invalid or duplicate selected static factory in the method telescope");
                    }
                    saw_factory_result = true;
                } else if let WherePredicateKind::SharedReceiverOrigin(origin) = &predicate.kind {
                    self.uses_shared_receiver_origin = true;
                    if self.validate && (self.nominal_depth != 0 || saw_shared_receiver_origin
                        || !receiver_origin::valid(function, origin))
                    {
                        self.fail("invalid or duplicate shared receiver result origin");
                    }
                    saw_shared_receiver_origin = true;
                } else if let WherePredicateKind::SharedReceiverMappers(mappers) = &predicate.kind {
                    self.uses_shared_receiver_mappers = true;
                    if self.validate && (self.nominal_depth != 0 || saw_shared_receiver_mappers
                        || !shared_receiver_mappers::valid_shared_receiver_mappers(function, mappers))
                    {
                        self.fail("invalid or duplicate shared receiver mapper contract");
                    }
                    saw_shared_receiver_mappers = true;
                } else if let WherePredicateKind::PayloadOnlyInputs(inputs) = &predicate.kind {
                    self.uses_payload_only_inputs = true;
                    if self.validate && (self.nominal_depth != 0 || saw_payload_only_inputs
                        || !shared_receiver_mappers::valid_payload_only_inputs(function, inputs))
                    {
                        self.fail("invalid or duplicate payload-only input contract");
                    }
                    saw_payload_only_inputs = true;
                } else if let WherePredicateKind::ForwardedBorrowedCall(call)
                    | WherePredicateKind::ReborrowedFieldCall(call) = &predicate.kind {
                    let dereferenced = matches!(predicate.kind, WherePredicateKind::ReborrowedFieldCall(_));
                    self.uses_reborrowed_field_call |= dereferenced;
                    self.uses_forwarded_borrowed_call = true;
                    if self.validate
                        && (self.nominal_depth != 0
                            || saw_forwarded_borrowed_call
                            || dereferenced && !matches!(function.params.as_slice(), [p] if matches!(p.kind, crate::FunctionParamKind::SelfRefMut))
                            || !forwarded_borrow::valid(function, call))
                    {
                        self.fail("invalid or duplicate forwarded borrowed call on a selected implementation method");
                    }
                    saw_forwarded_borrowed_call = true;
                } else if let WherePredicateKind::BorrowedParameterResults(conditions)
                    | WherePredicateKind::AwaitedParameterResults { parameters: conditions, .. }
                    | WherePredicateKind::StaticBorrowedParameterResults(conditions)
                    | WherePredicateKind::ImplementationParameterResults(conditions) = &predicate.kind {
                    if let WherePredicateKind::AwaitedParameterResults { applications, .. } = &predicate.kind {
                        self.uses_awaited_parameter_results = true;
                        self.uses_builtin_receiver_arguments |= consumed_applications::has_builtin(applications);
                        self.uses_awaited_factory_results |= borrowed_parameter_results::has_factory_await_condition(function, conditions);
                        self.uses_nominal_awaited_results |= borrowed_parameter_results::uses_nominal_await(function, conditions);
                        if self.validate && (!needs_checked_parameter_await(function)
                            || !consumed_applications::valid_receivers(function, applications)
                            || applications.iter().any(|operation| operation.method.as_str() != "poll" || operation.arguments != 1))
                        {
                            self.fail("invalid applied poll or parameter in a checked await result");
                        }
                    }
                    if matches!(predicate.kind, WherePredicateKind::ImplementationParameterResults(_)) {
                        self.uses_implementation_parameter_results = true;
                    } else if matches!(predicate.kind, WherePredicateKind::StaticBorrowedParameterResults(_)) {
                        self.uses_static_borrowed_parameter_results = true;
                    } else {
                        self.uses_borrowed_parameter_results = true;
                    }
                    if self.validate && (self.nominal_depth != 0 || saw_borrowed_parameter_results
                        || function.is_method() && !matches!(predicate.kind, WherePredicateKind::ImplementationParameterResults(_) | WherePredicateKind::AwaitedParameterResults { .. })
                        || !borrowed_parameter_results::valid(function, conditions)) {
                        self.fail("invalid or duplicate borrowed parameter result in the function telescope");
                    }
                    saw_borrowed_parameter_results = true;
                } else if let WherePredicateKind::CapturedCallbackResults { borrowed, captured } = &predicate.kind {
                    self.uses_captured_callback_results = true;
                    if self.validate && (self.nominal_depth != 0 || saw_borrowed_callback_results
                        || !borrowed_callback_results::valid_captured(function, borrowed, captured))
                    {
                        self.fail("invalid or duplicate captured callback result in the function telescope");
                    }
                    saw_borrowed_callback_results = true;
                } else if let WherePredicateKind::BorrowedCallbackResults(conditions) | WherePredicateKind::RetainedCallbackResults(conditions) | WherePredicateKind::NestedCallbackResults(conditions) = &predicate.kind {
                    let retained = matches!(predicate.kind, WherePredicateKind::RetainedCallbackResults(_));
                    let nested = matches!(predicate.kind, WherePredicateKind::NestedCallbackResults(_));
                    self.uses_nested_callback_results |= nested;
                    self.uses_retained_callback_results |= retained;
                    self.uses_borrowed_callback_results |= !retained && !nested;
                    if self.validate && (saw_borrowed_callback_results
                        || !borrowed_callback_results::valid(function, conditions, retained, nested))
                    {
                        self.fail("invalid or duplicate borrowed callback result in the function telescope");
                    }
                    saw_borrowed_callback_results = true;
                } else {
                    self.requires_constraint_classification |=
                        matches!(predicate.kind, WherePredicateKind::Value { .. });
                    self.visit_where_predicate(predicate);
                }
            }
            if self.validate && saw_consumed_receiver_borrows
                && !(saw_consumed_results && (consuming_method_contract
                    || has_consuming_input(function)))
            {
                self.fail("consuming receiver borrow attestation requires a checked consuming declaration");
            }
        }
        if let Some(clause) = &function.meta_where_clause {
            self.visit_where_clause(clause);
        }
        for expression in function
            .decreases
            .iter()
            .chain(&function.requires)
            .chain(&function.ensures)
        {
            self.visit_expr(expression);
        }
        self.attributes(&function.attributes);
        self.scopes.pop();
    }
    fn visit_type(&mut self, ty: &crate::Type) {
        if self.validate
            && matches!(&ty.kind, TypeKind::Qualified { trait_ref, .. }
            if !trait_ref.segments.is_empty())
        {
            self.fail(
                "qualified associated projection requires a typed protocol application carrier",
            );
        }
        if matches!(&ty.kind, TypeKind::Generic { base, .. }
            if matches!(base.kind, TypeKind::AssociatedType { .. } | TypeKind::Qualified { .. }))
        {
            self.uses_applied_projection = true;
        }
        if self.error.is_some() {
            return;
        }
        match &ty.kind {
            TypeKind::Refined { .. } => {
                self.uses_refinements = true;
                walk_type(self, ty);
            }
            TypeKind::Universe { level } => {
                self.universe();
                if let Some(level) = level {
                    self.level(level);
                }
            }
            TypeKind::Path(path) if self.validate => {
                if let [crate::ty::PathSegment::Name(name)] = path.segments.as_slice()
                    && self.bound(&name.name) == Some(true)
                {
                    self.fail(format!(
                        "universe binder `{}` used as an ordinary type",
                        name.name
                    ));
                }
            }
            TypeKind::Rank2Function {
                type_params,
                params,
                return_type,
                contexts,
                where_clause,
                ..
            } => {
                // The VBC local count cannot retain parameter kinds, bounds
                // or the local where clause. Keep the actual source telescope.
                self.uses_rank_two = true;
                self.rank_two_depth += 1;
                self.push_generics(type_params);
                self.declared_inputs(params, false);
                self.visit_type(return_type);
                if let Some(clause) = where_clause {
                    self.visit_where_clause(clause);
                }
                for context in &contexts.requirements {
                    self.context(context);
                }
                self.scopes.pop();
                self.rank_two_depth -= 1;
            }
            TypeKind::Function { params, return_type, contexts, .. } => {
                self.uses_callable_contexts |= !contexts.is_empty();
                self.declared_inputs(params, false);
                self.visit_type(return_type);
                for context in &contexts.requirements {
                    self.context(context);
                }
            }
            TypeKind::PureCallable(function) => {
                self.uses_pure_callables = true;
                if !function.kind.permits_callable_purity() {
                    self.fail("pure callable requires a synchronous Verum function type");
                }
                self.visit_type(function);
            }
            TypeKind::Tuple(elements) => self.declared_inputs(elements, true),
            TypeKind::CallableInput { .. } => self.fail("a callable value input belongs directly in its parameter list"),
            TypeKind::Existential { bounds, .. } => self.bounds(bounds),
            TypeKind::DynProtocol { bounds, bindings } => {
                if bindings.as_ref().is_some_and(|list| !list.is_empty())
                    || bounds.iter().any(|bound| matches!(
                        bound.kind,
                        TypeBoundKind::GenericProtocol(_)
                            | TypeBoundKind::AssociatedTypeBound { .. }
                            | TypeBoundKind::AssociatedTypeEquality { .. }
                    ))
                {
                    self.uses_applied_dynamic = true;
                }
                self.bounds(bounds);
                walk_type(self, ty);
            }
            _ => walk_type(self, ty),
        }
    }
    fn visit_expr(&mut self, expression: &crate::Expr) {
        if self.error.is_none() {
            walk_expr(self, expression);
        }
    }
}

// A serialization walk bounds *every* retained AST field, including token trees,
// attributes and expression forms that the semantic visitor does not interpret.
// No bytes are produced. Root body is skipped before it can consume any budget.
const MAX_DEPTH: usize = 128;
const MAX_NODES: usize = 65_536;
const MAX_TEXT_BYTES: usize = 1_048_576;

#[derive(Debug)]
struct BudgetError(Text);
impl std::fmt::Display for BudgetError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
    }
}
impl std::error::Error for BudgetError {}
impl serde::ser::Error for BudgetError {
    fn custom<T: std::fmt::Display>(message: T) -> Self {
        Self(format!("{message}").into())
    }
}
struct Budget {
    nodes: usize,
    bytes: usize,
    skip_root_type_body: bool,
    finite_literals: bool,
}
impl Budget {
    fn new() -> Self {
        Self {
            nodes: 0,
            bytes: 0,
            skip_root_type_body: false,
            finite_literals: false,
        }
    }
    fn visit<T: ?Sized + Serialize>(
        &mut self,
        value: &T,
        depth: usize,
    ) -> std::result::Result<(), BudgetError> {
        if depth > MAX_DEPTH || self.nodes >= MAX_NODES {
            return Err(BudgetError(
                "source signature exceeds its structural budget".into(),
            ));
        }
        self.nodes += 1;
        value.serialize(Frame {
            budget: self,
            depth,
        })
    }
    fn text(&mut self, bytes: usize) -> std::result::Result<(), BudgetError> {
        self.bytes = self
            .bytes
            .checked_add(bytes)
            .ok_or_else(|| BudgetError("source signature text budget overflow".into()))?;
        if self.bytes > MAX_TEXT_BYTES {
            return Err(BudgetError(
                "source signature exceeds its text budget".into(),
            ));
        }
        Ok(())
    }
}
fn check_size(function: &FunctionDecl) -> Result<()> {
    Budget::new().visit(function, 0).map_err(|error| error.0)
}

fn check_type_declaration_size(declaration: &crate::TypeDecl) -> Result<()> {
    use crate::decl::{ProtocolBody, ProtocolItemKind, TypeDeclBody};
    let mut budget = Budget::new();
    let check = |budget: &mut Budget| -> std::result::Result<(), BudgetError> {
        match &declaration.body {
            TypeDeclBody::Protocol(body) | TypeDeclBody::Coinductive(body) => {
                // Bound every outer field without traversing the excluded
                // executable bodies. The direct copier uses the same boundary.
                budget.skip_root_type_body = true;
                budget.visit(declaration, 0)?;
                budget.skip_root_type_body = false;
                let ProtocolBody {
                    is_context,
                    extends,
                    generic_where_clause,
                    items,
                    declared_default_methods,
                } = body;
                budget.visit(declared_default_methods, 1)?;
                budget.visit(is_context, 1)?;
                budget.visit(extends, 1)?;
                budget.visit(generic_where_clause, 1)?;
                for item in items {
                    match &item.kind {
                        ProtocolItemKind::Function { decl, .. } => {
                            budget.visit(&item.span, 1)?;
                            // At this root, the serializer omits only decl.body.
                            budget.visit(decl, 0)?;
                        }
                        _ => budget.visit(item, 1)?,
                    }
                }
            }
            _ => budget.visit(declaration, 0)?,
        }
        Ok(())
    };
    check(&mut budget).map_err(|error| error.0)
}
struct Frame<'a> {
    budget: &'a mut Budget,
    depth: usize,
}
struct Compound<'a> {
    frame: Frame<'a>,
    skip_body: bool,
}
macro_rules! primitive {
    ($($name:ident($ty:ty)),* $(,)?) => { $(fn $name(self, _: $ty) -> std::result::Result<(), BudgetError> { Ok(()) })* };
}
impl<'a> serde::Serializer for Frame<'a> {
    type Ok = ();
    type Error = BudgetError;
    type SerializeSeq = Compound<'a>;
    type SerializeTuple = Compound<'a>;
    type SerializeTupleStruct = Compound<'a>;
    type SerializeTupleVariant = Compound<'a>;
    type SerializeMap = Compound<'a>;
    type SerializeStruct = Compound<'a>;
    type SerializeStructVariant = Compound<'a>;
    primitive!(
        serialize_bool(bool),
        serialize_i8(i8),
        serialize_i16(i16),
        serialize_i32(i32),
        serialize_i64(i64),
        serialize_i128(i128),
        serialize_u8(u8),
        serialize_u16(u16),
        serialize_u32(u32),
        serialize_u64(u64),
        serialize_u128(u128),
        serialize_char(char)
    );
    fn serialize_f32(self, value: f32) -> std::result::Result<(), BudgetError> {
        self.serialize_f64(f64::from(value))
    }
    fn serialize_f64(self, value: f64) -> std::result::Result<(), BudgetError> {
        if self.budget.finite_literals && !value.is_finite() {
            return Err(BudgetError("nonfinite source literal in implementation".into()));
        }
        Ok(())
    }
    fn serialize_str(self, value: &str) -> std::result::Result<(), BudgetError> {
        self.budget.text(value.len())
    }
    fn serialize_bytes(self, value: &[u8]) -> std::result::Result<(), BudgetError> {
        self.budget.text(value.len())
    }
    fn serialize_none(self) -> std::result::Result<(), BudgetError> {
        Ok(())
    }
    fn serialize_some<T: ?Sized + Serialize>(
        self,
        value: &T,
    ) -> std::result::Result<(), BudgetError> {
        self.budget.visit(value, self.depth + 1)
    }
    fn serialize_unit(self) -> std::result::Result<(), BudgetError> {
        Ok(())
    }
    fn serialize_unit_struct(self, _: &'static str) -> std::result::Result<(), BudgetError> {
        Ok(())
    }
    fn serialize_unit_variant(
        self,
        _: &'static str,
        _: u32,
        _: &'static str,
    ) -> std::result::Result<(), BudgetError> {
        Ok(())
    }
    fn serialize_newtype_struct<T: ?Sized + Serialize>(
        self,
        _: &'static str,
        value: &T,
    ) -> std::result::Result<(), BudgetError> {
        self.budget.visit(value, self.depth + 1)
    }
    fn serialize_newtype_variant<T: ?Sized + Serialize>(
        self,
        _: &'static str,
        _: u32,
        _: &'static str,
        value: &T,
    ) -> std::result::Result<(), BudgetError> {
        self.budget.visit(value, self.depth + 1)
    }
    fn serialize_seq(self, _: Option<usize>) -> std::result::Result<Compound<'a>, BudgetError> {
        Ok(Compound {
            frame: self,
            skip_body: false,
        })
    }
    fn serialize_tuple(self, _: usize) -> std::result::Result<Compound<'a>, BudgetError> {
        self.serialize_seq(None)
    }
    fn serialize_tuple_struct(
        self,
        _: &'static str,
        _: usize,
    ) -> std::result::Result<Compound<'a>, BudgetError> {
        self.serialize_seq(None)
    }
    fn serialize_tuple_variant(
        self,
        _: &'static str,
        _: u32,
        _: &'static str,
        _: usize,
    ) -> std::result::Result<Compound<'a>, BudgetError> {
        self.serialize_seq(None)
    }
    fn serialize_map(self, _: Option<usize>) -> std::result::Result<Compound<'a>, BudgetError> {
        self.serialize_seq(None)
    }
    fn serialize_struct(
        self,
        name: &'static str,
        _: usize,
    ) -> std::result::Result<Compound<'a>, BudgetError> {
        let skip_body = self.depth == 0
            && (name == "FunctionDecl" || (name == "TypeDecl" && self.budget.skip_root_type_body));
        Ok(Compound {
            frame: self,
            skip_body,
        })
    }
    fn serialize_struct_variant(
        self,
        _: &'static str,
        _: u32,
        _: &'static str,
        _: usize,
    ) -> std::result::Result<Compound<'a>, BudgetError> {
        self.serialize_seq(None)
    }
}
macro_rules! compound {
    ($trait:ident, $method:ident) => {
        impl serde::ser::$trait for Compound<'_> {
            type Ok = ();
            type Error = BudgetError;
            fn $method<T: ?Sized + Serialize>(
                &mut self,
                value: &T,
            ) -> std::result::Result<(), BudgetError> {
                self.frame.budget.visit(value, self.frame.depth + 1)
            }
            fn end(self) -> std::result::Result<(), BudgetError> {
                Ok(())
            }
        }
    };
}
compound!(SerializeSeq, serialize_element);
compound!(SerializeTuple, serialize_element);
compound!(SerializeTupleStruct, serialize_field);
compound!(SerializeTupleVariant, serialize_field);
impl serde::ser::SerializeMap for Compound<'_> {
    type Ok = ();
    type Error = BudgetError;
    fn serialize_key<T: ?Sized + Serialize>(
        &mut self,
        value: &T,
    ) -> std::result::Result<(), BudgetError> {
        self.frame.budget.visit(value, self.frame.depth + 1)
    }
    fn serialize_value<T: ?Sized + Serialize>(
        &mut self,
        value: &T,
    ) -> std::result::Result<(), BudgetError> {
        self.frame.budget.visit(value, self.frame.depth + 1)
    }
    fn end(self) -> std::result::Result<(), BudgetError> {
        Ok(())
    }
}
impl serde::ser::SerializeStruct for Compound<'_> {
    type Ok = ();
    type Error = BudgetError;
    fn serialize_field<T: ?Sized + Serialize>(
        &mut self,
        name: &'static str,
        value: &T,
    ) -> std::result::Result<(), BudgetError> {
        if self.skip_body && name == "body" {
            return Ok(());
        }
        self.frame.budget.visit(value, self.frame.depth + 1)
    }
    fn end(self) -> std::result::Result<(), BudgetError> {
        Ok(())
    }
}
impl serde::ser::SerializeStructVariant for Compound<'_> {
    type Ok = ();
    type Error = BudgetError;
    fn serialize_field<T: ?Sized + Serialize>(
        &mut self,
        _: &'static str,
        value: &T,
    ) -> std::result::Result<(), BudgetError> {
        self.frame.budget.visit(value, self.frame.depth + 1)
    }
    fn end(self) -> std::result::Result<(), BudgetError> {
        Ok(())
    }
}

/// Retain the implementation header and associated assignments in their actual
/// source scope. Runtime method bodies have separate executable authorities.
/// Retained proof obligations remain syntax, not proof certificates.
/// Validate the retained fields before cloning, including nested AST data.
pub fn source_associated_implementation(
    declaration: &crate::decl::ImplDecl,
) -> Result<crate::decl::ImplDecl> {
    source_associated_implementation_items(
        declaration,
        &declaration.items.iter().collect::<Vec<_>>(),
    )
}

/// Capture exactly the items admitted for the compilation target.
pub fn source_associated_implementation_items(
    declaration: &crate::decl::ImplDecl,
    selected_items: &[&crate::decl::ImplItem],
) -> Result<crate::decl::ImplDecl> {
    use crate::decl::{ImplDecl, ImplItemKind};
    let ImplDecl {
        is_unsafe,
        generics,
        kind,
        generic_where_clause,
        meta_where_clause,
        specialize_attr,
        items: _,
        span,
    } = declaration;
    let items = selected_items;
    let mut budget = Budget::new();
    budget
        .visit(
            &(
                is_unsafe,
                generics,
                kind,
                generic_where_clause,
                meta_where_clause,
                specialize_attr,
                span,
            ),
            0,
        )
        .map_err(|error| error.0)?;
    for item in items {
        match &item.kind {
            ImplItemKind::Type { .. } | ImplItemKind::Const { .. } | ImplItemKind::Proof { .. } => {
                budget.visit(item, 1).map_err(|error| error.0)?
            }
            ImplItemKind::Function(function) => {
                check_size(function)?;
                budget
                    .visit(&(&item.attributes, &item.visibility, &item.span), 1)
                    .map_err(|error| error.0)?;
            }
        }
    }
    let retained = ImplDecl {
        is_unsafe: *is_unsafe,
        generics: generics.clone(),
        kind: kind.clone(),
        generic_where_clause: generic_where_clause.clone(),
        meta_where_clause: meta_where_clause.clone(),
        specialize_attr: specialize_attr.clone(),
        span: *span,
        items: items
            .iter()
            .map(|item| match &item.kind {
                ImplItemKind::Type { .. }
                | ImplItemKind::Const { .. }
                | ImplItemKind::Proof { .. } => (*item).clone(),
                ImplItemKind::Function(function) => crate::decl::ImplItem {
                    attributes: item.attributes.clone(),
                    visibility: item.visibility.clone(),
                    span: item.span,
                    kind: ImplItemKind::Function(copy_function_signature(function)),
                },
            })
            .collect(),
    };
    validate_source_associated_implementation(&retained)?;
    Ok(retained)
}

/// Bounded syntax and binder closure only. This does not prove conformance,
/// method availability, associated equalities or specialization coverage.
pub fn validate_source_associated_implementation(
    declaration: &crate::decl::ImplDecl,
) -> Result<()> {
    scan_source_associated_implementation(declaration).map(|_| ())
}

fn scan_source_associated_implementation(
    declaration: &crate::decl::ImplDecl,
) -> Result<SignatureScan> {
    scan_implementation(declaration, Budget::new())
}

/// Binary floating point also represents values the source JSON carrier
/// could never admit. Enforce that boundary during the existing size walk.
pub(crate) fn validate_replay_implementation(declaration: &crate::decl::ImplDecl) -> Result<()> {
    let mut budget = Budget::new();
    budget.finite_literals = true;
    scan_implementation(declaration, budget).map(|_| ())
}

fn scan_implementation(
    declaration: &crate::decl::ImplDecl,
    mut budget: Budget,
) -> Result<SignatureScan> {
    use crate::decl::{ImplItemKind, ImplKind};
    use crate::ty::GenericArg;
    budget
        .visit(declaration, 0)
        .map_err(|error| error.0)?;
    let (for_type, protocol_args) = match &declaration.kind {
        ImplKind::Inherent(target) => (target, &[][..]),
        ImplKind::Protocol { protocol, protocol_args, for_type } => {
            if protocol.segments.is_empty() {
                return Err("implementation carrier has no protocol identity".into());
            }
            (for_type, protocol_args.as_slice())
        }
    };
    let mut scan = SignatureScan::new(true);
    scan.nominal_depth = 1;
    scan.push_generics(&declaration.generics);
    scan.visit_type(for_type);
    for argument in protocol_args {
        match argument {
            GenericArg::Type(ty) => scan.visit_type(ty),
            GenericArg::Const(expression) => scan.visit_expr(expression),
            GenericArg::Binding(binding) => scan.visit_type(&binding.ty),
            GenericArg::Lifetime(_) => {}
        }
    }
    if let Some(clause) = &declaration.generic_where_clause {
        for predicate in &clause.predicates {
            if let WherePredicateKind::DelegatedReceiverResults(results) = &predicate.kind {
                if scan.uses_delegated_receiver_results || !delegated_receiver::valid(declaration, results) {
                    return Err("invalid or duplicate delegated result in a protocol implementation".into());
                }
                scan.uses_delegated_receiver_results = true;
            } else if let WherePredicateKind::ImplementationReceiverApplications(conditions) = &predicate.kind {
                if scan.uses_implementation_receiver_applications
                    || !consumed_applications::valid_implementation_applications(declaration, conditions) {
                    return Err("invalid or duplicate consuming receiver in a protocol implementation".into());
                }
                scan.uses_borrowed_input_applications |= consumed_applications::has_borrowed_input(conditions);
                scan.uses_implementation_receiver_applications = true;
                scan.uses_builtin_receiver_arguments |= consumed_applications::has_builtin(conditions);
            } else {
                scan.requires_constraint_classification |= matches!(predicate.kind, WherePredicateKind::Value { .. });
                scan.visit_where_predicate(predicate);
            }
        }
    }
    if let Some(clause) = &declaration.meta_where_clause {
        scan.visit_where_clause(clause);
    }
    if let Some(clause) = declaration
        .specialize_attr
        .as_ref()
        .and_then(|attribute| attribute.when_clause.as_ref())
    {
        scan.generic_where_clause(Some(clause));
    }
    let mut names = verum_common::Set::new();
    for item in &declaration.items {
        let name = match &item.kind {
            ImplItemKind::Function(function) => &function.name,
            ImplItemKind::Type { name, .. } | ImplItemKind::Const { name, .. } => name,
            ImplItemKind::Proof { axiom_name, .. } => axiom_name,
        };
        if name.name.is_empty() || !names.insert(name.name.clone()) {
            return Err("implementation carrier has an empty or repeated declaration".into());
        }
        scan.attributes(&item.attributes);
        match &item.kind {
            ImplItemKind::Function(function) => {
                if function.body.is_some() {
                    return Err("associated implementation carrier contains a method body".into());
                }
                let nominal_depth = scan.nominal_depth;
                let inherent = matches!(declaration.kind, ImplKind::Inherent(_));
                if pure_write_evidence(function) == Some(PureWriteEvidence::Protocol) {
                    return Err("a selected implementation cannot supply a protocol purity requirement".into());
                }
                if has_protocol_pure_callable_results(function) {
                    return Err("a selected implementation cannot publish a protocol-selection contract".into());
                }
                let forwarded = checked_forwarded_borrowed_call(function).is_some();
                let shared_origin = checked_shared_receiver_origin(function).is_some();
                let shared_mappers = checked_shared_receiver_mappers(function).is_some();
                if checked_payload_only_inputs(function).is_some() {
                    return Err("payload-only inputs belong to free function declarations".into());
                }
                if shared_mappers && declaration.is_unsafe {
                    return Err("shared receiver mappers require a safe implementation".into());
                }
                if shared_origin && (inherent || !declaration.generics.is_empty() || declaration.is_unsafe) {
                    return Err("shared receiver origin requires a concrete protocol implementation".into());
                }
                if inherent && forwarded {
                    return Err(
                        "a forwarded borrowed call needs a selected protocol implementation".into(),
                    );
                }
                if has_checked_parameter_await(function) && (!inherent || !function.is_method()) {
                    return Err("a selected await result needs its inherent receiver".into());
                }
                let selected = checked_implementation_parameter_results(function).is_some() || forwarded || shared_origin;
                if selected && inherent && !needs_checked_parameter_writes(function) || !inherent && checked_static_borrowed_parameter_results(function).is_some() {
                    return Err("borrowed parameter-result requirement belongs to a different implementation".into());
                }
                if inherent || selected || shared_mappers {
                    if checked_borrowed_parameter_results(function).is_some() && !(inherent && function.is_method() && has_checked_parameter_await(function)) {
                        return Err("an implementation member cannot publish a free borrowed parameter-result requirement".into());
                    }
                    scan.nominal_depth = 0;
                }
                scan.visit_function(function);
                scan.nominal_depth = nominal_depth;
            }
            ImplItemKind::Type {
                type_params, ty, ..
            } => {
                scan.push_generics(type_params);
                scan.visit_type(ty);
                scan.scopes.pop();
            }
            ImplItemKind::Const { ty, value, .. } => {
                scan.visit_type(ty);
                scan.visit_expr(value);
            }
            ImplItemKind::Proof { tactic, .. } => {
                // Retain the obligation's source; serialization does not discharge it.
                scan.visit_tactic_expr(tactic);
            }
        }
    }
    scan.scopes.pop();
    scan.finish()?;
    Ok(scan)
}
