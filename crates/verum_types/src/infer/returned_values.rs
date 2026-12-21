//! Source-owned result derivations for direct values and structural projections.
mod static_callback;
mod selected_shared_origin;
mod shared_receiver_mappers;
mod retained_factory;
use super::TypeChecker;
use super::callable_properties::CheckedProjection;
use crate::context::{BorrowedVariantCase, CounterAccess, CounterAddress, InputFieldWrite, ReturnedValue, ReturnedValueNode};
use crate::ty::{RecordReceiver, Type};
use verum_ast::{
    BinOp, Expr, ExprKind, FunctionBody, FunctionDecl, FunctionParamKind, LiteralKind, PatternKind,
    StmtKind, TypeDeclBody,
};
use verum_common::{List, Map, Set, Shared, Text};

const MAX_RETURNED_VALUE_STEPS: usize = 4096;

#[derive(Clone, Copy, PartialEq)]
enum ReceiverProjection {
    Address,
    /// Evidence about a callee's writes only. Borrowing the slot holding
    /// a reference does not identify the place that reference points to.
    PreservesSlots,
    ReferenceSlot,
    RetainedValue,
    StoredLoan,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ResultInputs {
    None,
    ReceiverPayload,
    ReceiverPlace,
    ReceiverAndPayload,
    RemovedElement,
    ExcludingArgument(usize),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ReceiverLoan {
    None,
    Payload,
    Place,
    PlaceAndPayload,
}

struct ScalarCallProof {
    parameters: List<Type>,
    receiver: Option<Type>,
    result: Type,
    structural: bool,
    writes_through_borrow: bool,
}

/// Call spans in an imported body belong to its declaring type checker.
/// Keep their verified signatures with the body until the caller supplies
/// the concrete receiver and operand types.
pub(super) struct CheckedBorrowedMethod {
    pub(super) body: Shared<ReturnedValue>,
    calls: Option<Map<verum_ast::Span, ScalarCallProof>>,
}

struct ReturnedBodyTypes {
    nodes: List<Type>,
    writes: List<Type>,
    writes_through_borrow: bool,
}

#[derive(Clone, Copy)]
enum CallInputUse {
    Observed,
    Transferred,
    Enclosed,
    Discarded,
}

/// An operand used once, as a whole, in a tree of literal constructors.
/// Repeated operands may be copied. Calls, projections, assignments and dead
/// intermediate values need their own ownership derivations.
fn constructor_inputs(body: &ReturnedValue) -> Option<List<bool>> {
    use ReturnedValueNode as Node;
    if !body.locals.is_empty() || !body.writes.is_empty()
        || !matches!(body.nodes.get(body.result)?, Node::Tuple(_) | Node::Record { .. } | Node::Variant { .. })
    {
        return None;
    }
    let mut used: List<bool> = (0..body.nodes.len()).map(|_| false).collect();
    used[body.result] = true;
    for (index, node) in body.nodes.iter().enumerate().rev() {
        if !used[index] {
            if matches!(node, Node::Parameter(_) | Node::Receiver) { continue; }
            return None;
        }
        let mut take = |child: usize| {
            if child >= index || used[child] { return None; }
            used[child] = true;
            Some(())
        };
        match node {
            Node::Tuple(parts) | Node::Variant { fields: parts, .. } => {
                for &child in parts { take(child)?; }
            }
            Node::Record { fields, .. } => {
                for (_, child) in fields { take(*child)?; }
            }
            Node::Parameter(_) | Node::Literal(_) => {}
            _ => return None,
        }
    }
    Some(used)
}

/// One pattern binding is moved into a fresh record, tuple or sum result.
/// The caller checks the concrete source payload against each declared slot.
pub(super) fn enclosing_constructor(
    checker: &TypeChecker,
    value: &Expr,
    binding: &Text,
) -> Option<ReturnedValue> {
    let bindings = Map::from_iter([(binding.clone(), 0)]);
    let mut nodes = List::from_single(ReturnedValueNode::Parameter(0));
    let result = append_value(checker, value, &bindings, &mut nodes, true, None)?;
    let body = ReturnedValue { nodes, result, locals: List::new(), writes: List::new() };
    constructor_inputs(&body)?[0].then_some(body)
}

fn unparen(mut expression: &Expr) -> &Expr {
    while let ExprKind::Paren(inner) = &expression.kind {
        expression = inner;
    }
    expression
}

/// Weakening exclusivity preserves the referent, not the permission to write.
/// Nominal identity and reference tier must remain exact; this is not a Deref
/// conversion, a new borrow of the reference slot, or type unification.
fn is_shared_reborrow(actual: &Type, selected: &Type) -> bool {
    match (actual, selected) {
        (Type::Reference { mutable: true, inner: actual },
         Type::Reference { mutable: false, inner: selected })
        | (Type::CheckedReference { mutable: true, inner: actual },
           Type::CheckedReference { mutable: false, inner: selected })
        | (Type::UnsafeReference { mutable: true, inner: actual },
           Type::UnsafeReference { mutable: false, inner: selected }) => actual == selected,
        _ => false,
    }
}

/// A closed structural body: explicit values and direct field assignments.
/// Branches, loops and selected calls need the same typed proof at their use;
/// unknown control flow and hidden inputs keep the conservative caller rule.
/// Assignment targets are validated against the selected types before use;
/// source syntax alone never proves that a write preserves stored loans.
pub(super) fn returned_value(
    checker: &TypeChecker,
    function: &FunctionDecl,
) -> Option<Shared<ReturnedValue>> {
    let body = returned_source_body(checker, function)?;
    // A whole receiver transfers its destruction obligation to the caller.
    // Moving a field out requires a proof about the remaining fields.
    if function.params.first().is_some_and(|parameter| matches!(parameter.kind,
        FunctionParamKind::SelfValue | FunctionParamKind::SelfValueMut)) && !body.forwards_receiver() {
        return None;
    }
    Some(Shared::new(body))
}

fn returned_source_body(checker: &TypeChecker, function: &FunctionDecl) -> Option<ReturnedValue> {
    returned_body(checker, function, BodyUse::Value)
}

#[path = "returned_values/scoped_observers.rs"]
mod scoped_observers;
#[path = "returned_values/ready_payload.rs"]
mod ready_payload;
#[path = "returned_values/ready_poll.rs"]
mod ready_poll;

/// The selected borrowed-method proof checks every possible destination before
/// admitting a result. Conditional writes are possible writes in that proof.
pub(super) fn borrowed_operand_body(checker: &mut TypeChecker, function: &FunctionDecl) -> Option<Shared<ReturnedValue>> {
    let mut body = returned_body(checker, function, BodyUse::BorrowedOperands)?;
    scoped_observers::observe(checker, &mut body);
    Some(Shared::new(body))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum BodyUse {
    Value,
    BorrowedOperands,
    RemovedElement,
}

fn returned_body(
    checker: &TypeChecker, function: &FunctionDecl, usage: BodyUse,
) -> Option<ReturnedValue> {
    let allow_conditional_writes = usage == BodyUse::BorrowedOperands;
    if !super::callable_properties::has_explicit_source_semantics(function) {
        return None;
    }
    let mut nodes = List::new();
    let mut bindings = Map::new();
    let mut locals = List::new();
    let mut writes = List::new();
    let mut argument = 0;
    if function.params.len() > MAX_RETURNED_VALUE_STEPS { return None; }
    let scoped = verum_ast::source_signature::scoped_borrow_positions(function, &Default::default()).ok()?;
    for (index, parameter) in function.params.iter().enumerate() {
        // A validated scoped borrow restricts where the input address may go.
        // The selected body still determines which fields its result copies.
        if !parameter.attributes.is_empty()
            && (parameter.attributes.len() != 1 || !scoped.contains(&index))
        {
            return None;
        }
        let (name, node) = match &parameter.kind {
            FunctionParamKind::Regular {
                pattern,
                default_value: None,
                ..
            } => {
                let PatternKind::Ident {
                    name,
                    by_ref: false,
                    subpattern: None,
                    ..
                } = &pattern.kind
                else {
                    return None;
                };
                let node = ReturnedValueNode::Parameter(argument);
                argument += 1;
                (name.name.clone(), node)
            }
            FunctionParamKind::SelfValue | FunctionParamKind::SelfValueMut
            | FunctionParamKind::SelfRef | FunctionParamKind::SelfRefMut if index == 0 => {
                (Text::from("self"), ReturnedValueNode::Receiver)
            }
            _ => return None,
        };
        if bindings.insert(name, nodes.len()).is_some() {
            return None;
        }
        nodes.push(node);
    }
    let (mut statements, value) = match function.body.as_ref()? {
        FunctionBody::Expr(value) => (&[][..], Some(value)),
        FunctionBody::Block(block) => match block.expr.as_deref() {
            Some(value) => (block.stmts.as_slice(), Some(value)),
            None => match block.stmts.last() {
                Some(last) if last.attributes.is_empty() => match &last.kind {
                    StmtKind::Expr { expr, .. } => match &expr.kind {
                        ExprKind::Return(value) => (
                            &block.stmts.as_slice()[..block.stmts.len() - 1],
                            value.as_deref(),
                        ),
                        _ => (block.stmts.as_slice(), None),
                    },
                    _ => (block.stmts.as_slice(), None),
                },
                _ => (block.stmts.as_slice(), None),
            },
        },
    };
    // A leading guard returns before the subsequent statements run. Keep
    // its value as a distinct alternative, including the condition's uses,
    // so callers retain inputs from every possible normal return.
    let mut exits = List::new();
    while let Some((first, rest)) = statements.split_first() {
        let Some((condition, prefix, returned)) = guarded_return(first) else { break; };
        if nodes.len() >= MAX_RETURNED_VALUE_STEPS || exits.len() >= MAX_RETURNED_VALUE_STEPS {
            return None;
        }
        let condition = append_expression(checker, condition, &bindings, &mut nodes)?;
        let returned = if prefix.is_empty() {
            append_expression(checker, returned, &bindings, &mut nodes)?
        } else {
            if !allow_conditional_writes { return None; }
            let mut arm = bindings.clone();
            append_statements(checker, prefix, None, &mut arm, &mut nodes, &mut locals, &mut writes)?;
            append_expression(checker, returned, &arm, &mut nodes)?
        };
        exits.push((condition, returned));
        statements = rest;
    }
    let control = value.filter(|value| matches!(unparen(value).kind,
        ExprKind::If { .. } | ExprKind::While { .. } | ExprKind::Block(_))
        && control_tail_is_unit(value));
    append_statements(checker, statements, control, &mut bindings, &mut nodes, &mut locals, &mut writes)?;
    let value = value.filter(|_| control.is_none());
    let mut result = match value {
        Some(value) if allow_conditional_writes
            && let ExprKind::If { condition, then_branch, else_branch: Some(other) } = &unparen(value).kind
            && (!then_branch.stmts.is_empty() || matches!(&unparen(other).kind, ExprKind::Block(branch) if !branch.stmts.is_empty())) =>
        {
            // Every arm contributes its possible writes, even when it returns
            // a value without references. A later call can observe those writes.
            let [verum_ast::expr::ConditionKind::Expr(test)] = condition.conditions.as_slice() else { return None };
            let condition = append_expression(checker, test, &bindings, &mut nodes)?;
            let mut arm = |block: &verum_ast::Block| {
                let mut scope = bindings.clone();
                append_statements(checker, &block.stmts, None, &mut scope, &mut nodes, &mut locals, &mut writes)?;
                append_expression(checker, block.expr.as_deref()?, &scope, &mut nodes)
            };
            let left = arm(then_branch)?;
            let right = if let ExprKind::Block(block) = &unparen(other).kind {
                arm(block)?
            } else {
                append_expression(checker, other, &bindings, &mut nodes)?
            };
            if nodes.len() >= MAX_RETURNED_VALUE_STEPS { return None; }
            nodes.push(ReturnedValueNode::Choice { condition, arms: [left, right] });
            nodes.len() - 1
        }
        Some(value) => append_expression(checker, value, &bindings, &mut nodes)?,
        None => {
            let index = nodes.len();
            nodes.push(ReturnedValueNode::Literal(Type::Unit));
            index
        }
    };
    for (condition, early) in exits.into_iter().rev() {
        if nodes.len() >= MAX_RETURNED_VALUE_STEPS { return None; }
        let joined = nodes.len();
        nodes.push(ReturnedValueNode::Choice { condition, arms: [early, result] });
        result = joined;
    }
    if usage != BodyUse::RemovedElement
        && nodes.iter().any(|node| matches!(node, ReturnedValueNode::StoredElement { take: true, .. }))
    { return None; }
    Some(ReturnedValue { nodes, result, locals, writes })
}

fn guarded_return(statement: &verum_ast::Stmt) -> Option<(&Expr, &[verum_ast::Stmt], &Expr)> {
    if !statement.attributes.is_empty() { return None; }
    let StmtKind::Expr { expr, .. } = &statement.kind else { return None; };
    let ExprKind::If { condition, then_branch, else_branch: None } = &unparen(expr).kind else { return None; };
    let (prefix, tail) = match then_branch.expr.as_deref() {
        Some(value) => (then_branch.stmts.as_slice(), value),
        None => {
            let (stmt, prefix) = then_branch.stmts.split_last()?;
            if !stmt.attributes.is_empty() { return None; }
            let StmtKind::Expr { expr, .. } = &stmt.kind else { return None; };
            (prefix, expr)
        }
    };
    let ExprKind::Return(Some(value)) = &unparen(tail).kind else { return None; };
    let [verum_ast::expr::ConditionKind::Expr(test)] = condition.conditions.as_slice() else { return None; };
    Some((test, prefix, value))
}

/// Do not invent a Unit result for an unannotated value-producing branch.
/// This proof only flattens control flow whose tail is structurally Unit.
fn control_tail_is_unit(value: &Expr) -> bool {
    let mut pending = List::from_iter([value]);
    let mut remaining = MAX_RETURNED_VALUE_STEPS;
    while let Some(value) = pending.pop() {
        let Some(next) = remaining.checked_sub(1) else { return false; };
        remaining = next;
        match &unparen(value).kind {
            ExprKind::While { .. } => (),
            ExprKind::Block(block) => {
                if let Some(value) = &block.expr { pending.push(value); }
            }
            ExprKind::If { then_branch, else_branch, .. } => {
                if let Some(value) = &then_branch.expr { pending.push(value); }
                if let Some(value) = else_branch { pending.push(value); }
            }
            ExprKind::Binary { op, .. } if op.is_assignment() => (),
            ExprKind::Break { value: None, .. } | ExprKind::Continue { .. } => (),
            _ => return false,
        }
        if pending.len() > remaining { return false; }
    }
    true
}

/// Flatten all possible scalar writes, preserving lexical scopes. A loop does
/// not need unrolling: every admitted write preserves the same stored loans.
/// Unknown control flow, mutable locals and early value returns stay unknown.
fn append_statements(
    checker: &TypeChecker,
    statements: &[verum_ast::Stmt],
    tail: Option<&Expr>,
    bindings: &mut Map<Text, usize>,
    nodes: &mut List<ReturnedValueNode>,
    locals: &mut List<usize>,
    writes: &mut List<InputFieldWrite>,
) -> Option<()> {
    enum Work<'a> {
        Statement(&'a verum_ast::Stmt),
        Expression(&'a Expr),
        Block(&'a verum_ast::Block, usize),
        Restore(Map<Text, usize>, usize),
    }
    let mut pending = List::new();
    if let Some(tail) = tail { pending.push(Work::Expression(tail)); }
    if statements.len() > MAX_RETURNED_VALUE_STEPS { return None; }
    pending.extend(statements.iter().rev().map(Work::Statement));
    let mut loops = 0;
    let mut remaining = MAX_RETURNED_VALUE_STEPS;
    while let Some(work) = pending.pop() {
        remaining = remaining.checked_sub(1)?;
        if pending.len() > remaining || nodes.len() > MAX_RETURNED_VALUE_STEPS { return None; }
        match work {
            Work::Restore(previous, depth) => { *bindings = previous; loops = depth; }
            Work::Block(block, depth) => {
                remaining = remaining.checked_sub(bindings.len())?;
                if block.stmts.len() > remaining { return None; }
                pending.push(Work::Restore(bindings.clone(), loops));
                loops = depth;
                if let Some(tail) = &block.expr { pending.push(Work::Expression(tail)); }
                pending.extend(block.stmts.iter().rev().map(Work::Statement));
            }
            Work::Statement(statement) => {
                if !statement.attributes.is_empty() { return None; }
                match &statement.kind {
                    StmtKind::Let {
                        pattern,
                        ty: None,
                        value: Some(value),
                    } => {
                        let PatternKind::Ident {
                            name,
                            mutable: false,
                            by_ref: false,
                            subpattern: None,
                        } = &pattern.kind
                        else {
                            return None;
                        };
                        let result = append_expression(checker, value, bindings, nodes)?;
                        bindings.insert(name.name.clone(), result);
                        locals.push(result);
                    }
                    StmtKind::Expr { expr, .. } => pending.push(Work::Expression(expr)),
                    _ => return None,
                }
            }
            Work::Expression(expression) => match &unparen(expression).kind {
                ExprKind::Block(block) => pending.push(Work::Block(block, loops)),
                ExprKind::If { condition, then_branch, else_branch } => {
                    if condition.conditions.len() > remaining { return None; }
                    for condition in &condition.conditions {
                        let verum_ast::expr::ConditionKind::Expr(condition) = condition else { return None; };
                        let source = append_expression(checker, condition, bindings, nodes)?;
                        nodes.push(ReturnedValueNode::Condition(source));
                    }
                    if let Some(branch) = else_branch { pending.push(Work::Expression(branch)); }
                    pending.push(Work::Block(then_branch, loops));
                }
                ExprKind::While { label: None, condition, body, invariants, decreases }
                    if invariants.is_empty() && decreases.is_empty() =>
                {
                    let source = append_expression(checker, condition, bindings, nodes)?;
                    nodes.push(ReturnedValueNode::Condition(source));
                    pending.push(Work::Block(body, loops + 1));
                }
                ExprKind::Break { label: None, value: None } | ExprKind::Continue { label: None }
                    if loops > 0 => (),
                ExprKind::Binary { op, left, right } if op.is_assignment() => {
                    let mut fields = List::new();
                    let mut root = unparen(left);
                    while let ExprKind::Field { expr, field } = &root.kind {
                        fields.push(field.name.clone());
                        root = unparen(expr);
                    }
                    if let ExprKind::Unary { op: verum_ast::UnOp::Deref, expr } = &root.kind {
                        root = unparen(expr);
                    } else if fields.is_empty() {
                        return None;
                    }
                    fields.reverse();
                    let input = append_expression(checker, root, bindings, nodes)?;
                    if !matches!(
                        nodes.get(input)?,
                        ReturnedValueNode::Parameter(_) | ReturnedValueNode::Receiver
                    ) {
                        return None;
                    }
                    let mut value = append_expression(checker, right, bindings, nodes)?;
                    if *op != BinOp::Assign {
                        let left = append_expression(checker, left, bindings, nodes)?;
                        let right = value;
                        value = nodes.len();
                        nodes.push(ReturnedValueNode::Compound { op: *op, left, right });
                    }
                    writes.push(InputFieldWrite {
                        place: left.span,
                        input,
                        fields,
                        value,
                    });
                }
                _ => {
                    let value = append_expression(checker, expression, bindings, nodes)?;
                    locals.push(value);
                }
            },
        }
    }
    Some(())
}

/// Select a sum constructor in the declaration's lexical scope. A value with
/// the same spelling is a value receiver, not a constructor declaration.
fn variant_constructor(
    checker: &TypeChecker,
    receiver: &Expr,
    name: &Text,
    count: usize,
    bindings: &Map<Text, usize>,
) -> Option<Text> {
    let mut suffix = List::new();
    let mut root = unparen(receiver);
    while let ExprKind::Field { expr, field } = &root.kind {
        suffix.push(field.name.clone());
        root = unparen(expr);
    }
    let ExprKind::Path(path) = &root.kind else { return None; };
    let verum_ast::ty::PathSegment::Name(first) = path.segments.first()? else { return None; };
    if bindings.contains_key(&first.name) || checker.ctx.env.is_bound_value(&first.name) {
        return None;
    }
    let mut path = checker.path_to_string(path);
    for segment in suffix.iter().rev() {
        path = format!("{path}.{segment}").into();
    }
    declared_tuple_variant_owner(checker, &path, name, count)
}

pub(super) fn is_empty_source_variant(checker: &TypeChecker, value: &Expr, ty: &Type) -> bool {
    let ExprKind::Field { expr, field } = &unparen(value).kind else { return false; };
    let Some(owner) = variant_constructor(checker, expr, &field.name, 0, &Map::new()) else { return false; };
    checker.conversion_nominal_head(ty).is_some_and(|(result, _)| owner == result)
}

fn declared_tuple_variant_owner(checker: &TypeChecker, path: &str, name: &Text, count: usize) -> Option<Text> {
    let local = checker.declaring_source_type_declaration(path);
    let (declaration, key) = match &local {
        Some((declaration, owner)) => (
            &**declaration,
            TypeChecker::source_type_declaration_key(owner, &declaration.name.name),
        ),
        None => {
            // A reopened archive can supply the type behind a named mount.
            // Its precise declaration still owns the cases and their arities.
            let metadata = checker.core_metadata.as_ref()?;
            let key = checker.archive_type_key_in_scope(path)?;
            let descriptor = TypeChecker::metadata_type_with_declaring_key(metadata, &key)?;
            if !descriptor.is_public { return None; }
            let Some(declaration) = descriptor.source_declaration.as_ref() else {
                // Ordinary sums publish their cases and payload shapes directly.
                // The selected method's checked return type supplies the types
                // of their fields when the result tree is verified.
                use crate::core_metadata::{TypeDescriptorKind, VariantPayload};
                let TypeDescriptorKind::Variant { cases } = &descriptor.kind else { return None; };
                let case = cases.iter().find(|case| &case.name == name)?;
                return match &case.payload {
                    None if count == 0 => Some(key),
                    Some(VariantPayload::Tuple(fields)) if fields.len() == count => Some(key),
                    _ => None,
                };
            };
            (declaration, key)
        }
    };
    let TypeDeclBody::Variant(variants) = &declaration.body else { return None; };
    let variant = variants.iter().find(|variant| variant.name.name == *name)?;
    if !variant.generic_params.is_empty() || variant.where_clause.is_some()
        || !variant.attributes.is_empty() || variant.path_endpoints.is_some()
    {
        return None;
    }
    match &variant.data {
        None if count == 0 => (),
        Some(verum_ast::decl::VariantData::Tuple(fields)) if fields.len() == count => (),
        _ => return None,
    }
    Some(key)
}

/// After an exchange, successful arms may repackage values moved out of the
/// old variant. A newly formed reference or an opaque accessor is a different
/// source even when its nominal result has the same type.
pub(super) fn exchange_transfers_values(
    checker: &TypeChecker, statements: &[verum_ast::Stmt], replacement: &Expr,
    arms: &[verum_ast::pattern::MatchArm],
) -> bool {
    use ReturnedValueNode as Node;
    let constructor_value = |node: &Node| matches!(node, Node::Parameter(_) | Node::Literal(_)
        | Node::Tuple(_) | Node::Variant { .. } | Node::Record { .. });
    let mut remaining = MAX_RETURNED_VALUE_STEPS;
    // Construct the replacement from closed data. An earlier write or return,
    // or a call evaluated while forming the replacement, can change the old
    // value or supply a separate result.
    let mut locals = Map::new();
    let mut values = List::new();
    for statement in statements {
        let Some(next) = remaining.checked_sub(1) else { return false; };
        remaining = next;
        let StmtKind::Let { pattern, value: Some(value), .. } = &statement.kind else { return false; };
        let PatternKind::Ident { name, mutable: false, by_ref: false, subpattern: None } = &pattern.kind else { return false; };
        if !statement.attributes.is_empty() { return false; }
        let Some(index) = append_expression(checker, value, &locals, &mut values) else { return false; };
        if locals.insert(name.name.clone(), index).is_some() { return false; }
    }
    if append_expression(checker, replacement, &locals, &mut values).is_none()
        || !values.iter().all(constructor_value)
    { return false; }
    let Some(next) = remaining.checked_sub(values.len()) else { return false; };
    remaining = next;
    for arm in arms {
        let Some(next) = remaining.checked_sub(1) else { return false; };
        remaining = next;
        if arm.guard.is_some() || arm.with_clause.is_some() || !arm.attributes.is_empty() {
            return false;
        }
        let mut bindings = Map::new();
        let mut nodes = List::new();
        let parts = match &arm.pattern.kind {
            PatternKind::Wildcard | PatternKind::Variant { data: None, .. } => &[][..],
            PatternKind::Variant { data: Some(verum_ast::VariantPatternData::Tuple(parts)), .. } => parts.as_slice(),
            _ => return false,
        };
        let Some(next) = remaining.checked_sub(parts.len()) else { return false; };
        remaining = next;
        for part in parts {
            match &part.kind {
                PatternKind::Wildcard => (),
                PatternKind::Ident { name, by_ref: false, mutable: false, subpattern: None } => {
                    let index = nodes.len();
                    if bindings.insert(name.name.clone(), index).is_some() { return false; }
                    nodes.push(ReturnedValueNode::Parameter(index));
                }
                _ => return false,
            }
        }
        if append_expression(checker, &arm.body, &bindings, &mut nodes).is_none()
            || !nodes.iter().all(constructor_value)
        { return false; }
        let Some(next) = remaining.checked_sub(nodes.len()) else { return false; };
        remaining = next;
    }
    true
}

/// A borrowed sum lends its payload in place. Recognize all returning arms
/// and inspect the complete body of every terminal arm. Computed patterns,
/// guards, local cleanup and unproved calls keep the unknown-write rule.
fn borrowed_input_path(
    value: &Expr,
    bindings: &Map<Text, usize>,
    nodes: &[ReturnedValueNode],
) -> Option<(usize, List<Text>, bool)> {
    use verum_ast::UnOp;
    let ExprKind::Unary { op, expr } = &unparen(value).kind else { return None; };
    let mutable = match op { UnOp::Ref => false, UnOp::RefMut => true, _ => return None };
    let mut place = unparen(expr);
    let mut fields = List::new();
    while let ExprKind::Field { expr, field } = &place.kind {
        if fields.len() >= MAX_RETURNED_VALUE_STEPS { return None; }
        fields.push(field.name.clone());
        place = unparen(expr);
    }
    fields.reverse();
    let ExprKind::Path(path) = &place.kind else { return None; };
    let input = match path.segments.as_slice() {
        [verum_ast::PathSegment::SelfValue] => *bindings.get(&Text::from("self"))?,
        [verum_ast::PathSegment::Name(name)] => *bindings.get(&name.name)?,
        _ => return None,
    };
    if !matches!(nodes.get(input)?, ReturnedValueNode::Parameter(_) | ReturnedValueNode::Receiver) {
        return None;
    }
    Some((input, fields, mutable))
}

fn borrowed_variant_match(
    checker: &TypeChecker,
    scrutinee: &Expr,
    arms: &[verum_ast::pattern::MatchArm],
    bindings: &Map<Text, usize>,
    nodes: &[ReturnedValueNode],
) -> Option<ReturnedValueNode> {
    use verum_ast::VariantPatternData;
    let (input, fields, mutable) = borrowed_input_path(scrutinee, bindings, nodes)?;
    let mut remaining = MAX_RETURNED_VALUE_STEPS.checked_sub(arms.len())?;
    let mut owner = None;
    let mut cases = List::new();
    let mut traps = Set::new();
    let mut terminal_wildcard = false;
    for arm in arms {
        if terminal_wildcard || arm.guard.is_some() || arm.with_clause.is_some() || !arm.attributes.is_empty() {
            return None;
        }
        let mut body = unparen(&arm.body);
        while let ExprKind::Block(block) = &body.kind {
            remaining = remaining.checked_sub(1)?;
            if !block.stmts.is_empty() { return None; }
            body = unparen(block.expr.as_deref()?);
        }
        let (name, parts) = match &arm.pattern.kind {
            PatternKind::Wildcard => (None, &[][..]),
            PatternKind::Variant { path, data } => {
                let (variant, prefix) = path.segments.split_last()?;
                let verum_ast::PathSegment::Name(variant) = variant else { return None; };
                if prefix.is_empty() { return None; }
                let mut sum = path.clone();
                sum.segments.pop();
                let parts = match data {
                    None => &[][..],
                    Some(VariantPatternData::Tuple(parts)) => parts.as_slice(),
                    _ => return None,
                };
                let key = declared_tuple_variant_owner(checker, &checker.path_to_string(&sum), &variant.name, parts.len())?;
                if owner.as_ref().is_some_and(|previous| previous != &key) { return None; }
                owner = Some(key);
                (Some(variant.name.clone()), parts)
            }
            _ => return None,
        };
        remaining = remaining.checked_sub(parts.len())?;
        let mut bound = Map::new();
        for (index, part) in parts.iter().enumerate() {
            match &part.kind {
                PatternKind::Wildcard => (),
                PatternKind::Ident { name, by_ref: false, mutable: false, subpattern: None } => {
                    if bound.insert(name.name.clone(), index).is_some() { return None; }
                }
                _ => return None,
            }
        }
        let returned_field = match &body.kind {
            ExprKind::Path(path) => Some(*bound.get(&path.as_ident()?.name)?),
            ExprKind::Call { func, args, type_args } if type_args.is_empty() => {
                let ExprKind::Path(path) = &unparen(func).kind else { return None; };
                let callee = &path.as_ident()?.name;
                if bound.contains_key(callee) || bindings.contains_key(callee)
                    || checker.ctx.env.lookup(callee)?.builtin_trap_arity != Some(args.len())
                    || (traps.insert(callee.clone()) && !checker.source_allows_builtin_trap(callee))
                    || args.iter().any(|arg| !matches!(&unparen(arg).kind,
                        ExprKind::Literal(literal) if matches!(literal.kind, LiteralKind::Text(_)))) {
                    return None;
                }
                None
            }
            _ => return None,
        };
        if let Some(name) = name {
            cases.push(BorrowedVariantCase { name, arity: parts.len(), returned_field });
        } else {
            terminal_wildcard = true;
        }
    }
    cases.iter().any(|case| case.returned_field.is_some()).then_some(())?;
    Some(ReturnedValueNode::BorrowedVariant { input, fields, mutable, owner: owner?, cases, terminal_wildcard })
}

fn append_expression(
    checker: &TypeChecker,
    value: &Expr,
    bindings: &Map<Text, usize>,
    nodes: &mut List<ReturnedValueNode>,
) -> Option<usize> {
    append_value(checker, value, bindings, nodes, false, None)
}

/// Extra inputs of a move closure follow its ordinary arguments. The caller
/// checks the type and storage of every capture found by this bounded walk.
struct ClosureCaptureBindings {
    arguments: usize,
    names: List<Text>,
    nodes: Map<Text, usize>,
}

fn result_binding(
    name: &Text, bindings: &Map<Text, usize>, nodes: &mut List<ReturnedValueNode>,
    captures: Option<&mut ClosureCaptureBindings>,
) -> Option<usize> {
    if let Some(&node) = bindings.get(name) { return Some(node); }
    let captures = captures?;
    if let Some(&node) = captures.nodes.get(name) { return Some(node); }
    let node = nodes.len();
    nodes.push(ReturnedValueNode::Parameter(captures.arguments.checked_add(captures.names.len())?));
    captures.nodes.insert(name.clone(), node);
    captures.names.push(name.clone());
    Some(node)
}

/// A checked associated function can perform exactly the same move as a
/// one-field record literal. The selected body must store its sole owned
/// parameter directly. A projection, copy, default, cleanup or extra
/// statement cannot establish this transfer.
fn selected_record_field(
    checker: &TypeChecker,
    receiver: &Expr,
    span: verum_ast::Span,
    bindings: &Map<Text, usize>,
) -> Option<(Text, Text)> {
    let ExprKind::Path(path) = &unparen(receiver).kind else { return None; };
    let name = &path.as_ident()?.name;
    if bindings.contains_key(name) || checker.ctx.env.is_bound_value(name)
        || checker.type_registry.declared_receiver(span).is_some()
    {
        return None;
    }
    let (_, declaration) = checker.type_registry.callable_declaration(span)?;
    if !super::callable_properties::has_explicit_source_semantics(declaration) { return None; }
    let Type::Function { params, contexts, .. } = checker.type_registry.explicit_input_target(span)? else {
        return None;
    };
    let [input] = params.as_slice() else { return None; };
    if checker.is_reference_type(input) || contexts.as_ref().is_some_and(|scope| !scope.is_empty()) {
        return None;
    }
    let body = checker.type_registry.returned_value(span)?;
    let [ReturnedValueNode::Parameter(0), ReturnedValueNode::Record { owner, case: None, fields }] =
        body.nodes.as_slice() else { return None; };
    let [(field, 0)] = fields.as_slice() else { return None; };
    (body.result == 1 && body.locals.is_empty() && body.writes.is_empty())
        .then(|| (owner.clone(), field.clone()))
}

fn append_value(
    checker: &TypeChecker,
    value: &Expr,
    bindings: &Map<Text, usize>,
    nodes: &mut List<ReturnedValueNode>,
    expand_match_constructors: bool,
    mut captures: Option<&mut ClosureCaptureBindings>,
) -> Option<usize> {
    enum Step<'a> {
        Enter(&'a Expr),
        Binding(&'a Text),
        Field(&'a Text),
        TupleIndex(usize),
        Tuple(usize),
        Record(Text, Option<Text>, List<Text>),
        Variant(Text, Text, usize),
        Call(verum_ast::Span, bool, usize),
        Binary(BinOp),
        ScalarRead,
        BooleanNot,
        Choice,
        Index,
        StoredElement(usize, List<Text>, verum_common::well_known_types::WellKnownType, bool),
        BorrowIndex { bounds: usize, range: bool, mutable: bool },
    }
    let mut pending = List::from_iter([Step::Enter(value)]);
    let mut values = List::new();
    let mut remaining = MAX_RETURNED_VALUE_STEPS;
    while let Some(step) = pending.pop() {
        remaining = remaining.checked_sub(1)?;
        if pending.len() > remaining || nodes.len() >= MAX_RETURNED_VALUE_STEPS { return None; }
        let node = match step {
            Step::Enter(expression) => match &unparen(expression).kind {
                ExprKind::Unary { op: verum_ast::UnOp::Not, expr } => {
                    pending.push(Step::BooleanNot);
                    pending.push(Step::Enter(expr));
                    continue;
                }
                ExprKind::Unary { op: verum_ast::UnOp::Deref, expr } => {
                    pending.push(Step::ScalarRead);
                    pending.push(Step::Enter(expr));
                    continue;
                }
                ExprKind::Unary { op: op @ (verum_ast::UnOp::Ref | verum_ast::UnOp::RefMut), expr } => {
                    if let ExprKind::Index { expr: source, index } = &unparen(expr).kind {
                        let mutable = *op == verum_ast::UnOp::RefMut;
                        match &unparen(index).kind {
                            ExprKind::Range { start, end, .. } => {
                                let bounds = usize::from(start.is_some()) + usize::from(end.is_some());
                                pending.push(Step::BorrowIndex { bounds, range: true, mutable });
                                if let Some(end) = end { pending.push(Step::Enter(end)); }
                                if let Some(start) = start { pending.push(Step::Enter(start)); }
                            }
                            _ => {
                                pending.push(Step::BorrowIndex { bounds: 1, range: false, mutable });
                                pending.push(Step::Enter(index));
                            }
                        }
                        pending.push(Step::Enter(source));
                        continue;
                    }
                    let (input, fields, mutable) = borrowed_input_path(expression, bindings, nodes)?;
                    if fields.is_empty() { return None; }
                    ReturnedValueNode::BorrowedField { input, fields, mutable }
                }
                ExprKind::Match { expr, arms } => borrowed_variant_match(checker, expr, arms, bindings, nodes)?,
                ExprKind::Closure { params, move_, .. } if captures.is_none() => {
                    let mut environment = ClosureCaptureBindings {
                        arguments: params.len(),
                        names: List::new(),
                        nodes: Map::new(),
                    };
                    let body = checker.closure_returned_value(expression, Some(&mut environment))?;
                    remaining = remaining.checked_sub(body.nodes.len())?;
                    if !move_ && !environment.names.is_empty() {
                        return None;
                    }
                    // Each let starts an expression walk. Bound the total retained inner
                    // graphs across those walks as well. A capture walk cannot nest closures.
                    let mut budget = MAX_RETURNED_VALUE_STEPS.checked_sub(body.nodes.len())?;
                    for node in nodes.iter() {
                        if let ReturnedValueNode::Closure { body, .. } = node {
                            budget = budget.checked_sub(body.nodes.len())?;
                        }
                    }
                    let captured = environment.names.iter().map(|name| bindings.get(name).copied())
                        .collect::<Option<List<_>>>()?;
                    ReturnedValueNode::Closure {
                        arity: params.len(),
                        captures: captured,
                        body: Shared::new(body),
                    }
                }
                ExprKind::Path(path) if captures.is_none()
                    && let Some(id) = path.as_ident()
                    && !bindings.contains_key(&id.name)
                    && !checker.ctx.env.is_locally_bound(&id.name) =>
                {
                    // Declaration preparation can precede value registration. Pin the
                    // defining span now and resolve its actual type at the use site.
                    let owner = &checker.current_module_path;
                    let declaration = checker.with_declaring_source_items(owner, |items| {
                        let mut functions = items.iter().filter_map(|item| match &item.kind {
                            verum_ast::ItemKind::Function(function) if function.name.name == id.name
                                && checker.cfg_evaluator.should_include_item(item) => Some(function),
                            _ => None,
                        });
                        let function = functions.next()?;
                        (functions.next().is_none() && function.span.file_id == expression.span.file_id
                            && function.contexts.is_empty() && function.generics.is_empty()
                            && function.params.iter().all(|p| matches!(p.kind, FunctionParamKind::Regular { .. })))
                            .then_some(function.span)
                    })??;
                    ReturnedValueNode::ModuleCallable {
                        owner: owner.clone(),
                        name: id.name.clone(),
                        declaration,
                    }
                }
                ExprKind::Path(path) => {
                    let slot = match path.segments.as_slice() {
                        [verum_ast::ty::PathSegment::Name(name)] =>
                            result_binding(&name.name, bindings, nodes, captures.as_deref_mut())?,
                        [verum_ast::ty::PathSegment::SelfValue] => {
                            *bindings.get(&Text::from("self"))?
                        }
                        _ => return None,
                    };
                    values.push(slot);
                    continue;
                }
                ExprKind::Block(block) if block.stmts.is_empty() => {
                    pending.push(Step::Enter(block.expr.as_deref()?));
                    continue;
                }
                ExprKind::If { condition, then_branch, else_branch: Some(other) }
                    if then_branch.stmts.is_empty() =>
                {
                    let [verum_ast::expr::ConditionKind::Expr(test)] = condition.conditions.as_slice() else {
                        return None;
                    };
                    pending.push(Step::Choice);
                    pending.push(Step::Enter(other));
                    pending.push(Step::Enter(then_branch.expr.as_deref()?));
                    pending.push(Step::Enter(test));
                    continue;
                }
                ExprKind::Literal(literal) => {
                    match &literal.kind {
                        LiteralKind::Int(_) | LiteralKind::Float(_) => {}
                        LiteralKind::Bool(_) | LiteralKind::Char(_) | LiteralKind::Text(_) => {}
                        _ => return None,
                    }
                    ReturnedValueNode::Literal(checker.infer_literal(literal))
                }
                ExprKind::Unsafe(block) if block.stmts.is_empty() => {
                    let returned = unparen(block.expr.as_deref()?);
                    if let ExprKind::Call { args, .. } = &returned.kind
                        && let Some((carrier, take, [owner, index])) = checker.selected_owned_slot_read(returned.span)
                    {
                        if args.len() != 2 || args.iter().any(|arg| checker.deref_adjustments.contains_key(&arg.span)) {
                            return None;
                        }
                        let source = unparen(args.get(owner)?);
                        let (input, fields) = match borrowed_input_path(source, bindings, nodes) {
                            Some((input, fields, false)) if !take && !fields.is_empty() => (input, fields),
                            None if take && matches!(&source.kind, ExprKind::Path(path)
                                if matches!(path.segments.as_slice(), [verum_ast::PathSegment::SelfValue])) => {
                                let input = *bindings.get(&Text::from("self"))?;
                                if !matches!(nodes.get(input)?, ReturnedValueNode::Receiver) { return None; }
                                (input, List::new())
                            }
                            _ => return None,
                        };
                        pending.push(Step::StoredElement(input, fields, carrier, take));
                        pending.push(Step::Enter(args.get(index)?));
                        continue;
                    }
                    let ExprKind::MetaFunction { name, args, parenthesized: true } =
                        &returned.kind else { return None; };
                    let operation = super::callable_properties::intrinsic_operation_name(&name.name, args)?;
                    let operation = verum_vbc::intrinsics::lookup_intrinsic(&operation)?;
                    if !matches!(operation.intrinsic.strategy, verum_vbc::intrinsics::registry::CodegenStrategy::RetainCopy) {
                        return None;
                    }
                    let [_, handle, counter] = args.as_slice() else { return None; };
                    let binding = |value: &Expr| {
                        let ExprKind::Path(path) = &unparen(value).kind else { return None; };
                        match path.segments.as_slice() {
                            [verum_ast::PathSegment::SelfValue] => bindings.get(&Text::from("self")).copied(),
                            [verum_ast::PathSegment::Name(name)] => bindings.get(&name.name).copied(),
                            _ => None,
                        }
                    };
                    let handle = binding(handle)?;
                    let (mut place, address) = match &unparen(counter).kind {
                        ExprKind::Unary { op: verum_ast::UnOp::RefMut, expr } =>
                            (expr.as_ref(), CounterAddress::MutableBorrow),
                        _ => (counter, CounterAddress::Argument),
                    };
                    let mut access = List::new();
                    loop {
                        remaining = remaining.checked_sub(1)?;
                        match &unparen(place).kind {
                            ExprKind::Field { expr, field } => {
                                access.push(CounterAccess::Field(field.name.clone()));
                                place = expr;
                            }
                            ExprKind::Unary { op: verum_ast::UnOp::Deref, expr } => {
                                access.push(CounterAccess::Dereference);
                                place = expr;
                            }
                            _ => break,
                        }
                    }
                    access.reverse();
                    ReturnedValueNode::RetainedCopy { handle, counter: binding(place)?, access, address }
                }
                ExprKind::Binary { op, left, right } if !op.is_assignment() => {
                    pending.push(Step::Binary(*op));
                    pending.push(Step::Enter(right));
                    pending.push(Step::Enter(left));
                    continue;
                }
                ExprKind::Index { expr, index } => {
                    pending.push(Step::Index);
                    pending.push(Step::Enter(index));
                    pending.push(Step::Enter(expr));
                    continue;
                }
                ExprKind::Call { func, args, type_args }
                    if type_args.is_empty() && matches!(unparen(func).kind, ExprKind::Path(_)) =>
                {
                    if args.len() > remaining { return None; }
                    pending.push(Step::Call(expression.span, false, args.len()));
                    pending.extend(args.iter().rev().map(Step::Enter));
                    continue;
                }
                ExprKind::MethodCall { receiver, method, args, type_args }
                    if type_args.is_empty() =>
                {
                    if args.len() > remaining { return None; }
                    if checker.type_registry.callable_declaration(expression.span).is_none()
                        && let Some(owner) = variant_constructor(checker, receiver, &method.name, args.len(), bindings) {
                        pending.push(Step::Variant(owner, method.name.clone(), args.len()));
                        pending.extend(args.iter().rev().map(Step::Enter));
                    } else if expand_match_constructors && let [argument] = args.as_slice()
                        && let Some((owner, field)) = selected_record_field(checker, receiver, expression.span, bindings)
                    {
                        pending.push(Step::Record(owner, None, List::from_single(field)));
                        pending.push(Step::Enter(argument));
                    } else {
                        pending.push(Step::Call(expression.span, true, args.len()));
                        pending.extend(args.iter().rev().map(Step::Enter));
                        pending.push(Step::Enter(receiver));
                    }
                    continue;
                }
                ExprKind::Field { expr, field } => {
                    if let Some(owner) = variant_constructor(checker, expr, &field.name, 0, bindings) {
                        ReturnedValueNode::Variant { owner, name: field.name.clone(), fields: List::new() }
                    } else {
                        pending.push(Step::Field(&field.name));
                        pending.push(Step::Enter(expr));
                        continue;
                    }
                }
                ExprKind::TupleIndex { expr, index } => {
                    pending.push(Step::TupleIndex(*index as usize));
                    pending.push(Step::Enter(expr));
                    continue;
                }
                ExprKind::Tuple(parts) => {
                    if parts.len() > remaining { return None; }
                    pending.push(Step::Tuple(parts.len()));
                    pending.extend(parts.iter().rev().map(Step::Enter));
                    continue;
                }
                ExprKind::Record {
                    path,
                    fields,
                    base: None,
                } => {
                    if fields.len() > remaining { return None; }
                    // Every field must be explicit. A default initializer can
                    // execute a user function before the result is returned.
                    let name = checker.path_to_string(path);
                    let (declaration, owner, case) = if let Some((declaration, owner)) =
                        checker.declaring_source_type_declaration(&name)
                    {
                        (declaration, owner, None)
                    } else {
                        let (selected, case) = if let Some((prefix, case)) = name.rsplit_once('.') {
                            (Text::from(prefix), Text::from(case))
                        } else {
                            let case = &path.as_ident()?.name;
                            (checker.select_constructor_parent(case, None, None)?, case.clone())
                        };
                        let (declaration, owner) = checker.declaring_source_type_declaration(&selected)?;
                        (declaration, owner, Some(case))
                    };
                    let declared = match (&declaration.body, &case) {
                        (TypeDeclBody::Record(fields), None) => fields,
                        (TypeDeclBody::Variant(cases), Some(name)) => {
                            let variant = cases.iter().find(|case| &case.name.name == name)?;
                            if !variant.generic_params.is_empty() || variant.where_clause.is_some()
                                || !variant.attributes.is_empty() || variant.path_endpoints.is_some()
                            { return None; }
                            let Some(verum_ast::decl::VariantData::Record(fields)) = &variant.data
                                else { return None };
                            fields
                        }
                        _ => return None,
                    };
                    let names: Set<_> = fields.iter().map(|field| field.name.as_str()).collect();
                    if names.len() != fields.len() || names.len() != declared.len()
                        || !declared.iter().all(|field| names.contains(&field.name.as_str()))
                    { return None; }
                    let owner = TypeChecker::source_type_declaration_key(&owner, &declaration.name.name);
                    pending.push(Step::Record(
                        owner, case, fields.iter().map(|field| field.name.name.clone()).collect(),
                    ));
                    for field in fields.iter().rev() {
                        pending.push(match &field.value {
                            Some(value) => Step::Enter(value),
                            None => Step::Binding(&field.name.name),
                        });
                    }
                    continue;
                }
                _ => return None,
            },
            Step::Binding(name) => {
                values.push(result_binding(name, bindings, nodes, captures.as_deref_mut())?);
                continue;
            }
            Step::Field(name) => ReturnedValueNode::Field {
                source: values.pop()?,
                name: name.clone(),
            },
            Step::TupleIndex(index) => ReturnedValueNode::TupleIndex {
                source: values.pop()?,
                index,
            },
            Step::Tuple(count) => {
                let start = values.len().checked_sub(count)?;
                ReturnedValueNode::Tuple(values.split_off(start))
            }
            Step::Choice => {
                let otherwise = values.pop()?;
                let consequent = values.pop()?;
                ReturnedValueNode::Choice { condition: values.pop()?, arms: [consequent, otherwise] }
            }
            Step::ScalarRead => ReturnedValueNode::ScalarRead(values.pop()?),
            Step::BooleanNot => ReturnedValueNode::BooleanNot(values.pop()?),
            Step::Binary(op) => {
                let right = values.pop()?;
                let left = values.pop()?;
                ReturnedValueNode::ScalarBinary { op, left, right }
            }
            Step::BorrowIndex { bounds, range, mutable } => {
                let start = values.len().checked_sub(bounds)?;
                let bounds = values.split_off(start);
                ReturnedValueNode::BorrowedIndex { source: values.pop()?, bounds, range, mutable }
            }
            Step::StoredElement(input, fields, carrier, take) => ReturnedValueNode::StoredElement {
                input, fields, index: values.pop()?, carrier, take,
            },
            Step::Index => {
                let index = values.pop()?;
                let source = values.pop()?;
                ReturnedValueNode::Index { source, index }
            }
            Step::Call(span, has_receiver, count) => {
                let start = values.len().checked_sub(count)?;
                let arguments = values.split_off(start);
                let receiver = if has_receiver { Some(values.pop()?) } else { None };
                ReturnedValueNode::SelectedCall { span, receiver, arguments }
            }
            Step::Variant(owner, name, count) => {
                let start = values.len().checked_sub(count)?;
                ReturnedValueNode::Variant { owner, name, fields: values.split_off(start) }
            }
            Step::Record(owner, case, fields) => {
                let start = values.len().checked_sub(fields.len())?;
                ReturnedValueNode::Record {
                    owner, case,
                    fields: fields.into_iter().zip(values.split_off(start)).collect(),
                }
            }
        };
        values.push(nodes.len());
        nodes.push(node);
    }
    (values.len() == 1).then(|| values[0])
}

impl TypeChecker {
    /// A callable's signature does not describe its captured environment.
    /// Module functions have no caller-local captures; their exact declaration
    /// must be selected before using that fact. A literal closure instead needs
    /// the existing structural proof that it mentions only its own parameters.
    pub(super) fn callable_has_closed_environment(&mut self, value: &Expr) -> bool {
        if let ExprKind::Path(path) = &unparen(value).kind {
            let Some(verum_ast::ty::PathSegment::Name(root)) = path.segments.first() else {
                return false;
            };
            // Parameters, local aliases and nested functions cannot acquire a
            // module declaration's environment proof through shared spelling.
            let name = self.path_to_string(path);
            if self.ctx.env.is_locally_bound(root.name.as_str())
                || self.ctx.env.is_locally_bound(name.as_str())
            {
                return false;
            }
            let Some(scheme) = self.callee_scheme_with_mount_authority(name.as_str()) else {
                return false;
            };
            let Some((_, declaration)) = &scheme.callable_source else {
                // A trap lowered directly to a registered opcode has no
                // closure environment. Its argument still gets evaluated.
                return scheme.builtin_trap_arity.is_some()
                    && path.as_ident().is_some_and(|id| self.source_allows_builtin_trap(&id.name));
            };
            return scheme.impl_self_type.is_none()
                && declaration.contexts.is_empty()
                && declaration.params.iter().all(|parameter| matches!(
                    &parameter.kind, FunctionParamKind::Regular { .. }
                ));
        }
        let unwrapped = unparen(value);
        if let ExprKind::Closure { async_: false, contexts, .. } = &unwrapped.kind
            && contexts.is_empty()
            && self.source_type_registration.callable_inputs.get(&unwrapped.span)
                .is_some_and(|inputs| inputs.as_ref().is_some_and(|owners| owners.is_empty()))
        {
            return true;
        }
        self.closed_closure_returned_value(value).is_some()
    }

    /// An exact closure with no captures can use the same return derivation as
    /// a named function. A selected call may introduce additional inputs.
    pub(super) fn closed_closure_returned_value(&self, value: &Expr) -> Option<ReturnedValue> {
        self.closure_returned_value(value, None)
    }

    fn closure_returned_value(
        &self, value: &Expr, captures: Option<&mut ClosureCaptureBindings>,
    ) -> Option<ReturnedValue> {
        let ExprKind::Closure {
            params,
            body,
            contexts,
            async_,
            ..
        } = &unparen(value).kind
        else {
            return None;
        };
        if *async_ || !contexts.is_empty() || params.len() > MAX_RETURNED_VALUE_STEPS {
            return None;
        }
        let mut bindings = Map::new();
        let mut nodes = List::new();
        for (index, parameter) in params.iter().enumerate() {
            let PatternKind::Ident {
                name,
                by_ref: false,
                subpattern: None,
                ..
            } = &parameter.pattern.kind
            else {
                return None;
            };
            if bindings.insert(name.name.clone(), nodes.len()).is_some() {
                return None;
            }
            nodes.push(ReturnedValueNode::Parameter(index));
        }
        let result = append_value(self, body, &bindings, &mut nodes, false, captures)?;
        if nodes.iter().any(|node| matches!(node, ReturnedValueNode::SelectedCall { .. })) {
            return None;
        }
        Some(ReturnedValue { nodes, result, locals: List::new(), writes: List::new() })
    }

    /// Which ordinary shared arguments can go out of scope while the returned
    /// value survives? An argument's stored references may still contribute.
    pub(super) fn callback_payload_inputs(&mut self, value: &Expr, signature: &Type) -> List<u16> {
        let mut proven = List::new();
        let Type::Function { params, return_type, contexts, .. } = self.unifier.apply(signature)
            else { return proven; };
        if contexts.as_ref().is_some_and(|c| !c.is_empty()) || self.may_store_writable_reference(&return_type)
            || !self.carries_stored_loan(&return_type)
            || !params.iter().any(|ty| matches!(ty, Type::Reference { mutable: false, .. })) {
            return proven;
        }
        let ordinary = params.len();
        let mut parameter_types = params;
        let value = unparen(value);
        let body = match &value.kind {
            ExprKind::Path(path) => {
                let name = self.path_to_string(path);
                if self.ctx.env.binding_place_is_mutable(&name) { return proven; }
                let Some(scheme) = self.callee_scheme_with_mount_authority(&name) else { return proven };
                if !scheme.payload_only_callback_inputs.is_empty() { return scheme.payload_only_callback_inputs; }
                if let Some((_, decl)) = &scheme.callable_source {
                    if let Some(inputs) = verum_ast::source_signature::checked_payload_only_inputs(decl) {
                        return inputs.iter().copied().filter(|&idx| {
                            matches!(parameter_types.get(usize::from(idx)), Some(Type::Reference { mutable: false, .. }))
                        }).collect();
                    }
                    if let Some(inputs) = self.type_registry.payload_only_inputs(decl.span) {
                        return inputs.iter().copied().filter(|&idx| {
                            matches!(parameter_types.get(usize::from(idx)), Some(Type::Reference { mutable: false, .. }))
                        }).collect();
                    }
                    if decl.body.is_none()
                        && let Ok(scoped) = verum_ast::source_signature::scoped_borrow_operands(decl)
                        && !scoped.arguments.is_empty()
                    {
                        return scoped.arguments.iter().filter_map(|&idx| {
                            (matches!(parameter_types.get(idx), Some(Type::Reference { mutable: false, .. })))
                                .then(|| u16::try_from(idx).ok())
                                .flatten()
                        }).collect();
                    }
                }
                if let Some(body) = scheme.returned_value {
                    body
                } else {
                    let Some((owner, decl)) = &scheme.callable_source else { return proven; };
                    match static_callback::declared_callback_result(self, owner, decl) {
                        Some(static_callback::DeclaredCallbackResult::Body(body)) => body,
                        Some(static_callback::DeclaredCallbackResult::Static) => {
                            return parameter_types.iter().enumerate().filter_map(|(index, ty)| {
                                matches!(ty, Type::Reference { mutable: false, .. }).then(|| u16::try_from(index).ok()).flatten()
                            }).collect();
                        }
                        None => return proven,
                    }
                }
            }
            ExprKind::Closure { move_, .. } => {
                let mut captures = ClosureCaptureBindings {
                    arguments: ordinary, names: List::new(), nodes: Map::new(),
                };
                let Some(body) = self.closure_returned_value(value, move_.then_some(&mut captures))
                    else { return proven; };
                for name in captures.names {
                    if !self.ctx.env.is_locally_bound_value(&name) || self.ctx.env.binding_place_is_mutable(&name) {
                        return proven;
                    }
                    let Some(capture) = self.ctx.env.lookup(&name) else { return proven };
                    let ty = self.unifier.apply(&capture.ty);
                    if !matches!(ty, Type::Reference { mutable: false, .. }) { return proven; }
                    parameter_types.push(ty);
                }
                Shared::new(body)
            }
            _ => return proven,
        };
        if !body.writes.is_empty() { return proven; }
        let Some(facts) = self.returned_body_types(&body, &parameter_types, None, Some(&return_type), value.span)
            else { return proven; };
        let mut remaining = MAX_RETURNED_VALUE_STEPS;
        for (index, parameter) in parameter_types.as_slice()[..ordinary].iter().enumerate() {
            if !matches!(parameter, Type::Reference { mutable: false, .. }) { continue; }
            let Some(left) = remaining.checked_sub(body.nodes.len()) else { break };
            remaining = left;
            if self.result_uses_payloads(&body, &facts, ResultInputs::ExcludingArgument(index))
                && let Ok(index) = u16::try_from(index) {
                proven.push(index);
            }
        }
        proven
    }

    pub(super) fn returned_value_origins(
        &mut self,
        expression: &Expr,
    ) -> Option<List<RecordReceiver>> {
        let (args, receiver) = match &unparen(expression).kind {
            ExprKind::Call { args, .. } => (args.as_slice(), None),
            ExprKind::MethodCall { args, receiver, .. } => {
                (args.as_slice(), Some(receiver.as_ref()))
            }
            _ => return None,
        };
        self.returned_call_value_origins(expression.span, args, receiver, false)
    }

    /// Compose pure accessor bodies on borrowed receivers. Every hop checks
    /// the selected call signature against the actual inline field type.
    /// No detached structural type or method spelling identifies a place.
    fn forwarded_receiver_field(
        &mut self,
        span: verum_ast::Span,
        projection: ReceiverProjection,
    ) -> Option<List<Text>> {
        let mut available = self.source_type_registration.receiver_proofs.as_mut()
            .and_then(|scope| scope.projection.take());
        let mut provider = None;
        let result = self.trace_receiver_field(span, projection, &mut available, &mut provider);
        if let Some(scope) = &mut self.source_type_registration.receiver_proofs {
            scope.projection = provider.or(available);
        }
        result
    }

    fn trace_receiver_field(
        &mut self,
        mut span: verum_ast::Span,
        projection: ReceiverProjection,
        available: &mut Option<CheckedProjection>,
        provider: &mut Option<CheckedProjection>,
    ) -> Option<List<Text>> {
        let checking_evidence = self.source_type_registration.checking_callable_evidence;
        let registry = self.module_registry.clone();
        let mut seen = Set::new();
        let mut fields = List::new();
        let mut budget = MAX_RETURNED_VALUE_STEPS;
        let mut graph = None;
        let mut instance: Option<crate::unify::Unifier> = None;
        loop {
            if !seen.insert(span) {
                return None;
            }
            let checker = provider.as_ref().map_or(&*self, |scope| &*scope.checker);
            let body = checker.type_registry.returned_value(span)?.clone();
            budget = budget.checked_sub(body.nodes.len().max(1))?;
            let Type::Function {
                params,
                contexts,
                return_type,
                ..
            } = checker.type_registry.lookup_call_target(span)?.clone()
            else {
                return None;
            };
            if !params.is_empty() || contexts.as_ref().is_some_and(|scope| !scope.is_empty()) {
                return None;
            }
            let mut receiver = checker.type_registry.declared_receiver(span)?.clone();
            let mut returned = checker.unifier.apply(&return_type);
            if let Some(instance) = &instance {
                receiver = instance.apply(&checker.unifier.apply(&receiver));
                returned = instance.apply(&returned);
            }
            if projection == ReceiverProjection::StoredLoan
                && let Type::Reference { inner, .. } = &receiver
                && checker.result_reads_receiver_storage(inner, span, true)
                && !body.nodes.iter().any(|node| matches!(node, ReturnedValueNode::SelectedCall { .. }))
            {
                let mut owned = provider.take();
                let checker = owned.as_mut().map_or(&mut *self, |scope| &mut *scope.checker);
                let facts = checker.returned_body_types(&body, &params, Some(&receiver), Some(&returned), span)?;
                // Every return reads an existing reference from the selected
                // field. Scalar bookkeeping may advance the cursor without
                // replacing a loan or mutating an external referent.
                if facts.writes_through_borrow
                    || facts.writes.iter().any(|ty| checker.carries_stored_loan(ty)
                        || !checker.has_builtin_cleanup(ty))
                    || !body.locals.iter().all(|index| facts.nodes.get(*index)
                        .is_some_and(|ty| checker.return_value_has_trivial_cleanup(ty)))
                {
                    return None;
                }
                return Some(fields);
            }
            if !body.writes.is_empty() {
                return None;
            }
            if matches!(projection, ReceiverProjection::Address | ReceiverProjection::PreservesSlots | ReceiverProjection::ReferenceSlot)
                && !matches!(
                    checker.place_reference_head(&returned, span).ok()?,
                    Type::Reference { .. }
                )
            {
                return None;
            }
            let mut tail_index = body.result;
            let mut wraps = false;
            if projection == ReceiverProjection::RetainedValue {
                if !matches!(
                    checker.place_reference_head(&receiver, span).ok()?,
                    Type::Reference { mutable: false, .. }
                ) || checker.reference_mode(&returned, span).ok()?.is_some()
                {
                    return None;
                }
                if let ReturnedValueNode::RetainedCopy { handle, .. } =
                    body.nodes.get(tail_index)?
                {
                    if !matches!(body.nodes.get(*handle)?, ReturnedValueNode::Receiver)
                        || body.nodes.iter().enumerate().any(|(index, node)| {
                            index != tail_index
                                && !matches!(
                                    node,
                                    ReturnedValueNode::Receiver | ReturnedValueNode::Field { .. }
                                )
                        })
                    {
                        return None;
                    }
                    // This is the selected retain intrinsic. Validate the handle, the
                    // counter path, and the cleanup of every local in its real body.
                    let mut owned = provider.take();
                    let checker = owned.as_mut().map_or(&mut *self, |scope| &mut *scope.checker);
                    let facts = checker.returned_body_types(
                        &body,
                        &params,
                        Some(&receiver),
                        Some(&returned),
                        span,
                    )?;
                    if !body.locals.iter().all(|index| {
                        facts
                            .nodes
                            .get(*index)
                            .is_some_and(|ty| checker.return_value_has_trivial_cleanup(ty))
                    }) {
                        return None;
                    }
                    return Some(fields);
                }
                if let ReturnedValueNode::Record { owner, case: None, fields } = body.nodes.get(tail_index)? {
                    let [(field, value)] = fields.as_slice() else {
                        return None;
                    };
                    let declared = checker.resolve_to_record_type(&returned)?;
                    if checker.conversion_nominal_head(&returned)?.0 != *owner
                        || declared.len() != 1
                        || *value >= tail_index
                    {
                        return None;
                    }
                    returned = declared.get(field)?.clone();
                    tail_index = *value;
                    wraps = true;
                }
            }
            if !body.locals.is_empty()
                || body.nodes.iter().enumerate().any(|(i, node)| {
                    i != tail_index
                        && !(wraps && i == body.result)
                        && !matches!(
                            node,
                            ReturnedValueNode::Receiver | ReturnedValueNode::Field { .. }
                        )
                })
            {
                return None;
            }
            match body.nodes.get(tail_index)? {
                ReturnedValueNode::BorrowedField {
                    input,
                    fields: tail,
                    mutable: borrowed,
                } if matches!(projection, ReceiverProjection::Address | ReceiverProjection::PreservesSlots | ReceiverProjection::ReferenceSlot) => {
                    let Type::Reference {
                        mutable,
                        inner: result,
                    } = checker.place_reference_head(&returned, span).ok()?
                    else {
                        return None;
                    };
                    if borrowed != &mutable
                        || !matches!(body.nodes.get(*input)?, ReturnedValueNode::Receiver)
                    {
                        return None;
                    }
                    let target =
                        checker.borrowed_input_field_type(&receiver, mutable, tail, span)?;
                    if target != *result
                        || match projection {
                            ReceiverProjection::Address => checker.reference_mode(&target, span).ok()?.is_some(),
                            ReceiverProjection::ReferenceSlot => mutable || checker.reference_mode(&target, span).ok()? != Some(true),
                            _ => false,
                        }
                    {
                        return None;
                    }
                    fields.extend(tail.iter().cloned());
                    return Some(fields);
                }
                ReturnedValueNode::SelectedCall {
                    span: next,
                    receiver: Some(node),
                    arguments,
                } if arguments.is_empty() => {
                    let next = *next;
                    let mut current = *node;
                    let mut path = List::new();
                    while let ReturnedValueNode::Field { source, name } = body.nodes.get(current)? {
                        if *source >= current {
                            return None;
                        }
                        path.push(name.clone());
                        current = *source;
                    }
                    if !matches!(body.nodes.get(current)?, ReturnedValueNode::Receiver) {
                        return None;
                    }
                    path.reverse();
                    if projection != ReceiverProjection::Address
                        && path.len() + 2 + usize::from(wraps) != body.nodes.len()
                    {
                        return None;
                    }
                    let projected =
                        checker.borrowed_input_field_type(&receiver, false, &path, span)?;
                    let Type::Reference {
                        mutable: writable, ..
                    } = checker.place_reference_head(&receiver, span).ok()?
                    else {
                        return None;
                    };
                    let closed = |checker: &TypeChecker, ty: &Type| {
                        !ty.contains_type(|part| matches!(
                            part,
                            Type::Var(_) | Type::RecordField { .. }
                                | Type::Meta { value: crate::ty::ValueTerm::Inference(_), .. }
                        )) && !checker.contains_unresolved_projection(ty)
                    };
                    if checker.type_registry.declared_receiver(next).is_none() {
                        // Inference variables are local to their checker. A
                        // call-site type crossing this boundary must be closed.
                        if checking_evidence || !closed(checker, &projected) || !closed(checker, &returned) {
                            return None;
                        }
                        let graph = graph.get_or_insert_with(|| {
                            Shared::new(parking_lot::RwLock::new(registry.read().clone()))
                        });
                        *provider = Some(checker.projection_context(
                            span, graph, &mut budget, projection == ReceiverProjection::StoredLoan,
                            available.take(),
                        )?);
                    }
                    let checker = provider.as_ref().map_or(&*self, |scope| &*scope.checker);
                    let nested = checker.type_registry.declared_receiver(next)?;
                    let Type::Reference {
                        mutable: needed,
                        inner: input,
                    } = checker.place_reference_head(nested, next).ok()?
                    else {
                        return None;
                    };
                    let Type::Function {
                        return_type: output,
                        ..
                    } = checker.type_registry.lookup_call_target(next)?
                    else {
                        return None;
                    };
                    if needed && !writable {
                        return None;
                    }
                    let output = checker.unifier.apply(output);
                    instance = None;
                    if projected != *input || returned != output {
                        if projection != ReceiverProjection::StoredLoan
                            || !closed(checker, &projected) || !closed(checker, &returned)
                        {
                            return None;
                        }
                        // The declaring module checked its cursor for every T.
                        // Only the concrete field may bind those variables. The
                        // outer return is checked afterwards, never used to infer T.
                        let mut matcher = crate::unify::Unifier::new();
                        matcher.unify(&input, &projected, next).ok()?;
                        if matcher.apply(&input) != projected || matcher.apply(&output) != returned {
                            return None;
                        }
                        instance = Some(matcher);
                    }
                    fields.extend(path);
                    span = next;
                }
                _ => return None,
            }
        }
    }

    /// The selected body and all its operand nodes must describe a direct
    /// field borrow. Never pass this proof to the returned-origin analysis.
    pub(super) fn preserves_borrowed_receiver_slots(&mut self, span: verum_ast::Span) -> bool {
        self.forwarded_receiver_field(span, ReceiverProjection::PreservesSlots).is_some()
    }

    pub(super) fn returns_unmodified_receiver_field(&mut self, span: verum_ast::Span) -> bool {
        matches!(self.type_registry.lookup_call_target(span),
            Some(Type::Function { params, return_type, .. }) if params.is_empty()
                && matches!(return_type.as_ref(), Type::Reference { .. }))
            && self.forwarded_receiver_field(span, ReceiverProjection::Address).is_some()
    }

    /// A reborrow from a stored exclusive reference is bounded by the
    /// field holding the loan. It is not a new independent borrow of
    /// the original owner, nor does the slot name identify the referent.
    pub(super) fn shared_reference_slot(
        &mut self,
        span: verum_ast::Span,
        receiver: &Expr,
    ) -> Option<RecordReceiver> {
        let fields = self.forwarded_receiver_field(span, ReceiverProjection::ReferenceSlot)?;
        if fields.is_empty() { return None; }
        let declared = self.type_registry.declared_receiver(span)?.clone();
        let origins = self.closed_call_input_origins(receiver, &declared, CallInputUse::Observed)?;
        let [origin] = origins.as_slice() else { return None; };
        let mut slot = origin.clone();
        slot.fields.extend(fields);
        self.check_payload_origin_observation(&slot, span).then_some(slot)
    }

    pub(super) fn forwarded_receiver_place(
        &mut self,
        span: verum_ast::Span,
        receiver: &Expr,
    ) -> Option<RecordReceiver> {
        let fields = self.forwarded_receiver_field(span, ReceiverProjection::Address)?;
        let declared = self.type_registry.declared_receiver(span)?.clone();
        let origins = self.closed_call_input_origins(receiver, &declared, CallInputUse::Observed)?;
        let [origin] = origins.as_slice() else {
            return None;
        };
        let mut origin = origin.clone();
        origin.fields.extend(fields);
        Some(origin)
    }

    pub(super) fn returned_call_value_origins(
        &mut self,
        span: verum_ast::Span,
        args: &[Expr],
        receiver: Option<&Expr>,
        invoking: bool,
    ) -> Option<List<RecordReceiver>> {
        if args.is_empty() && let Some(value) = receiver
            && let Some(origins) = self.apply_archived_shared_receiver_origin(span, value)
        {
            return Some(origins);
        }
        let derivation = self.type_registry.returned_value(span)?.clone();
        let Type::Function {
            params,
            return_type,
            contexts,
            ..
        } = self.type_registry.lookup_call_target(span)?.clone()
        else {
            return None;
        };
        if params.len() != args.len()
            || contexts
                .as_ref()
                .is_some_and(|contexts| !contexts.is_empty())
        {
            return None;
        }

        let derivation = if receiver.is_none() && self.carries_stored_loan(&return_type)
            && matches!(derivation.nodes.get(derivation.result), Some(ReturnedValueNode::SelectedCall { .. }))
        {
            self.forwarded_shared_result(span, &params, &return_type).unwrap_or(derivation)
        } else {
            derivation
        };
        if matches!(derivation.nodes.get(derivation.result)?, ReturnedValueNode::SelectedCall { .. })
            && let Some(place) = receiver.and_then(|value| self.forwarded_receiver_place(span, value))
        {
            return Some(List::from_single(place));
        }
        let declared_receiver = self.type_registry.declared_receiver(span).cloned();
        if args.is_empty()
            && !self.source_type_registration.checking_callable_evidence
            && matches!(
                derivation.nodes.get(derivation.result)?,
                ReturnedValueNode::SelectedCall { .. } | ReturnedValueNode::Record { .. }
            )
            && let (Some(receiver), Some(declared)) = (receiver, declared_receiver.as_ref())
            && let Some(fields) = self.forwarded_receiver_field(span, ReceiverProjection::RetainedValue)
                .or_else(|| self.forwarded_receiver_field(span, ReceiverProjection::StoredLoan))
        {
            // Both a retained handle and a forwarded stored reference carry
            // the field's contents. A fresh address of the field carries the
            // receiver's lifetime instead.
            let handle = self.borrowed_input_field_type(declared, false, &fields, span)?;
            let mut places =
                self.closed_call_input_origins(receiver, declared, CallInputUse::Observed)?;
            for place in &mut places {
                place.fields.extend(fields.iter().cloned());
            }
            return self
                .read_value_origins(Type::reference(false, handle), places, span, true)
                .map(|(_, contents)| contents);
        }
        let Some(facts) = self.returned_body_types(
            &derivation,
            &params,
            declared_receiver.as_ref(),
            Some(&return_type),
            span,
        ) else {
            tracing::trace!(target: "verum_types::ownership", ?span,
                receiver = ?declared_receiver, "selected body has no complete value derivation");
            return if args.is_empty() {
                self.checked_receiver_backing_origins(receiver?, declared_receiver.as_ref()?, span)
            } else {
                None
            };
        };
        // An assignment destroys the old value as well as constructing its
        // replacement. Nominal shape alone is not a lifecycle contract.
        for ty in &facts.writes {
            if !self.write_value_has_structural_cleanup(ty, span) {
                tracing::trace!(target: "verum_types::ownership", ?span, ?ty,
                    "replaced value has no proved structural cleanup");
                return None;
            }
        }
        // A synchronous owned parameter returned as a whole transfers its
        // cleanup obligation to the result. Other inputs and local values
        // still need their own cleanup proof. A field or copied local is not
        // this calling-convention boundary.
        let transferred = derivation.forwarded_parameter()
            .filter(|index| params.get(*index).is_some_and(|parameter|
                self.protocol_checker.read().types_structurally_equal(parameter, &return_type)));
        let enclosed = constructor_inputs(&derivation);

        // With no operations on its inputs, the body only retires arguments
        // outside the result. Their destructors still require a complete proof.
        let only_forwards = derivation.locals.is_empty() && derivation.writes.is_empty()
            && derivation.nodes.iter().all(|node| matches!(node,
                ReturnedValueNode::Parameter(_) | ReturnedValueNode::Receiver | ReturnedValueNode::Literal(_)));
        // Only result dependencies carry origins out of this invocation.
        // The complete typed graph and every write were checked above; all
        // inputs and local/field cleanup are still checked below. Querying an
        // unrelated intermediate's payload is not a read of the returned value
        // and must not create diagnostics while attempting this optional proof.
        let mut needed: List<bool> = (0..derivation.nodes.len()).map(|_| false).collect();
        *needed.get_mut(derivation.result)? = true;
        for (index, node) in derivation.nodes.iter().enumerate().rev() {
            if !needed[index] || !self.carries_stored_loan(facts.nodes.get(index)?) {
                needed[index] = false;
                continue;
            }
            let mut mark = |source: usize| -> Option<()> {
                *needed.get_mut(source)? = true;
                Some(())
            };
            match node {
                ReturnedValueNode::Field { source, .. }
                | ReturnedValueNode::TupleIndex { source, .. }
                | ReturnedValueNode::BorrowedIndex { source, .. } => mark(*source)?,
                ReturnedValueNode::RetainedCopy { handle, .. } => mark(*handle)?,
                ReturnedValueNode::BorrowedField { input, .. }
                | ReturnedValueNode::StoredElement { input, .. }
                | ReturnedValueNode::BorrowedVariant { input, .. } => mark(*input)?,
                ReturnedValueNode::Choice { arms, .. } => {
                    for arm in arms { mark(*arm)?; }
                }
                ReturnedValueNode::Tuple(parts)
                | ReturnedValueNode::Closure { captures: parts, .. }
                | ReturnedValueNode::Variant { fields: parts, .. } => {
                    for part in parts { mark(*part)?; }
                }
                ReturnedValueNode::Record { fields, .. } => {
                    for (_, part) in fields { mark(*part)?; }
                }
                _ => (),
            }
        }
        let mut values: List<List<RecordReceiver>> = List::new();
        for (index, node) in derivation.nodes.iter().enumerate() {
            let ty = facts.nodes.get(index)?;
            let mut origins = List::new();
            let mut include = |part: usize| -> Option<()> {
                for origin in values.get(part)? {
                    if !origins.contains(origin) { origins.push(origin.clone()); }
                }
                Some(())
            };
            let origins = match node {
                ReturnedValueNode::Parameter(parameter) => {
                    let usage = if transferred == Some(*parameter) {
                        CallInputUse::Transferred
                    } else if let Some(inputs) = &enclosed {
                        if inputs[index] { CallInputUse::Enclosed } else { CallInputUse::Discarded }
                    } else if only_forwards && index != derivation.result {
                        CallInputUse::Discarded
                    } else {
                        CallInputUse::Observed
                    };
                    self.closed_call_input_origins(args.get(*parameter)?, ty, usage)?
                }
                ReturnedValueNode::Receiver => {
                    let returned_whole = derivation.forwards_receiver()
                        && self.reference_mode(ty, span).ok()?.is_none()
                        && self.protocol_checker.read().types_structurally_equal(ty, &return_type);
                    let usage = if returned_whole { CallInputUse::Transferred } else { CallInputUse::Observed };
                    self.closed_call_input_origins(receiver?, ty, usage)?
                }
                ReturnedValueNode::RetainedCopy { handle, .. } => {
                    self.read_value_origins(
                        facts.nodes.get(*handle)?.clone(), values.get(*handle)?.clone(), span, true,
                    )?.1
                }
                ReturnedValueNode::StoredElement { take: true, .. } => return None,
                ReturnedValueNode::StoredElement { input, fields, take: false, .. } => {
                    if needed[index] {
                        let bases = values.get(*input)?;
                        if bases.is_empty() { return None; }
                        for base in bases {
                            let mut backing = base.clone();
                            backing.fields.extend(fields.iter().cloned());
                            for origin in self.stored_slot_origins(&backing, ty, span)? {
                                if !origins.contains(&origin) { origins.push(origin); }
                            }
                        }
                    }
                    origins
                }
                ReturnedValueNode::BorrowedIndex { source, .. } => values.get(*source)?.clone(),
                ReturnedValueNode::BorrowedField { input, fields, .. } => {
                    let mut places = values.get(*input)?.clone();
                    for place in &mut places { place.fields.extend(fields.iter().cloned()); }
                    places
                }
                ReturnedValueNode::BorrowedVariant { input, fields, cases, .. } => {
                    // The reference addresses storage inside the input. Following the
                    // references stored in the record would substitute their lifetimes.
                    for base in values.get(*input)? {
                        for position in cases.iter().filter_map(|case| case.returned_field) {
                            let mut place = base.clone();
                            place.fields.extend(fields.iter().cloned());
                            place.fields.push(position.to_string().into());
                            if !origins.contains(&place) { origins.push(place); }
                        }
                    }
                    origins
                }
                ReturnedValueNode::Literal(_) | ReturnedValueNode::ModuleCallable { .. } | ReturnedValueNode::Compound { .. }
                | ReturnedValueNode::ScalarBinary { .. } | ReturnedValueNode::ScalarRead(_)
                | ReturnedValueNode::Condition(_) | ReturnedValueNode::BooleanNot(_)
                | ReturnedValueNode::Index { .. } | ReturnedValueNode::SelectedCall { .. } => List::new(),
                ReturnedValueNode::Field { source, .. }
                | ReturnedValueNode::TupleIndex { source, .. } => {
                    // The type derivation admits only direct declared projections.
                    // Copying an owned nominal field may still run user code.
                    if !self.return_value_has_trivial_cleanup(ty) {
                        return None;
                    }
                    if needed[index] {
                        self.projected_origins_for_type(
                            facts.nodes.get(*source)?.clone(),
                            values.get(*source)?.clone(),
                            span,
                        )?.1
                    } else {
                        List::new()
                    }
                }
                ReturnedValueNode::Tuple(parts)
                | ReturnedValueNode::Closure { captures: parts, .. }
                | ReturnedValueNode::Variant { fields: parts, .. } => {
                    for part in parts { include(*part)?; }
                    origins
                }
                ReturnedValueNode::Record { fields, .. } => {
                    for (_, part) in fields { include(*part)?; }
                    origins
                }
                ReturnedValueNode::Choice { arms, .. } => {
                    for arm in arms { include(*arm)?; }
                    origins
                }
            };
            values.push(origins);
        }
        for local in &derivation.locals {
            if !self.return_value_has_trivial_cleanup(facts.nodes.get(*local)?) {
                return None;
            }
        }
        let origins = values.get(derivation.result)?.clone();
        if invoking && facts.writes_through_borrow && !self.refinement_evidence.is_empty() {
            // The reborrow can change a different binding's value without
            // replacing the reference stored in the outer record. Retire
            // guards of the input and its known referents when the call runs.
            let mut mutable_inputs = List::new();
            for (value, ty) in args.iter().zip(&params).chain(receiver.zip(declared_receiver.as_ref())) {
                if self.reference_mode(ty, span).ok()? == Some(true) { mutable_inputs.push(value); }
            }
            self.invalidate_input_referent_refinements(mutable_inputs);
        }
        Some(origins)
    }

    /// Prove a destructive read through a selected method, optionally
    /// forwarded from one inline field. The replacement must be an empty
    /// variant of the exchanged type. No cleanup, computed arguments, or
    /// unexamined calls can introduce new payload loans into that slot.
    pub(super) fn closed_receiver_exchange(
        &self,
        span: verum_ast::Span,
        result: &Type,
        owned: &Type,
        mut place: RecordReceiver,
    ) -> Option<RecordReceiver> {
        use super::callable_properties::{MAX_SOURCE_CALL_STEPS, has_explicit_source_semantics};
        use verum_ast::PathSegment;

        fn tail(function: &FunctionDecl) -> Option<&Expr> {
            let [receiver] = function.params.as_slice() else { return None; };
            if !matches!(receiver.kind, FunctionParamKind::SelfRefMut)
                || !function.generics.is_empty()
                || !has_explicit_source_semantics(function)
            {
                return None;
            }
            TypeChecker::source_forwarding_expression(function)
        }

        if self.source_type_registration.checking_callable_evidence {
            return None;
        }
        let (owner, method) = self.type_registry.callable_declaration(span)?;
        if method.body.is_none() {
            // Body-free signatures cannot grant this by themselves. Replay only
            // a declaration-specific proof made from the selected VBC bodies.
            let receiver = self.unifier.apply(owned);
            let (parent, receiver_args) = self.conversion_nominal_head(&receiver)?;
            let metadata = self.core_metadata.as_ref()?;
            let result = self.unifier.apply(result);
            let (sum, result_args) = self.conversion_nominal_head(&result)?;
            if !self.protocol_dispatch_type_is_known(&receiver)
                || !self.protocol_dispatch_type_is_known(&result)
                || receiver_args != result_args
            {
                return None;
            }
            let proof = metadata.checked_receiver_exchange(owner, method, &parent, &sum)?;
            let slot = if let Some(field) = proof {
                place.fields.push(field.clone());
                self.lookup_field_type(&receiver, field)?
            } else {
                receiver
            };
            return self.types_equivalent(&slot, &result).then_some(place);
        }
        let Type::Reference { mutable: true, inner } = self.type_registry.declared_receiver(span)? else {
            return None;
        };
        let body = tail(method)?;
        let slot = match &body.kind {
            ExprKind::MethodCall { receiver, args, type_args, .. }
                if args.is_empty() && type_args.is_empty() => {
                let ExprKind::Field { field, .. } = &unparen(receiver).kind else { return None; };
                self.lookup_field_type(inner, &field.name)?
            }
            ExprKind::Call { args, .. } if args.len() == 2 => inner.as_ref().clone(),
            _ => return None,
        };
        if !self.types_equivalent(&slot, result)
            || slot.contains_type(|part| matches!(part, Type::Unknown | Type::Placeholder { .. }))
        {
            return None;
        }
        let graph = Shared::new(parking_lot::RwLock::new(self.module_registry.read().clone()));
        let mut remaining = MAX_SOURCE_CALL_STEPS;
        let owner = self.checked_projection_owner(span, &graph, &mut remaining, true)?;
        let nested;
        let (checker, exchange) = if let ExprKind::MethodCall { receiver, .. } = &body.kind {
            place.fields.push(retained_factory::own_field(&owner, receiver)?.clone());
            if owner.deref_adjustments.contains_key(&body.span) { return None; }
            let (_, target) = owner.type_registry.callable_declaration(body.span)?;
            let transfer = tail(target)?;
            if !matches!(transfer.kind, ExprKind::Call { .. }) { return None; }
            nested = owner.checked_projection_owner(body.span, &graph, &mut remaining, false)?;
            (&nested, transfer)
        } else {
            (&owner, body)
        };
        let ExprKind::Call { args, .. } = &exchange.kind else { return None; };
        let (destination, Some(incoming)) = checker.exchange_parameters(exchange.span)? else {
            return None;
        };
        if args.len() != 2 || checker.deref_adjustments.contains_key(&exchange.span)
            || args.iter().any(|arg| checker.deref_adjustments.contains_key(&arg.span))
            || !matches!(&args.get(destination)?.kind, ExprKind::Path(path)
                if matches!(path.segments.as_slice(), [PathSegment::SelfValue]))
            || !is_empty_source_variant(checker, args.get(incoming)?, &slot)
        {
            return None;
        }
        Some(place)
    }

    /// A checked, argument-free removal transfers an existing element. Scalar
    /// updates to the ring do not install new loans in the remaining slots.
    pub(super) fn observe_removed_element(&mut self, span: verum_ast::Span, receiver: &Expr) -> Option<bool> {
        if self.source_type_registration.checking_callable_evidence {
            return None;
        }
        let Type::Reference { mutable: true, inner } = self.type_registry.declared_receiver(span)?.clone()
        else {
            return None;
        };
        let (owner, [element]) = self.conversion_nominal_head(&inner)? else {
            return None;
        };
        self.declared_runtime_storage_carrier(&owner)?;
        let element = element.clone();
        if !self.carries_stored_loan(&element) {
            return None;
        }
        let Type::Function {
            return_type,
            params,
            contexts,
            ..
        } = self.type_registry.lookup_call_target(span)?.clone()
        else {
            return None;
        };
        if !params.is_empty()
            || contexts.as_ref().is_some_and(|inputs| !inputs.is_empty())
            || !self.carries_stored_loan(&return_type)
        {
            return None;
        }
        let (_, method) = self.type_registry.callable_declaration(span)?.clone();
        let graph = Shared::new(parking_lot::RwLock::new(self.module_registry.read().clone()));
        let mut budget = super::callable_properties::MAX_SOURCE_CALL_STEPS;
        let mut checker = self.checked_projection_owner(span, &graph, &mut budget, false)?;
        let body = returned_body(&checker, &method, BodyUse::RemovedElement)?;
        if !body
            .nodes
            .iter()
            .any(|node| matches!(node, ReturnedValueNode::StoredElement { take: true, .. }))
        {
            return None;
        }
        let calls = checker.scalar_call_proofs(&body)?;
        let facts = self.borrowed_result_facts(&body, &inner, &[], &return_type, true, span, &calls)?;
        let moved_into_result = |target: usize| -> bool {
            if !matches!(body.nodes.get(target), Some(ReturnedValueNode::StoredElement { take: true, .. })) {
                return false;
            }
            let mut work = List::from_single(body.result);
            let mut seen = Set::new();
            while let Some(node_idx) = work.pop() {
                if node_idx == target { return true; }
                if !seen.insert(node_idx) { continue; }
                match body.nodes.get(node_idx) {
                    Some(ReturnedValueNode::Variant { fields: parts, .. } | ReturnedValueNode::Tuple(parts)) => {
                        work.extend(parts.iter().copied());
                    }
                    Some(ReturnedValueNode::Record { fields, .. }) => {
                        work.extend(fields.iter().map(|(_, idx)| *idx));
                    }
                    Some(ReturnedValueNode::Choice { arms, .. }) => {
                        work.extend(arms.iter().copied());
                    }
                    _ => {}
                }
            }
            false
        };
        if !facts.writes.iter().all(|field| self.forwarding_scalar(field))
            || body.locals.iter().any(|local| {
                !moved_into_result(*local)
                    && facts
                        .nodes
                        .get(*local)
                        .is_none_or(|ty| !self.return_value_has_trivial_cleanup(ty))
            })
            || !self.result_uses_payloads(&body, &facts, ResultInputs::RemovedElement)
        {
            return None;
        }

        let origins = self.slot_value_origins(receiver, &element, true);
        let complete = origins.is_some();
        if complete {
            self.record_owned_value_origins(span, origins, true);
        }
        Some(complete)
    }

    /// Every returned reference in this selected body addresses an element
    /// or range in a shared backing allocation stored in the receiver. The
    /// caller must also prove the complete body and its write footprint.
    pub(super) fn returns_shared_receiver_backing(
        &self, receiver: &Type, span: verum_ast::Span
    ) -> bool {
        self.result_reads_receiver_storage(receiver, span, false)
    }

    fn result_reads_receiver_storage(&self, receiver: &Type, span: verum_ast::Span, include_stored_references: bool) -> bool {
        let Some(body) = self.type_registry.returned_value(span) else {
            return false;
        };
        let mut pending = List::from_single(body.result);
        let mut visited = Set::new();
        let mut found = false;
        while let Some(index) = pending.pop() {
            if !visited.insert(index) {
                continue;
            }
            match body.nodes.get(index) {
                Some(ReturnedValueNode::Choice { arms, .. }) => pending.extend(arms.iter().copied()),
                Some(ReturnedValueNode::Variant { fields, .. } | ReturnedValueNode::Tuple(fields)) => {
                    pending.extend(fields.iter().copied());
                }
                Some(ReturnedValueNode::Literal(_)) => (),
                Some(ReturnedValueNode::Field { source, name }) if include_stored_references => {
                    if !matches!(body.nodes.get(*source), Some(ReturnedValueNode::Receiver))
                        || !matches!(self.lookup_field_type(receiver, name),
                            Some(Type::Reference { mutable: false, .. } | Type::CheckedReference { mutable: false, .. }))
                    {
                        return false;
                    }
                    found = true;
                }
                Some(ReturnedValueNode::BorrowedIndex { source, mutable: false, .. }) => {
                    let Some(ReturnedValueNode::Field { source, name }) = body.nodes.get(*source) else {
                        return false;
                    };
                    if !matches!(body.nodes.get(*source), Some(ReturnedValueNode::Receiver))
                        || !matches!(self.lookup_field_type(receiver, name),
                            Some(Type::Reference { mutable: false, inner } | Type::CheckedReference { mutable: false, inner })
                            if inner.sequence_domain().is_some())
                    {
                        return false;
                    }
                    found = true;
                }
                _ => return false,
            }
        }
        found
    }

    fn checked_receiver_backing_origins(
        &mut self,
        receiver: &Expr,
        declared: &Type,
        span: verum_ast::Span,
    ) -> Option<List<RecordReceiver>> {
        let Type::Reference { mutable: true, inner } = declared else {
            return None;
        };
        if !self.returns_shared_receiver_backing(inner, span) {
            return None;
        }
        // This checks the selected declaration in its own module, including
        // guards, bounds, every call and cleanup, before observing the input.
        let super::callable_properties::ReceiverLoanWrites::Fields(writes) =
            self.selected_receiver_loan_writes(span)?
        else {
            return None;
        };
        if !writes.is_empty() {
            return None;
        }
        let places = self.closed_call_input_origins(receiver, declared, CallInputUse::Observed)?;
        Some(self.projected_origins_for_type(declared.clone(), places, span)?.1)
    }

    pub(super) fn invalidate_input_referent_refinements<'a>(&mut self, inputs: impl IntoIterator<Item = &'a Expr>) {
        if self.refinement_evidence.is_empty() { return; }
        let mut changed = List::new();
        for value in inputs {
            let Some(root) = self.reference_result_origin(value)
                .or_else(|| self.call_input_place(value).map(|place| place.0)) else {
                changed.clear();
                break;
            };
            if let Some(referents) = self.ctx.env.referent_value_origins(&root) {
                changed.extend(referents);
            }
            changed.push(root);
        }
        self.refinement_evidence.invalidate_write(&changed);
    }

    /// Complete a source signature before caller instantiation. An unknown
    /// callable is never solved from the caller's desired result: only the
    /// exact declaration's closed body and its own parameter types contribute.
    pub(super) fn structural_source_result(
        &mut self,
        body: &ReturnedValue,
        parameters: &[Type],
        span: verum_ast::Span,
    ) -> Option<Type> {
        let facts = self.returned_body_types(body, parameters, None, None, span)?;
        facts.nodes.get(body.result).cloned()
    }

    /// The source derivation starts with one node per formal parameter. Each
    /// must occur exactly once inside the returned constructors. Their field
    /// types come from the instantiated record and sum declarations.
    pub(super) fn record_encloses_parameters(
        &mut self, body: &ReturnedValue, parameters: &[Type], result: &Type, span: verum_ast::Span,
    ) -> bool {
        if !matches!(body.nodes.get(body.result), Some(ReturnedValueNode::Record { .. })) {
            return false;
        }
        let Some(used) = constructor_inputs(body) else { return false };
        parameters.iter().enumerate().all(|(index, _)| {
            used.get(index) == Some(&true)
                && matches!(body.nodes.get(index), Some(ReturnedValueNode::Parameter(input)) if *input == index)
        }) && self.returned_body_types_with_calls(body, parameters, None, Some(result), span, &Map::new()).is_some()
    }

    /// One flat type derivation serves source result inference and call-site
    /// payload reasoning. This supplies type facts, not permission to copy,
    /// mutate or drop a value; the ownership consumer checks those separately.
    fn returned_body_types(
        &mut self,
        body: &ReturnedValue,
        parameters: &[Type],
        receiver: Option<&Type>,
        result: Option<&Type>,
        span: verum_ast::Span,
    ) -> Option<ReturnedBodyTypes> {
        let calls = self.scalar_call_proofs(body)?;
        self.returned_body_types_with_calls(body, parameters, receiver, result, span, &calls)
    }

    /// Validate that any references returned by this concrete shared-receiver
    /// implementation came from stored values. Accessing a field by value
    /// can copy its existing reference. Taking the address of an inline field
    /// creates a loan of different storage.
    pub(super) fn receiver_result_only_uses_payloads(
        &mut self, body: &ReturnedValue, subject: &Type, output: &Type, span: verum_ast::Span,
    ) -> bool {
        let Some(calls) = self.scalar_call_proofs(body) else { return false };
        self.borrowed_result_facts(body, subject, &[], output, false, span, &calls)
            .is_some_and(|facts| self.result_uses_payloads(body, &facts, ResultInputs::ReceiverPayload))
    }

    /// Reading a shared reference from a field copies its referent. The
    /// consuming receiver still owns cleanup of all of its fields.
    pub(in crate::infer) fn consumed_source_field_result(
        &mut self, scheme: &crate::TypeScheme, receiver: &Type, result: &Type, site: verum_ast::Span,
    ) -> bool {
        if scheme.receiver_kind != Some(crate::core_metadata::ReceiverKind::SelfValue)
            || !matches!(result, Type::Reference { mutable: false, .. }
                | Type::CheckedReference { mutable: false, .. })
        { return false; }
        let Some((owner, source)) = &scheme.callable_source else { return false };
        if source.params.len() != 1 || !verum_ast::source_signature::needs_checked_consumed_default(source) { return false; }
        let Some(body) = self.with_source_signature_scope(owner, |checker|
            returned_source_body(checker, source)) else { return false };
        if !body.writes.is_empty() || !body.locals.is_empty() { return false; }
        let Some(ReturnedValueNode::Field { source, .. }) = body.nodes.get(body.result) else {
            return false;
        };
        matches!(body.nodes.get(*source), Some(ReturnedValueNode::Receiver))
            && self.returned_body_types(&body, &[], Some(receiver), Some(result), site).is_some()
    }

    pub(super) fn checked_borrowed_calls(&mut self, body: Shared<ReturnedValue>) -> CheckedBorrowedMethod {
        CheckedBorrowedMethod { calls: self.scalar_call_proofs(&body), body }
    }

    pub(super) fn borrowed_method_returns_payload(
        &mut self, method: &CheckedBorrowedMethod, subject: &Type, operands: &[Type], output: &Type, mutable: bool, span: verum_ast::Span,
    ) -> bool {
        let Some(calls) = &method.calls else { return false };
        self.borrowed_result_facts(&method.body, subject, operands, output, mutable, span, calls)
            .is_some_and(|facts| self.result_uses_payloads(&method.body, &facts, ResultInputs::ReceiverPayload))
    }

    pub(super) fn borrowed_result_receiver_loan(
        &mut self, method: &CheckedBorrowedMethod, subject: &Type, operands: &[Type], output: &Type, span: verum_ast::Span,
    ) -> Option<ReceiverLoan> {
        let body = &method.body;
        let facts = self.borrowed_result_facts(body, subject, operands, output, true, span, method.calls.as_ref()?)?;
        [
            (ResultInputs::None, ReceiverLoan::None),
            (ResultInputs::ReceiverPayload, ReceiverLoan::Payload),
            (ResultInputs::ReceiverPlace, ReceiverLoan::Place),
            (ResultInputs::ReceiverAndPayload, ReceiverLoan::PlaceAndPayload),
        ].into_iter().find(|(allowed, _)| self.result_uses_payloads(body, &facts, *allowed))
            .map(|(_, origin)| origin)
    }

    fn borrowed_result_facts(
        &mut self, body: &ReturnedValue, subject: &Type, operands: &[Type], output: &Type, mutable: bool,
        span: verum_ast::Span, calls: &Map<verum_ast::Span, ScalarCallProof>,
    ) -> Option<ReturnedBodyTypes> {
        if !mutable && !body.writes.is_empty() { return None; }
        let receiver = Type::Reference { mutable, inner: Box::new(subject.clone()) };
        let facts = self.returned_body_types_with_calls(body, operands, Some(&receiver), Some(output), span, calls)?;
        if facts.writes_through_borrow || facts.writes.iter().any(|field| self.carries_stored_loan(field)) {
            return None;
        }
        // Retiring a local or replacing a field can invoke user code. The
        // borrowed operands must stay scoped even when the result is a scalar.
        if !operands.is_empty()
            && (facts.writes.iter().any(|field| !self.return_value_has_trivial_cleanup(field))
                || body.locals.iter().any(|index| facts.nodes.get(*index)
                    .is_none_or(|ty| !self.return_value_has_trivial_cleanup(ty))))
        {
            return None;
        }
        Some(facts)
    }

    fn result_uses_payloads(
        &self, body: &ReturnedValue, facts: &ReturnedBodyTypes, allowed: ResultInputs,
    ) -> bool {
        use ReturnedValueNode as Node;
        let mut outside: List<bool> = List::new();
        for (index, node) in body.nodes.iter().enumerate() {
            let Some(ty) = facts.nodes.get(index) else { return false; };
            let known = |part: &usize| outside.get(*part) == Some(&true);
            let independent = !self.carries_stored_loan(ty) || match node {
                Node::Parameter(input) => matches!(allowed, ResultInputs::ExcludingArgument(arg) if arg != *input),
                Node::StoredElement { input, fields, take, .. } => matches!(body.nodes.get(*input), Some(Node::Receiver))
                    && if *take { allowed == ResultInputs::RemovedElement && fields.is_empty() }
                       else { matches!(allowed, ResultInputs::ReceiverPayload | ResultInputs::ReceiverAndPayload) },
                Node::BorrowedField { input, .. } => matches!(allowed, ResultInputs::ReceiverPlace | ResultInputs::ReceiverAndPayload)
                    && matches!(body.nodes.get(*input), Some(Node::Receiver)),
                Node::Field {source, ..} | Node::TupleIndex {source, ..} => {
                    let input = match body.nodes.get(*source) {
                        Some(Node::Receiver) => matches!(allowed, ResultInputs::ReceiverPayload | ResultInputs::ReceiverAndPayload),
                        Some(Node::Parameter(input)) => allowed == ResultInputs::ExcludingArgument(*input),
                        _ => false,
                    };
                    input || known(source)
                }
                Node::Record {fields, ..} => fields.iter().all(|(_, part)| known(part)),
                Node::ModuleCallable { .. } => true,
                Node::Tuple(parts) | Node::Variant { fields: parts, .. }
                | Node::Closure { captures: parts, .. } => parts.iter().all(known),
                Node::Choice {arms, ..} => arms.iter().all(known),
                // Reborrowing an element keeps the backing storage of the
                // checked slice or array reference. An element containing a
                // loan also needs evidence for the referent stored in it.
                Node::BorrowedIndex { source, mutable: false, .. } => known(source)
                    && matches!(facts.nodes.get(*source),
                        Some(Type::Reference { mutable: false, inner }
                            | Type::CheckedReference { mutable: false, inner })
                        if inner.sequence_domain().is_some_and(|(item, _)| !self.carries_stored_loan(item))),
                _ => false,
            };
            outside.push(independent);
        }
        outside.get(body.result) == Some(&true)
    }

    pub(super) fn selected_borrowed_leaf(
        &mut self,
        body: &ReturnedValue,
        subject: &Type,
        kind: crate::core_metadata::ReceiverKind,
        parameters: &[Type],
        output: &Type,
        span: verum_ast::Span,
    ) -> Option<Option<Text>> {
        use ReturnedValueNode as Node;
        if (!body.writes.is_empty() && kind != crate::core_metadata::ReceiverKind::SelfMut)
            || (!parameters.is_empty()
                && body.writes.iter().any(|write| {
                    !matches!(body.nodes.get(write.input), Some(Node::Receiver))
                }))
            || body.nodes.len() > MAX_RETURNED_VALUE_STEPS
        {
            return None;
        }
        let declared = Type::reference(
            kind == crate::core_metadata::ReceiverKind::SelfMut,
            subject.clone(),
        );
        let facts =
            self.returned_body_types(body, parameters, Some(&declared), Some(output), span)?;
        // A cursor may update its position before returning a stored reference.
        // Only direct writes to fields with no loans or observable cleanup
        // preserve the field contents used by the caller.
        if facts.writes_through_borrow
            || body.locals.iter().any(|local| {
                facts.nodes.get(*local).is_none_or(|ty| {
                    !self.forwarding_scalar(ty) && !matches!(ty,
                        Type::Reference { mutable: false, .. }
                            | Type::CheckedReference { mutable: false, .. }
                    )
                })
            })
            || facts.writes.iter().any(|field| {
                self.carries_stored_loan(field) || !self.return_value_has_trivial_cleanup(field)
            })
            || body
                .nodes
                .iter()
                .any(|node| matches!(node, Node::SelectedCall { .. }))
        {
            return None;
        }
        if !self.carries_stored_loan(output) {
            return Some(None);
        }
        let mut pending = List::from_single(body.result);
        let mut visited = Set::new();
        let mut leaf = None;
        while let Some(index) = pending.pop() {
            if !visited.insert(index) {
                continue;
            }
            let ty = facts.nodes.get(index)?;
            if !self.carries_stored_loan(ty) {
                continue;
            }
            match body.nodes.get(index)? {
                Node::Field { source, name }
                    if matches!(body.nodes.get(*source), Some(Node::Receiver))
                        && matches!(
                            ty,
                            Type::Reference { mutable: false, .. }
                                | Type::CheckedReference { mutable: false, .. }
                        ) =>
                {
                    if leaf.as_ref().is_some_and(|known| known != name) {
                        return None;
                    }
                    leaf = Some(name.clone());
                }
                Node::Tuple(parts) | Node::Variant { fields: parts, .. } => {
                    pending.extend(parts.iter().copied())
                }
                Node::Record { fields, .. } => {
                    pending.extend(fields.iter().map(|(_, value)| *value))
                }
                Node::Choice { arms, .. } => pending.extend(arms.iter().copied()),
                _ => return None,
            }
            if pending.len() > MAX_RETURNED_VALUE_STEPS {
                return None;
            }
        }
        leaf.map(Some)
    }

    pub(super) fn selected_field_contents(
        &mut self,
        expression: &Expr,
        declared: &Type,
        fields: &[Text],
        span: verum_ast::Span,
    ) -> Option<List<RecordReceiver>> {
        let target = self.borrowed_input_field_type(declared, false, fields, span)?;
        let mut places =
            self.closed_call_input_origins(expression, declared, CallInputUse::Observed)?;
        for place in &mut places {
            place.fields.extend(fields.iter().cloned());
        }
        self.read_value_origins(Type::reference(false, target), places, span, true)
            .map(|(_, contents)| contents)
    }

    pub(super) fn constructor_accepts_match_payload(
        &mut self,
        body: &ReturnedValue,
        payload: &Type,
        result: &Type,
        site: verum_ast::Span,
    ) -> bool {
        self.returned_body_types(body, std::slice::from_ref(payload), None, Some(result), site).is_some()
    }

    fn returned_body_types_with_calls(
        &mut self, body: &ReturnedValue, parameters: &[Type], receiver: Option<&Type>,
        result: Option<&Type>, span: verum_ast::Span, calls: &Map<verum_ast::Span, ScalarCallProof>,
    ) -> Option<ReturnedBodyTypes> {
        let mut expected: List<Option<Type>> = (0..body.nodes.len()).map(|_| None).collect();
        *expected.get_mut(body.result)? = result.map(|ty| self.unifier.apply(ty));
        let mut writes = List::new();
        let mut writes_through_borrow = false;
        for write in &body.writes {
            let input = match body.nodes.get(write.input)? {
                ReturnedValueNode::Parameter(index) => parameters.get(*index)?,
                ReturnedValueNode::Receiver => receiver?,
                _ => return None,
            };
            let mut field = match self.place_reference_head(input, span).ok()? {
                Type::Reference {
                    mutable: true,
                    inner,
                }
                | Type::CheckedReference {
                    mutable: true,
                    inner,
                }
                | Type::UnsafeReference {
                    mutable: true,
                    inner,
                } => *inner,
                _ => return None,
            };
            let mut through_borrow = write.fields.is_empty();
            for name in &write.fields {
                field = match self.place_reference_head(&field, span).ok()? {
                    Type::Reference { mutable: true, inner }
                    | Type::CheckedReference { mutable: true, inner } => {
                        through_borrow = true;
                        *inner
                    }
                    Type::Reference { .. } | Type::CheckedReference { .. }
                    | Type::UnsafeReference { .. } | Type::GenRef { .. } => return None,
                    owned => owned,
                };
                field = self.lookup_field_type(&field, name)?;
            }
            let field = self.unifier.apply(&field);
            // An ordinary reborrow owns the selected scalar write only. A
            // reference-bearing destination could replace loans of the
            // referent, whose owner differs from this outer input.
            if through_borrow && field.primitive_name().is_none()
                && !self.has_registered_scalar_storage(&field) {
                return None;
            }
            writes_through_borrow |= through_borrow;
            let slot = expected.get_mut(write.value)?;
            if slot.as_ref().is_some_and(|previous| !self.protocol_checker.read().types_structurally_equal(previous, &field)) {
                return None;
            }
            *slot = Some(field.clone());
            writes.push(field);
        }
        // Push declared result/field constraints into structural constructors.
        // A constructor without an inferable nominal application stays unknown.
        for (index, node) in body.nodes.iter().enumerate().rev() {
            let Some(ty) = expected[index].as_ref() else {
                continue;
            };
            let components: List<(usize, Type)> = match node {
                ReturnedValueNode::Tuple(parts) => {
                    let types = match ty {
                        Type::Unit if parts.is_empty() => List::new(),
                        Type::Tuple(types) if types.len() == parts.len() => types.clone(),
                        _ => return None,
                    };
                    parts.iter().copied().zip(types).collect()
                }
                ReturnedValueNode::Choice { condition, arms } => List::from_iter([
                    (*condition, Type::Bool), (arms[0], ty.clone()), (arms[1], ty.clone()),
                ]),
                ReturnedValueNode::Compound { left, right, .. } => {
                    List::from_iter([(*left, ty.clone()), (*right, ty.clone())])
                }
                ReturnedValueNode::Variant { owner, name, fields } => {
                    let (declared, _) = self.conversion_nominal_head(ty)?;
                    // The language registrar can represent a standard sum by
                    // a synthetic one-segment path. VBC retains its full owner.
                    // A source spelling or a shadowing declaration must never
                    // acquire that identity by suffix alone.
                    if declared != *owner && !(matches!(ty, Type::Named { path, .. }
                        if path.span.is_empty() && path.span.file_id.is_dummy() && path.as_ident().is_some())
                        && !self.current_module_declared_types.contains(declared.as_str())
                        && self.canonical_carrier_owner(&declared) == *owner)
                    {
                        return None;
                    }
                    let Type::Variant(variants) = self.expand_generic_to_variant(ty).ok()? else { return None; };
                    let payload = variants.get(name)?;
                    let types = match (fields.len(), payload) {
                        (0, Type::Unit) => List::new(),
                        (1, payload) => List::from_iter([payload.clone()]),
                        (count, Type::Tuple(parts)) if count == parts.len() => parts.clone(),
                        _ => return None,
                    };
                    fields.iter().copied().zip(types).collect()
                }
                ReturnedValueNode::Record { owner, case, fields } => {
                    if self.conversion_nominal_head(ty)?.0 != *owner {
                        return None;
                    }
                    let declared = if let Some(name) = case {
                        let Type::Variant(mut cases) = self.expand_generic_to_variant(ty).ok()? else {
                            return None;
                        };
                        let Type::Record(declared) = cases.shift_remove(name)? else { return None; };
                        declared
                    } else {
                        self.resolve_to_record_type(ty)?
                    };
                    let mut seen = Set::new();
                    if declared.len() != fields.len() || !fields.iter().all(|(name, _)| seen.insert(name)) {
                        return None;
                    }
                    fields
                        .iter()
                        .map(|(name, value)| Some((*value, declared.get(name)?.clone())))
                        .collect::<Option<List<_>>>()?
                }
                _ => List::new(),
            };
            for (component, ty) in components {
                let slot = expected.get_mut(component)?;
                if slot.as_ref().is_some_and(|known| !self.protocol_checker.read().types_structurally_equal(known, &ty)) {
                    return None;
                }
                *slot = Some(ty);
            }
        }

        let mut nodes: List<Type> = List::new();
        for (index, node) in body.nodes.iter().enumerate() {
            let ty = match node {
                ReturnedValueNode::Parameter(parameter) => {
                    self.unifier.apply(parameters.get(*parameter)?)
                }
                ReturnedValueNode::Receiver => self.unifier.apply(receiver?),
                ReturnedValueNode::Literal(ty) => ty.clone(),
                ReturnedValueNode::ModuleCallable { owner, name, declaration } => {
                    let qualified = verum_common::qualified_name::qualify_module_name(owner, name);
                    let selected = self.ctx.env.lookup_in_root_only(&qualified)
                        .or_else(|| self.ctx.env.lookup_in_root_only(name))?;
                    let (declaring, function) = selected.callable_source.as_ref()?;
                    if declaring != owner || function.span != *declaration || function.name.name != *name
                        || selected.impl_self_type.is_some() || selected.receiver_kind.is_some() { return None; }
                    let required = expected[index].as_ref()?;
                    if !matches!(required, Type::Function { .. })
                        || !self.subtyping.is_subtype(&selected.ty, required) {
                        return None;
                    }
                    required.clone()
                }
                ReturnedValueNode::Closure { arity, captures, body: closure } => {
                    let callable = expected[index].as_ref()?;
                    let Type::Function { params, return_type, contexts, .. } = callable else { return None; };
                    if *arity != params.len() || contexts.as_ref().is_some_and(|scope| !scope.is_empty()) {
                        return None;
                    }
                    let mut inputs = params.clone();
                    for &capture in captures {
                        let ty = nodes.get(capture)?;
                        if !self.forwarding_scalar(ty) && !matches!(ty, Type::Reference { mutable: false, .. }
                            | Type::CheckedReference { mutable: false, .. }) { return None; }
                        inputs.push(ty.clone());
                    }
                    // The capture walk refuses nested closures and selected calls. Its
                    // result must match the declared signature with these actual captures.
                    self.returned_body_types(closure, &inputs, None, Some(return_type), span)?;
                    callable.clone()
                }
                ReturnedValueNode::BorrowedField { input, fields, mutable } => {
                    let field = self.borrowed_input_field_type(nodes.get(*input)?, *mutable, fields, span)?;
                    // Borrowing a field holding a reference introduces an additional
                    // indirection. Its slot and referent need distinct identities.
                    if self.reference_mode(&field, span).ok()?.is_some() { return None; }
                    Type::reference(*mutable, field)
                }
                ReturnedValueNode::BorrowedVariant { input, fields, mutable, owner, cases, terminal_wildcard } => {
                    let sum = self.borrowed_input_field_type(nodes.get(*input)?, *mutable, fields, span)?;
                    if &self.conversion_nominal_head(&sum)?.0 != owner { return None; }
                    let Type::Variant(variants) = self.expand_generic_to_variant(&sum).ok()? else { return None; };
                    let mut covered = Set::new();
                    let mut result = None;
                    for case in cases {
                        if !covered.insert(&case.name) { return None; }
                        let payload = variants.get(&case.name)?;
                        if let Some(position) = case.returned_field {
                            let field = match (case.arity, position, payload) {
                                (1, 0, payload) => payload,
                                (arity, index, Type::Tuple(parts)) if arity == parts.len() => parts.get(index)?,
                                _ => return None,
                            };
                            let borrow = Type::reference(*mutable, field.clone());
                            if result.as_ref().is_some_and(|other| other != &borrow) { return None; }
                            result = Some(borrow);
                        }
                    }
                    if !terminal_wildcard && covered.len() != variants.len() { return None; }
                    result?
                }
                ReturnedValueNode::RetainedCopy { handle, counter, access, address } => {
                    // The registered operation copies the borrowed handle and writes only
                    // its scalar counter. Resolve each place component in the selected
                    // signature. Calls and user-defined dereference have no such proof.
                    let mut counter_type = nodes.get(*counter)?.clone();
                    let mut writable = self.reference_mode(&counter_type, span).ok()? == Some(true);
                    for step in access {
                        let head = self.place_reference_head(&counter_type, span).ok()?;
                        let permission = self.reference_mode(&head, span).ok()?;
                        writable &= permission != Some(false);
                        counter_type = match step {
                            CounterAccess::Dereference => {
                                permission?;
                                self.read_value_origins(head, List::new(), span, true)?.0
                            }
                            CounterAccess::Field(name) => {
                                let head = if permission.is_some() {
                                    self.read_value_origins(head, List::new(), span, true)?.0
                                } else { head };
                                if self.reference_mode(&head, span).ok()?.is_some() { return None; }
                                self.unifier.apply(&self.lookup_field_type(&head, name)?)
                            }
                        };
                    }
                    match address {
                        CounterAddress::Argument => {
                            if self.reference_mode(&counter_type, span).ok()? != Some(true) { return None; }
                            counter_type = self.read_value_origins(counter_type, List::new(), span, true)?.0;
                        }
                        CounterAddress::MutableBorrow if !writable => return None,
                        CounterAddress::MutableBorrow => (),
                    }
                    if counter_type != Type::u32_refined(0) { return None; }
                    let handle_type = nodes.get(*handle)?;
                    if self.reference_mode(handle_type, span).ok()?.is_none() { return None; }
                    self.read_value_origins(handle_type.clone(), List::new(), span, true)?.0
                }
                ReturnedValueNode::Field { source, name } => {
                    let (head, _) = self.projected_origins_for_type(
                        nodes.get(*source)?.clone(),
                        List::new(),
                        span,
                    )?;
                    self.unifier.apply(&self.lookup_field_type(&head, name)?)
                }
                ReturnedValueNode::TupleIndex { source, index } => {
                    let (head, _) = self.projected_origins_for_type(
                        nodes.get(*source)?.clone(),
                        List::new(),
                        span,
                    )?;
                    let Type::Tuple(parts) = head else {
                        return None;
                    };
                    parts.get(*index)?.clone()
                }
                ReturnedValueNode::Tuple(parts) => {
                    if parts.is_empty() {
                        Type::Unit
                    } else {
                        Type::Tuple(
                            parts
                                .iter()
                                .map(|part| nodes.get(*part).cloned())
                                .collect::<Option<List<_>>>()?,
                        )
                    }
                }
                ReturnedValueNode::Record { .. } | ReturnedValueNode::Variant { .. } => expected[index].as_ref()?.clone(),
                ReturnedValueNode::SelectedCall { span, receiver, arguments } => {
                    let arguments = arguments.iter().map(|index| nodes.get(*index).cloned())
                        .collect::<Option<List<_>>>()?;
                    let receiver = match receiver { Some(index) => Some(nodes.get(*index)?), None => None };
                    let proof = calls.get(span)?;
                    writes_through_borrow |= proof.writes_through_borrow;
                    self.scalar_call_result(proof, *span, &arguments, receiver)?
                }
                ReturnedValueNode::Choice { condition, arms } => {
                    let first = nodes.get(arms[0])?;
                    if nodes.get(*condition)? != &Type::Bool || first != nodes.get(arms[1])? {
                        return None;
                    }
                    first.clone()
                }
                ReturnedValueNode::Condition(source) => {
                    if nodes.get(*source)? != &Type::Bool { return None; }
                    Type::Unit
                }
                ReturnedValueNode::BooleanNot(source) => {
                    if nodes.get(*source)? != &Type::Bool { return None; }
                    Type::Bool
                }
                ReturnedValueNode::BorrowedIndex { source, bounds, range, mutable } => {
                    // This address is tied to the previously evaluated descriptor.
                    // Replacing a reference-bearing place needs an ordering proof.
                    if writes.iter().any(|ty| self.carries_stored_loan(ty))
                        || bounds.iter().any(|bound| nodes.get(*bound) != Some(&Type::Int))
                    {
                        return None;
                    }
                    let source = self.place_reference_head(nodes.get(*source)?, span).ok()?;
                    let (inner, exclusive) = match source {
                        Type::Reference { inner, mutable } | Type::CheckedReference { inner, mutable } => (inner, mutable),
                        _ => return None,
                    };
                    if *mutable && !exclusive { return None; }
                    let element = match *inner {
                        Type::Slice { element } | Type::Array { element, .. } => element,
                        _ => return None,
                    };
                    let place = if *range { Type::Slice { element } } else { *element };
                    Type::reference(*mutable, place)
                }
                ReturnedValueNode::StoredElement { input, fields, index, carrier, take } => {
                    if nodes.get(*index)? != &Type::Int { return None; }
                    let field = self.borrowed_input_field_type(nodes.get(*input)?, *take, fields, span)?;
                    let (owner, [value]) = self.conversion_nominal_head(&field)? else { return None; };
                    if self.declared_runtime_storage_carrier(&owner)? != *carrier { return None; }
                    value.clone()
                }
                ReturnedValueNode::Index { source, index } => {
                    if nodes.get(*index)? != &Type::Int { return None; }
                    let source = self.place_reference_head(nodes.get(*source)?, span).ok()?;
                    let inner = match source {
                        Type::Reference { inner, .. } | Type::CheckedReference { inner, .. } => *inner,
                        _ => return None,
                    };
                    let element = match inner {
                        Type::Slice { element } | Type::Array { element, .. } => *element,
                        _ => return None,
                    };
                    if !self.forwarding_scalar(&element) { return None; }
                    element
                }
                ReturnedValueNode::ScalarRead(source) => {
                    let head = self.place_reference_head(nodes.get(*source)?, span).ok()?;
                    let (Type::Reference { inner, .. } | Type::CheckedReference { inner, .. }) = head else {
                        return None;
                    };
                    if !self.forwarding_scalar(&inner) { return None; }
                    *inner
                }
                ReturnedValueNode::ScalarBinary { op, left, right } => {
                    let left = nodes.get(*left)?;
                    let right = nodes.get(*right)?;
                    if left != right || !self.forwarding_scalar(left) { return None; }
                    match op {
                        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => Type::Bool,
                        BinOp::And | BinOp::Or if *left == Type::Bool => Type::Bool,
                        BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr
                            if *left == Type::Int => Type::Int,
                        BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem
                            if !matches!(left, Type::Bool | Type::Char) => left.clone(),
                        _ => return None,
                    }
                }
                ReturnedValueNode::Compound { op, left, right } => {
                    let left = nodes.get(*left)?;
                    let right = nodes.get(*right)?;
                    if left != right { return None; }
                    match (op, left) {
                        (BinOp::AddAssign | BinOp::SubAssign | BinOp::MulAssign
                            | BinOp::DivAssign | BinOp::RemAssign, Type::Int | Type::Float)
                        | (BinOp::BitAndAssign | BinOp::BitOrAssign | BinOp::BitXorAssign
                            | BinOp::ShlAssign | BinOp::ShrAssign, Type::Int) => left.clone(),
                        // A user operator may execute arbitrary writes. Its
                        // spelling and a scalar result do not prove the body.
                        _ => return None,
                    }
                }

            };
            if expected[index]
                .as_ref()
                .is_some_and(|expected| !self.protocol_checker.read().types_structurally_equal(expected, &ty))
            {
                return None;
            }
            nodes.push(ty);
        }
        Some(ReturnedBodyTypes { nodes, writes, writes_through_borrow })
    }

    /// Validate the selected source-call graph in postorder. Cycles, missing
    /// declarations and exhausted proof resources retain the unknown-write rule.
    /// The operation graph is flat; neither syntax nor call depth grows the stack.
    fn scalar_call_proofs(&mut self, root: &ReturnedValue) -> Option<Map<verum_ast::Span, ScalarCallProof>> {
        enum Work {
            Enter(verum_ast::Span),
            Finish(verum_ast::Span, Shared<ReturnedValue>, ScalarCallProof),
        }
        let mut pending = List::new();
        if root.nodes.len() > MAX_RETURNED_VALUE_STEPS { return None; }
        for node in &root.nodes {
            if let ReturnedValueNode::SelectedCall { span, .. } = node { pending.push(Work::Enter(*span)); }
        }
        let mut proofs = Map::new();
        let mut active = Set::new();
        let mut remaining = MAX_RETURNED_VALUE_STEPS;
        while let Some(work) = pending.pop() {
            remaining = remaining.checked_sub(1)?;
            if pending.len() > remaining { return None; }
            match work {
                Work::Enter(span) => {
                    if proofs.contains_key(&span) { continue; }
                    if !active.insert(span) { return None; }
                    let Type::Function { params, return_type, contexts, .. } =
                        self.type_registry.lookup_call_target(span)?.clone() else { return None; };
                    if contexts.as_ref().is_some_and(|contexts| !contexts.is_empty()) { return None; }
                    let structural = self.type_registry.structural_call_target(span)
                        .map(|(_, receiver)| receiver.clone());
                    let receiver = structural.clone().or_else(|| self.type_registry.declared_receiver(span).cloned());
                    let proof = ScalarCallProof {
                        parameters: params, receiver, result: self.unifier.apply(&return_type),
                        structural: structural.is_some(),
                        writes_through_borrow: false,
                    };
                    if !matches!(proof.result, Type::Unit | Type::Never)
                        && !self.forwarding_scalar(&proof.result)
                        && !self.write_value_has_structural_cleanup(&proof.result, span) { return None; }
                    if proof.parameters.iter().any(|ty| !self.return_value_has_trivial_cleanup(ty)) { return None; }
                    if structural.is_some() {
                        // This receipt is issued only by the structural operation
                        // resolver. A same-shaped callable or property is no receipt.
                        proofs.insert(span, proof);
                        active.remove(&span);
                        continue;
                    }
                    if proof.receiver.is_none() && self.type_registry.explicit_input_target(span).is_none() { return None; }
                    let body = self.type_registry.returned_value(span)?.clone();
                    remaining = remaining.checked_sub(body.nodes.len())?;
                    let calls: List<_> = body.nodes.iter().filter_map(|node| match node {
                        ReturnedValueNode::SelectedCall { span, .. } => Some(*span), _ => None,
                    }).collect();
                    pending.push(Work::Finish(span, body, proof));
                    pending.extend(calls.into_iter().map(Work::Enter));
                }
                Work::Finish(span, body, mut proof) => {
                    let facts = self.returned_body_types_with_calls(
                        &body, &proof.parameters, proof.receiver.as_ref(), Some(&proof.result), span, &proofs,
                    )?;
                    if facts.nodes.iter().any(|ty| !self.return_value_has_trivial_cleanup(ty)
                        && !self.write_value_has_structural_cleanup(ty, span)) { return None; }
                    for write in &facts.writes {
                        if !self.write_value_has_structural_cleanup(write, span) { return None; }
                    }
                    // The caller may pass an interior reborrow to this method.
                    // A direct field write in the callee then changes a referent
                    // of the caller without replacing the caller's reference.
                    proof.writes_through_borrow = facts.writes_through_borrow || !facts.writes.is_empty();
                    proofs.insert(span, proof);
                    active.remove(&span);
                }
            }
        }
        Some(proofs)
    }

    fn scalar_call_result(
        &self, proof: &ScalarCallProof, span: verum_ast::Span, arguments: &[Type], receiver: Option<&Type>,
    ) -> Option<Type> {
        if proof.parameters.len() != arguments.len() || receiver.is_some() != proof.receiver.is_some() { return None; }
        for (actual, declared, receiver_input) in arguments.iter().zip(&proof.parameters)
            .map(|(actual, declared)| (actual, declared, false))
            .chain(receiver.zip(proof.receiver.as_ref()).map(|(actual, declared)| (actual, declared, true)))
        {
            let mut actual = self.place_reference_head(actual, span).ok()?;
            let declared = self.place_reference_head(declared, span).ok()?;
            if proof.structural {
                // Structural receiver selection may cross ordinary reference
                // layers, but never executes a user Deref conversion.
                for _ in 0..64 {
                    if actual == declared { break; }
                    actual = match actual {
                        Type::Reference { inner, .. } | Type::CheckedReference { inner, .. } => *inner,
                        _ => return None,
                    };
                }
            }
            let autoref = match &declared {
                Type::Reference { inner, .. } | Type::CheckedReference { inner, .. }
                | Type::UnsafeReference { inner, .. } => inner.as_ref() == &actual,
                _ => false,
            };
            if actual != declared && !autoref && !is_shared_reborrow(&actual, &declared) {
                // A method proved in its generic owner's module can read fields
                // of that same owner at a concrete instantiation. The call's
                // independent scalar parameters and result stay exactly typed.
                let (Type::Reference { inner: actual, .. }, Type::Reference { mutable: false, inner: generic }) =
                    (&actual, &declared) else { return None; };
                if !receiver_input || proof.structural || proof.writes_through_borrow
                    || !actual.is_monotype() || generic.is_monotype()
                    || !self.forwarding_scalar(&proof.result)
                    || !proof.parameters.iter().all(|parameter| self.forwarding_scalar(parameter))
                    || self.conversion_nominal_head(actual)?.0 != self.conversion_nominal_head(generic)?.0
                { return None; }
                let mut matcher = crate::unify::Unifier::new();
                matcher.unify(generic, actual, span).ok()?;
                if matcher.apply(generic) != **actual { return None; }
            }
        }
        Some(proof.result.clone())
    }

    pub(super) fn has_builtin_cleanup(&self, ty: &Type) -> bool {
        if let Type::Var(var) = ty {
            return self.has_integer_representation_bound(*var);
        }
        let primitive = ty.primitive_name().or_else(|| {
            if !self.has_registered_scalar_storage(ty) { return None; }
            match ty {
                Type::Named { path, .. } => path.as_ident().map(|name| name.name.as_str()),
                Type::Generic { name, .. } => Some(name.as_str()),
                _ => None,
            }
        }).and_then(verum_vbc::TypeId::from_well_known_scalar_name);
        primitive.and_then(verum_vbc::drop_plan::builtin_drop_plan).is_some_and(|plan| matches!(
            plan, verum_vbc::drop_plan::DropPlan::Ignore | verum_vbc::drop_plan::DropPlan::Text
        ))
    }

    /// A closed sum or empty record can retire its components when every case
    /// has a known cleanup operation and the nominal owner has no destructor.
    pub(super) fn write_value_has_structural_cleanup(&mut self, ty: &Type, span: verum_ast::Span) -> bool {
        let mut pending = List::from_iter([self.unifier.apply(ty)]);
        // This is a proof-search budget; exhaustion retains the unknown-write
        // rule, rather than claiming that a deeper type is reference-free.
        let mut remaining = 4096usize;
        while let Some(ty) = pending.pop() {
            let Some(next) = remaining.checked_sub(1) else { return false; };
            remaining = next;
            if self.has_builtin_cleanup(&ty) { continue; }
            match ty {
                Type::Named { .. } | Type::Generic { .. } => {
                    let Some((name, _)) = self.conversion_nominal_head(&ty) else { return false; };
                    let Some(declaration) = self.source_type_registration.completed_declaration(&name)
                        else { return false; };
                    let empty_record = declaration.resource_modifier.is_none()
                        && matches!(&declaration.body, TypeDeclBody::Record(fields) if fields.is_empty());
                    if !empty_record && !matches!(declaration.body, TypeDeclBody::Variant(_)) { return false; }
                    if !self.write_value_has_no_selected_drop(&ty, span) { return false; }
                    if empty_record { continue; }
                    let Ok(Type::Variant(variants)) = self.expand_generic_to_variant(&ty) else { return false; };
                    pending.extend(variants.into_values());
                }
                _ => return false,
            }
            if pending.len() > remaining { return false; }
        }
        true
    }

    pub(super) fn write_value_has_no_selected_drop(&mut self, ty: &Type, span: verum_ast::Span) -> bool {
        use verum_common::well_known_types::WellKnownProtocol;
        if self.load_source_receiver_methods(ty).is_err()
            || self.load_source_operator_implementation(ty, WellKnownProtocol::Drop, span).is_err()
        { return false; }
        let Some(protocol) = self.source_operator_name(WellKnownProtocol::Drop) else { return false; };
        self.protocol_checker.read().find_impl(ty, &Self::text_to_path(&protocol)).is_none()
    }

    pub(super) fn borrowed_input_field_type(
        &self, input: &Type, mutable: bool, fields: &[Text], span: verum_ast::Span,
    ) -> Option<Type> {
        let Type::Reference { mutable: writable, inner } = self.place_reference_head(input, span).ok()? else {
            return None;
        };
        if mutable && !writable { return None; }
        let mut target = *inner;
        for field in fields {
            if self.reference_mode(&target, span).ok()?.is_some() { return None; }
            target = self.unifier.apply(&self.lookup_field_type(&target, field)?);
        }
        Some(target)
    }

    fn closed_call_input_origins(
        &mut self,
        argument: &Expr,
        ty: &Type,
        usage: CallInputUse,
    ) -> Option<List<RecordReceiver>> {
        // Unused owned parameters still execute cleanup; the one whole
        // parameter transferred to the result does not.
        if self.deref_adjustments.contains_key(&argument.span) {
            return None;
        }
        let moves_whole_value = matches!(usage, CallInputUse::Transferred)
            || matches!(usage, CallInputUse::Enclosed) && self.type_contains_affine(ty);
        if !moves_whole_value && !self.return_value_has_trivial_cleanup(ty) {
            if matches!(usage, CallInputUse::Observed) && self.may_supply_call_borrow(ty) {
                return None;
            }
            if !self.footprint_cleanup(ty, argument.span) {
                return None;
            }
        }
        let actual = self
            .observed_operand_type(argument)
            .or_else(|| self.type_registry.lookup_expr(argument.span).cloned())?;
        let actual = self.place_reference_head(&actual, argument.span).ok()?;
        let selected = self.place_reference_head(ty, argument.span).ok()?;
        let autoref = match &selected {
            Type::Reference { inner, .. }
            | Type::CheckedReference { inner, .. }
            | Type::UnsafeReference { inner, .. } => self.protocol_checker.read().types_structurally_equal(inner, &actual),
            _ => false,
        };
        if !self.protocol_checker.read().types_structurally_equal(&actual, &selected) && !autoref && !is_shared_reborrow(&actual, &selected) {
            tracing::trace!(target: "verum_types::ownership", span = ?argument.span,
                ?actual, ?selected, "call input has no declaration-preserving adaptation");
            return None;
        }
        let mut origins = List::new();
        if autoref {
            origins.push(self.call_input_place(argument).map(|place| place.0)
                .or_else(|| self.borrowed_value_temporary(argument))?);
        } else if self
            .reference_mode(&selected, argument.span)
            .ok()?
            .is_some()
        {
            origins.push(self.reference_result_origin(argument)?);
        } else if matches!(usage, CallInputUse::Transferred | CallInputUse::Enclosed) {
            // Transfer preserves payload loans; it does not prove that an
            // owned value is independent of its input storage. This operand
            // was evaluated before subsequent arguments and callee writes.
            self.collect_evaluated_operand_origins(argument, &mut origins);
        }
        Some(origins)
    }

    pub(super) fn return_value_has_trivial_cleanup(&self, ty: &Type) -> bool {
        self.forwarding_scalar(&self.unifier.apply(ty)) || matches!(
            self.unifier.apply(ty),
            Type::Unit
                | Type::Never
                | Type::Bool
                | Type::Int
                | Type::Float
                | Type::Char
                | Type::Interval
                | Type::PathType { .. }
                | Type::Eq { .. }
                | Type::Reference { .. }
                | Type::CheckedReference { .. }
                | Type::UnsafeReference { .. }
                // Retiring a raw address runs no cleanup on its pointee.
                // Writes through it still require a proof of the selected body.
                | Type::Pointer { .. }
                | Type::VolatilePointer { .. }
        ) || matches!(
            self.unifier.apply(ty),
            Type::Named { ref path, ref args }
                if args.is_empty()
                    && path.as_ident().is_some_and(|id| matches!(id.as_str(), "Path" | "Glue"))
        )
    }
}
