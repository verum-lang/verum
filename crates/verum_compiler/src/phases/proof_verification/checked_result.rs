//! Elimination of a checked, signed operation by its actual return constructors.
//! Only a closed projection of a locally defined wrapper can enter this path.
//! The solver sees the precise word operation, with no user axioms, opaque
//! function applications or free symbols standing for a matched payload.

use super::{Context, ProofGoal, ProofSearchEngine, ProofTactic, Refutation, SolverStop};
use verum_ast::decl::{
    FunctionBody, FunctionParamKind, ImplItemKind, MountTreeKind, TheoremDecl, TypeDeclBody,
    VariantData,
};
use verum_ast::expr::ResolvedCallTarget;
use verum_ast::ty::{GenericArg, GenericParamKind};
use verum_ast::{
    BinOp, Expr, ExprKind, FunctionDecl, FunctionParam, ItemKind, LiteralKind, MatchArm, Module,
    PathSegment, Pattern, PatternKind, Type, TypeDecl, TypeKind, VariantPatternData,
};
use verum_common::{List, Maybe, Text};
use verum_smt::solver_diagnostics;
use verum_smt::z3::{
    SatResult,
    ast::{BV, Bool},
};
use verum_vbc::intrinsics::{
    lookup_intrinsic,
    registry::{CodegenStrategy, InlineSequenceId},
    source::operand_name,
};

fn path(expr: &Expr) -> Maybe<&str> {
    let ExprKind::Path(p) = &expr.kind else {
        return None;
    };
    Some(p.as_ident()?.as_str())
}

fn named(ty: &Type) -> Maybe<&str> {
    let TypeKind::Path(p) = &ty.kind else {
        return None;
    };
    Some(p.as_ident()?.as_str())
}

fn binding(pattern: &Pattern) -> Maybe<&str> {
    let PatternKind::Ident {
        name,
        by_ref: false,
        mutable: false,
        subpattern: None,
    } = &pattern.kind
    else {
        return None;
    };
    Some(name.as_str())
}

fn parameter(param: &FunctionParam) -> Maybe<&str> {
    let FunctionParamKind::Regular {
        pattern,
        ty,
        default_value: None,
    } = &param.kind
    else {
        return None;
    };
    if !param.attributes.is_empty() || named(ty)? != "Int64" {
        return None;
    }
    binding(pattern)
}

/// One unary and one nullary constructor, in either order. Both the
/// intrinsic match and the public result match must be exhaustive.
struct Branches<'a> {
    name: &'a str,
    payload: &'a Expr,
    empty: &'a Expr,
}

fn branches<'a>(arms: &'a [MatchArm], owner: &str, some: &str, none: &str) -> Maybe<Branches<'a>> {
    if arms.len() != 2 || some == none {
        return None;
    }
    let (mut payload, mut empty) = (None, None);
    for arm in arms {
        if arm.guard.is_some() || arm.with_clause.is_some() || !arm.attributes.is_empty() {
            return None;
        }
        let PatternKind::Variant { path, data } = &arm.pattern.kind else {
            return None;
        };
        let [PathSegment::Name(ty), PathSegment::Name(ctor)] = path.segments.as_slice() else {
            return None;
        };
        if ty.as_str() != owner {
            return None;
        }
        match data {
            Some(VariantPatternData::Tuple(args)) if ctor.as_str() == some => {
                let [p] = args.as_slice() else { return None };
                payload = Some((binding(p)?, arm.body.as_ref()));
            }
            None if ctor.as_str() == none => empty = Some(arm.body.as_ref()),
            _ => return None,
        }
    }
    let (name, payload) = payload?;
    Some(Branches {
        name,
        payload,
        empty: empty?,
    })
}

/// Use the declaration as authority for both the tag set and the payload
/// type. A constructor spelling alone supplies neither.
fn constructors(ty: &TypeDecl) -> Maybe<(&str, &str, u32)> {
    let [param] = ty.generics.as_slice() else {
        return None;
    };
    let GenericParamKind::Type {
        name,
        bounds,
        default: None,
    } = &param.kind
    else {
        return None;
    };
    let TypeDeclBody::Variant(variants) = &ty.body else {
        return None;
    };
    if !bounds.is_empty()
        || param.is_implicit
        || !ty.value_params.is_empty()
        || !ty.attributes.is_empty()
        || ty.generic_where_clause.is_some()
        || ty.meta_where_clause.is_some()
        || ty.resource_modifier.is_some()
        || variants.len() != 2
    {
        return None;
    }
    let (mut some, mut none) = (None, None);
    for (tag, v) in variants.iter().enumerate() {
        if !v.generic_params.is_empty()
            || v.where_clause.is_some()
            || v.path_endpoints.is_some()
            || !v.attributes.is_empty()
        {
            return None;
        }
        match &v.data {
            Some(VariantData::Tuple(fields)) => {
                let [field] = fields.as_slice() else {
                    return None;
                };
                if named(field)? != name.as_str() {
                    return None;
                }
                some = Some((v.name.as_str(), tag as u32));
            }
            None => none = Some(v.name.as_str()),
            _ => return None,
        }
    }
    let (payload, tag) = some?;
    Some((payload, none?, tag))
}

fn body(function: &FunctionDecl) -> Maybe<&Expr> {
    if !function.generics.is_empty()
        || function.is_meta
        || function.is_async
        || function.is_generator
        || function.is_cofix
        || function.is_unsafe
        || function.is_variadic
        || function.extern_abi.is_some()
        || function.std_attr.is_some()
        || !function.contexts.is_empty()
        || function.throws_clause.is_some()
        || !function.requires.is_empty()
        || !function.ensures.is_empty()
        || function.generic_where_clause.is_some()
        || function.meta_where_clause.is_some()
        || function
            .attributes
            .iter()
            .any(|a| a.name.as_str() != "inline")
    {
        return None;
    }
    match function.body.as_ref()? {
        FunctionBody::Expr(e) => Some(e),
        FunctionBody::Block(b) if b.stmts.is_empty() => b.expr.as_deref(),
        _ => None,
    }
}

/// Check the transfer from Maybe to the wrapper's declared result. The
/// successful arm must return exactly the local binding, without arithmetic
/// or capture of an outer name. Neither arm can run any additional code.
fn projection<'a>(
    module: &'a Module,
    f: &'a FunctionDecl,
    arms: &'a [MatchArm],
) -> Maybe<(&'a Expr, Branches<'a>)> {
    let TypeKind::Generic { base, args } = &f.return_type.as_ref()?.kind else {
        return None;
    };
    let [GenericArg::Type(argument)] = args.as_slice() else {
        return None;
    };
    let owner = named(base)?;
    if named(argument)? != "Int64" || matches!(owner, "Int64" | "Maybe") {
        return None;
    }
    let mut types = module.items.iter().filter_map(|item| match &item.kind {
        ItemKind::Type(t) if t.name.as_str() == owner => Some(t),
        _ => None,
    });
    let (some, none, payload_tag) = constructors(types.next()?)?;
    if types.next().is_some() {
        return None;
    }
    let ExprKind::Match { expr, arms: inner } = &body(f)?.kind else {
        return None;
    };
    let transfer = branches(inner.as_slice(), "Maybe", "Some", "None")?;
    // Lowering honors an existing call resolution before considering a
    // constructor by name. Only the local declaration's tag can carry this
    // payload, even when a selected method has the same spelling.
    if let Some(target) = &transfer.payload.resolved_call_target
        && !matches!(target, ResolvedCallTarget::VariantCtor { tag, parent_type_name: Some(parent) }
            if *tag == payload_tag && parent.as_str() == owner)
    {
        return None;
    }
    let ExprKind::MethodCall {
        receiver,
        method,
        type_args,
        args,
    } = &transfer.payload.kind
    else {
        return None;
    };
    let [arg] = args.as_slice() else { return None };
    let ExprKind::Field {
        expr: receiver_none,
        field,
    } = &transfer.empty.kind
    else {
        return None;
    };
    if path(receiver)? != owner
        || path(receiver_none)? != owner
        || method.as_str() != some
        || field.as_str() != none
        || !type_args.is_empty()
        || path(arg)? != transfer.name
        || transfer.name == owner
    {
        return None;
    }

    // Locals take precedence over imports. Reject ambiguous value and type
    // substitutions, including a method occupying a constructor's name.
    let reserved = [owner, "Int64", "Maybe", f.name.as_str()];
    for item in &module.items {
        if item
            .kind
            .proof_item_name()
            .is_some_and(|id| reserved.contains(&id.as_str()))
        {
            return None;
        }
        match &item.kind {
            ItemKind::Type(t) => {
                // Variant constructors also introduce callable names.
                if matches!(t.name.as_str(), "Int64" | "Maybe")
                    || t.name.as_str() == f.name.as_str()
                    || matches!(&t.body, TypeDeclBody::Variant(variants)
                        if variants.iter().any(|v| v.name.as_str() == f.name.as_str()))
                {
                    return None;
                }
            }
            ItemKind::Function(g) if [owner, "Int64", "Maybe"].contains(&g.name.as_str()) => {
                return None;
            }
            ItemKind::Module(m) if reserved.contains(&m.name.as_str()) => return None,
            ItemKind::Protocol(p) if reserved.contains(&p.name.as_str()) => return None,
            ItemKind::Predicate(p) if reserved.contains(&p.name.as_str()) => return None,
            ItemKind::ExternBlock(b)
                if b.functions
                    .iter()
                    .any(|g| reserved.contains(&g.name.as_str())) =>
            {
                return None;
            }
            ItemKind::Const(c) if reserved.contains(&c.name.as_str()) => return None,
            ItemKind::Static(s) if reserved.contains(&s.name.as_str()) => return None,
            ItemKind::Impl(i)
                if i.items.iter().any(|member| match &member.kind {
                    ImplItemKind::Function(m) => m.name.as_str() == some,
                    ImplItemKind::Const { name, .. } => name.as_str() == none,
                    _ => false,
                }) =>
            {
                return None;
            }
            ItemKind::Mount(m) => {
                // The compiler inserts the ambient prelude into ordinary
                // modules after parsing. Local declarations take precedence.
                // Never generalize that rule to a user glob or an alias.
                if verum_ast::prelude::is_injected_prelude_mount(item, module.file_id) {
                    continue;
                }
                let leaf = |tree: &verum_ast::MountTree| {
                    let MountTreeKind::Path(p) = &tree.kind else {
                        return None;
                    };
                    let PathSegment::Name(last) = p.segments.last()? else {
                        return None;
                    };
                    (!reserved.contains(&tree.alias.as_ref().unwrap_or(last).as_str()))
                        .then_some(())
                };
                if m.alias
                    .as_ref()
                    .is_some_and(|a| reserved.contains(&a.as_str()))
                {
                    return None;
                }
                match &m.tree.kind {
                    MountTreeKind::Nested { trees, .. } => trees.iter().try_for_each(leaf)?,
                    _ => leaf(&m.tree)?,
                }
            }
            _ => {}
        }
    }
    Some((expr, branches(arms, owner, some, none)?))
}

type Scope<'a> = List<(&'a str, BV)>;

fn word(expr: &Expr, scope: &Scope<'_>) -> Maybe<BV> {
    let n = match &expr.kind {
        ExprKind::Literal(literal) => {
            let LiteralKind::Int(n) = &literal.kind else {
                return None;
            };
            if n.suffix.is_some() {
                return None;
            }
            i64::try_from(n.value).ok()?
        }
        ExprKind::Field { expr, field } if path(expr)? == "Int64" => match field.as_str() {
            "MIN" => i64::MIN,
            "MAX" => i64::MAX,
            _ => return None,
        },
        ExprKind::Path(p) => {
            let id = p.as_ident()?.as_str();
            return scope
                .iter()
                .rev()
                .find(|(name, _)| *name == id)
                .map(|(_, v)| v.clone());
        }
        _ => return None,
    };
    Some(BV::from_i64(n, i64::BITS))
}

fn predicate(expr: &Expr, scope: &Scope<'_>) -> Maybe<Bool> {
    match &expr.kind {
        ExprKind::Literal(lit) => match lit.kind {
            LiteralKind::Bool(b) => Some(Bool::from_bool(b)),
            _ => None,
        },
        ExprKind::Binary { op, left, right } => {
            let eq = word(left, scope)?.eq(word(right, scope)?);
            match op {
                BinOp::Eq => Some(eq),
                BinOp::Ne => Some(eq.not()),
                _ => None,
            }
        }
        _ => None,
    }
}

fn encode<'a>(theorem: &'a TheoremDecl, module: &'a Module) -> Maybe<(Bool, Scope<'a>)> {
    let ExprKind::Match { expr, arms } = &theorem.proposition.kind else {
        return None;
    };
    let ExprKind::Call {
        func,
        type_args,
        args,
    } = &expr.kind
    else {
        return None;
    };
    if !type_args.is_empty()
        || args.len() != 2
        || theorem.params.len() > 2
        || !theorem.generics.is_empty()
        || theorem.return_type.is_some()
        || theorem.generic_where_clause.is_some()
        || theorem.meta_where_clause.is_some()
        || !theorem.requires.is_empty()
    {
        return None;
    }
    let name = path(func)?;
    let mut functions = module.items.iter().filter_map(|item| match &item.kind {
        ItemKind::Function(f) if f.name.as_str() == name => Some(f),
        _ => None,
    });
    let f = functions.next()?;
    if functions.next().is_some() || f.params.len() != args.len() {
        return None;
    }
    let (operation, result) = projection(module, f, arms)?;
    let ExprKind::MetaFunction {
        name: intrinsic,
        args: operands,
        parenthesized: true,
    } = &operation.kind
    else {
        return None;
    };
    let [selector, left, right] = operands.as_slice() else {
        return None;
    };
    if intrinsic.as_str() != "intrinsic" {
        return None;
    }
    let info = lookup_intrinsic(&operand_name("intrinsic", selector)?)?;
    let CodegenStrategy::InlineSequence(op) = info.intrinsic.strategy else {
        return None;
    };
    let mut scope = Scope::new();
    let owner = match &f.return_type.as_ref()?.kind {
        TypeKind::Generic { base, .. } => named(base)?,
        _ => return None,
    };
    let shadows = |id: &str| [owner, "Int64", "Maybe", name].contains(&id);
    for p in &theorem.params {
        let id = parameter(p)?;
        if shadows(id) || scope.iter().any(|(n, _)| *n == id) {
            return None;
        }
        scope.push((id, BV::fresh_const(id, i64::BITS)));
    }
    let mut locals = Scope::new();
    for (p, expr) in f.params.iter().zip(args.iter()) {
        let id = parameter(p)?;
        if shadows(id) || locals.iter().any(|(n, _)| *n == id) {
            return None;
        }
        locals.push((id, word(expr, &scope)?));
    }
    // Two signed 64-bit operands fit exactly after widening to 128 bits,
    // including MIN * MIN. The truncation is observable only on success.
    let a = word(left, &locals)?.sign_ext(i64::BITS);
    let b = word(right, &locals)?.sign_ext(i64::BITS);
    let exact = match (info.intrinsic.name, op) {
        ("checked_add_i64", InlineSequenceId::CheckedAdd) => a.bvadd(&b),
        ("checked_sub_i64", InlineSequenceId::CheckedSub) => a.bvsub(&b),
        ("checked_mul_i64", InlineSequenceId::CheckedMul) => a.bvmul(&b),
        _ => return None,
    };
    let payload = exact.extract(i64::BITS - 1, 0);
    let fits = payload.sign_ext(i64::BITS).eq(&exact);
    let overflow = predicate(result.empty, &scope)?;
    if shadows(result.name) {
        return None;
    }
    scope.push((result.name, payload));
    let success = predicate(result.payload, &scope)?;
    scope.pop();
    Some((fits.ite(&success, &overflow), scope))
}

/// No projection means the standard tactic still owns this goal. Once
/// encoded, a model, timeout or unknown result is a terminal failure.
pub(super) fn discharge(
    engine: &ProofSearchEngine,
    ctx: &Context,
    tactic: &ProofTactic,
    goal: &ProofGoal,
    theorem: &TheoremDecl,
    module: &Module,
) -> Maybe<Result<(), Refutation>> {
    let timeout = match tactic {
        ProofTactic::Auto => None,
        ProofTactic::Smt {
            solver: None,
            timeout_ms,
        } => *timeout_ms,
        _ => return None,
    };
    if !goal.hypotheses.is_empty() || !matches!(goal.goal.kind, ExprKind::Match { .. }) {
        return None;
    }
    let (formula, inputs) = encode(theorem, module)?;
    if &goal.goal != theorem.proposition.as_ref() {
        return None;
    }
    // With a single ensures clause the parser clones that clause into
    // proposition. An explicit `: P` instead retains any separate clauses
    // alongside P. Proving just the match cannot discharge those clauses.
    if !theorem.ensures.is_empty()
        && !matches!(theorem.ensures.as_slice(), [only] if only == theorem.proposition.as_ref())
    {
        return Some(Err(Refutation::Inconclusive(
            "checked result verification requires a single conclusion. Separate ensures clauses remain unproved"
                .into(),
        )));
    }
    let context = match engine.tactic_context(ctx.config().clone(), timeout) {
        Ok(ctx) => ctx,
        Err(stop) => return Some(Err(Refutation::Stopped(stop))),
    };
    let solver = match context.solver() {
        Ok(solver) => solver,
        Err(error) => {
            return Some(Err(Refutation::Stopped(SolverStop::Unknown(
                format!("Z3 parameters: {error}").into(),
            ))));
        }
    };
    solver.assert(formula.not());
    if solver_diagnostics::dump_smt_dir().is_some() || solver_diagnostics::protocol_enabled() {
        let query = solver.to_smt2();
        solver_diagnostics::dump_smt_query("checked-result", &query);
        solver_diagnostics::log_send(&query);
    }
    // The tactic-local solver owns the reduced budget. The caller's context
    // owns statistics for this verification session.
    let verdict = ctx.check_theory(&solver, verum_smt::routing_stats::TheoryClass::BitVectors);
    solver_diagnostics::log_recv(match verdict {
        SatResult::Unsat => "unsat",
        SatResult::Sat => "sat",
        SatResult::Unknown => "unknown",
    });
    Some(match verdict {
        SatResult::Unsat => Ok(()),
        SatResult::Unknown => Err(Refutation::Stopped(SolverStop::from_z3(
            solver.get_reason_unknown().as_deref(),
        ))),
        SatResult::Sat => {
            let model = solver.get_model();
            let values: List<Text> = inputs
                .iter()
                .filter_map(|(name, word)| {
                    let value = model.as_ref()?.eval(word, true)?.as_u64()? as i64;
                    Some(format!("{name} = {value}").into())
                })
                .collect();
            let mut reason = Text::from("counterexample in checked signed 64-bit arithmetic");
            if !values.is_empty() {
                let inputs = values
                    .iter()
                    .map(Text::as_str)
                    .collect::<List<_>>()
                    .join(", ");
                reason.push_str(&format!(" ({inputs})"));
            }
            Err(Refutation::Counterexample(reason))
        }
    })
}
