//! Verification Command with Cost Reporting
//!
//! P0 Feature for v1.0: Show verification costs and suggest optimizations
//!
//! # Example Output
//!
//! ```text
//! $ verum verify app.vr --show-costs
//!
//! Verification Report:
//!  ✓ algorithm(): Proved in 1.2s (Z3)
//!  ⚠ complex_fn(): Timeout after 30s, obligation still open
//!  ✗ invalid_fn(): Counterexample found: n = 0
//!
//! Suggestions:
//!  - Split the proof for complex_fn into smaller obligations
//!  - Add precondition n > 0 to invalid_fn
//! ```

use anyhow::{Context as AnyhowContext, Result};
use colored::Colorize;
use serde::{Deserialize, Serialize};
use std::io::Write;
use std::time::{Duration, Instant};
use tracing::{debug, info, warn};
use verum_ast::decl::TheoremDecl;
use verum_ast::{Expr, FunctionDecl, FunctionParamKind, ItemKind, Module, Type, TypeKind};
use verum_common::span::Span;
use verum_smt::{
    Context as SmtContext, ContextConfig, Translator, VerificationError,
    proof_search::{ProofSearchEngine, SolverStop},
    verification_cache::{
        CacheConfig, DistributedCacheConfig as VerifyDistributedCacheConfig,
        TrustLevel as VerifyTrustLevel, VerificationCache,
    },
};

use verum_common::{List, Map, Maybe, Text, ToText};

use crate::phases::proof_verification::{ProofEvidence, ProofFailureKind, ProofVerificationResult};
use crate::pipeline::CompilationPipeline;
use crate::session::Session;
use crate::verification_profiler::{FileLocation, VerificationProfiler};

mod source_values;
mod witness;
use source_values::SourceValues;

/// Parse a `distributed_cache_trust` string into the underlying
/// `TrustLevel`. Recognised values: `"all"`, `"signatures"` (default
/// when `None`), `"signatures_and_expiry"` (case- and whitespace-
/// tolerant). Unknown / mistyped values fall back to `Signatures`
/// with a warning so a typo can't silently downgrade trust to `All`.
fn parse_trust_level(raw: Option<&str>) -> VerifyTrustLevel {
    match raw.map(|s| s.trim().to_ascii_lowercase()).as_deref() {
        None | Some("") | Some("signatures") => VerifyTrustLevel::Signatures,
        Some("all") => VerifyTrustLevel::All,
        Some("signatures_and_expiry") => VerifyTrustLevel::SignaturesAndExpiry,
        Some(other) => {
            warn!(
                "unknown distributed_cache_trust value '{}' — defaulting to \
                 'signatures' (the safe baseline). Accepted values: \
                 'all', 'signatures', 'signatures_and_expiry'.",
                other
            );
            VerifyTrustLevel::Signatures
        }
    }
}

/// Verification command handler
pub struct VerifyCommand<'s> {
    session: &'s mut Session,
    cache: VerificationCache,
    budget_tracker: BudgetTracker,
    profiler: Option<VerificationProfiler>,
    // Only SAT calls made directly for requires / ensures.
    contract_queries: std::cell::Cell<(usize, Duration)>,
    body_queries: std::cell::Cell<(usize, Duration)>,
    /// Scratch-pad for per-obligation timings accumulated during a
    /// single `verify_function` call. Drained by `verify_module`
    /// after each call into `VerificationReport::
    /// add_obligation_timings`. Interior mutability so
    /// `verify_preconditions` / `verify_postconditions` (which take
    /// `&self`) can push into it without threading an extra `&mut`
    /// argument through every helper.
    obligation_scratch: std::cell::RefCell<List<(Text, Duration)>>,
}

/// The SMT sort a declared type carries, and `Int` for everything else.
///
/// ONE rule, consulted by a function's SIGNATURE and by a theorem's
/// PARAMETERS. Two copies of it is how a signature and its own argument
/// came to disagree: one side spelled `Verum!AuthorityRole` and the
/// other kept the `Int` default, so the application was refused and the
/// claim could not be stated at all (T0902, T0904).
///
/// "Everything else" is the load-bearing half. `type_to_sort` answers
/// `Verum!Generic` for `List<Authority>` — a SHAPE TAG rather than a
/// type name, and one every generic shares, so two unrelated generics
/// would become the same opaque sort. `Int` is the honest answer for a
/// type nothing here knows the shape of, and it is what the goal side
/// gives such a value, so the two agree.
///
/// A DECLARED SHAPE is a record layout or a variant's constructor list
/// — the two things this command actually learns about a named type.
/// The locals a loop in `stmts` assigns, and whether each is a MONOTONE
/// counter — every assignment to it inside the loop being
/// `v = v + <non-negative literal>`.
///
/// A `for` over a collection has no trip count to unroll and no havoc
/// that helps: after havoc the counter is arbitrary, so `Int{it >= 0}`
/// on a function that counts is unprovable. But a counter that starts
/// non-negative and only grows is still bounded below by where it
/// started, and that ONE fact is what the refinement needs.
///
/// Deliberately narrow. Anything else assigned in a loop — a different
/// shape, a subtraction, a field — answers `false`, and the caller then
/// leaves `result` free rather than guessing. The alternative is the
/// defect this whole area was fixed for: asserting a local's PRE-LOOP
/// value and binding `result` to a tail that reads its post-loop one.
fn loop_assigned_locals(
    stmts: &[verum_ast::stmt::Stmt],
) -> std::collections::HashMap<String, bool> {
    use verum_ast::ExprKind;
    use verum_ast::stmt::StmtKind;
    let mut out: std::collections::HashMap<String, bool> = std::collections::HashMap::new();
    for stmt in stmts {
        if let StmtKind::Expr { expr, .. } = &stmt.kind {
            let body = match &expr.kind {
                ExprKind::While { body, .. } => Some(body),
                ExprKind::For { body, .. } => Some(body),
                ExprKind::ForAwait { body, .. } => Some(body),
                _ => None,
            };
            if let Some(block) = body {
                collect_loop_assignments(&block.stmts, &mut out);
            }
        }
    }
    out
}

fn collect_loop_assignments(
    stmts: &[verum_ast::stmt::Stmt],
    out: &mut std::collections::HashMap<String, bool>,
) {
    use verum_ast::ExprKind;
    use verum_ast::expr::BinOp;
    use verum_ast::stmt::StmtKind;
    for stmt in stmts {
        let StmtKind::Expr { expr, .. } = &stmt.kind else {
            continue;
        };
        // Nested loops count too — the same variable may be touched at
        // any depth, and missing one would let a wrong fact through.
        match &expr.kind {
            ExprKind::While { body, .. }
            | ExprKind::For { body, .. }
            | ExprKind::ForAwait { body, .. } => {
                collect_loop_assignments(&body.stmts, out);
                continue;
            }
            _ => {}
        }
        let ExprKind::Binary { op, left, right } = &expr.kind else {
            continue;
        };
        if !op.is_assignment() {
            continue;
        }
        let ExprKind::Path(path) = &left.kind else {
            continue;
        };
        let Some(ident) = path.as_ident() else {
            continue;
        };
        let name = ident.name.as_str().to_string();
        let monotone = matches!(op, BinOp::Assign) && is_self_plus_nonneg(right, &name);
        let entry = out.entry(name).or_insert(true);
        *entry = *entry && monotone;
    }
}

/// Collect every local identifier that is assigned anywhere in `stmts` (at any
/// nesting depth), taken by `&mut`, or shadowed by a duplicate `let` / parameter
/// name. Variables NOT in this set are guaranteed immutable after their single
/// top-level `let` initialization across every return path of the block.
fn all_mutated_or_shadowed_locals(
    params: &[verum_ast::decl::FunctionParam],
    stmts: &[verum_ast::stmt::Stmt],
) -> std::collections::HashSet<String> {
    use verum_ast::ExprKind;
    use verum_ast::decl::FunctionParamKind;
    use verum_ast::expr::{ConditionKind, UnOp};
    use verum_ast::pattern::PatternKind;
    use verum_ast::stmt::StmtKind;

    fn root_ident(expr: &Expr) -> Option<String> {
        let mut cur = expr;
        loop {
            match &cur.kind {
                ExprKind::Path(p) => return p.as_ident().map(|id| id.as_str().to_string()),
                ExprKind::Field { expr: inner, .. }
                | ExprKind::Index { expr: inner, .. }
                | ExprKind::TupleIndex { expr: inner, .. }
                | ExprKind::Paren(inner) => cur = inner,
                _ => return None,
            }
        }
    }

    fn walk_expr(
        expr: &Expr,
        declared: &mut std::collections::HashSet<String>,
        mutated: &mut std::collections::HashSet<String>,
        depth: usize,
    ) {
        if depth >= 32 {
            return;
        }
        match &expr.kind {
            ExprKind::Closure { .. } | ExprKind::Async(_) => {}
            ExprKind::Binary { op, left, right } => {
                if op.is_assignment()
                    && let Some(id) = root_ident(left)
                {
                    mutated.insert(id);
                }
                walk_expr(left, declared, mutated, depth + 1);
                walk_expr(right, declared, mutated, depth + 1);
            }
            ExprKind::Unary { op, expr: inner } => {
                if matches!(op, UnOp::RefMut)
                    && let Some(id) = root_ident(inner)
                {
                    mutated.insert(id);
                }
                walk_expr(inner, declared, mutated, depth + 1);
            }
            ExprKind::Paren(inner)
            | ExprKind::Field { expr: inner, .. }
            | ExprKind::TupleIndex { expr: inner, .. }
            | ExprKind::Cast { expr: inner, .. }
            | ExprKind::Try(inner)
            | ExprKind::Await(inner) => walk_expr(inner, declared, mutated, depth + 1),
            ExprKind::Return(verum_common::Maybe::Some(inner)) => {
                walk_expr(inner, declared, mutated, depth + 1);
            }
            ExprKind::Index { expr: base, index } => {
                walk_expr(base, declared, mutated, depth + 1);
                walk_expr(index, declared, mutated, depth + 1);
            }
            ExprKind::Call { func, args, .. } => {
                walk_expr(func, declared, mutated, depth + 1);
                for a in args.iter() {
                    walk_expr(a, declared, mutated, depth + 1);
                }
            }
            ExprKind::MethodCall { receiver, args, .. } => {
                walk_expr(receiver, declared, mutated, depth + 1);
                for a in args.iter() {
                    walk_expr(a, declared, mutated, depth + 1);
                }
            }
            ExprKind::Tuple(elems) => {
                for el in elems.iter() {
                    walk_expr(el, declared, mutated, depth + 1);
                }
            }
            ExprKind::Record { fields, .. } => {
                for f in fields.iter() {
                    if let verum_common::Maybe::Some(v) = &f.value {
                        walk_expr(v, declared, mutated, depth + 1);
                    }
                }
            }
            ExprKind::Block(blk) => walk_block(blk, declared, mutated, depth + 1),
            ExprKind::If {
                condition,
                then_branch,
                else_branch,
            } => {
                for c in &condition.conditions {
                    if let ConditionKind::Expr(ce) = c {
                        walk_expr(ce, declared, mutated, depth + 1);
                    }
                }
                walk_block(then_branch, declared, mutated, depth + 1);
                if let verum_common::Maybe::Some(eb) = else_branch {
                    walk_expr(eb, declared, mutated, depth + 1);
                }
            }
            ExprKind::While {
                condition, body, ..
            } => {
                walk_expr(condition, declared, mutated, depth + 1);
                walk_block(body, declared, mutated, depth + 1);
            }
            ExprKind::For { iter, body, .. } => {
                walk_expr(iter, declared, mutated, depth + 1);
                walk_block(body, declared, mutated, depth + 1);
            }
            ExprKind::ForAwait {
                async_iterable,
                body,
                ..
            } => {
                walk_expr(async_iterable, declared, mutated, depth + 1);
                walk_block(body, declared, mutated, depth + 1);
            }
            ExprKind::Loop { body, .. } => walk_block(body, declared, mutated, depth + 1),
            ExprKind::Match { expr: scrut, arms } => {
                walk_expr(scrut, declared, mutated, depth + 1);
                for arm in arms.iter() {
                    if let verum_common::Maybe::Some(g) = &arm.guard {
                        walk_expr(g, declared, mutated, depth + 1);
                    }
                    walk_expr(&arm.body, declared, mutated, depth + 1);
                }
            }
            _ => {}
        }
    }

    fn walk_block(
        blk: &verum_ast::expr::Block,
        declared: &mut std::collections::HashSet<String>,
        mutated: &mut std::collections::HashSet<String>,
        depth: usize,
    ) {
        if depth >= 32 {
            return;
        }
        for s in &blk.stmts {
            match &s.kind {
                StmtKind::Let { pattern, value, .. } => {
                    if let verum_common::Maybe::Some(v) = value {
                        walk_expr(v, declared, mutated, depth + 1);
                    }
                    if let PatternKind::Ident { name, .. } = &pattern.kind
                        && !declared.insert(name.as_str().to_string())
                    {
                        mutated.insert(name.as_str().to_string());
                    }
                }
                StmtKind::Expr { expr, .. } => walk_expr(expr, declared, mutated, depth + 1),
                _ => {}
            }
        }
        if let verum_common::Maybe::Some(te) = &blk.expr {
            walk_expr(te, declared, mutated, depth + 1);
        }
    }

    let mut declared: std::collections::HashSet<String> = std::collections::HashSet::new();
    let mut mutated: std::collections::HashSet<String> = std::collections::HashSet::new();
    for p in params {
        if let FunctionParamKind::Regular { pattern, .. } = &p.kind
            && let PatternKind::Ident { name, .. } = &pattern.kind
        {
            declared.insert(name.as_str().to_string());
        }
    }
    for s in stmts {
        match &s.kind {
            StmtKind::Let { pattern, value, .. } => {
                if let verum_common::Maybe::Some(v) = value {
                    walk_expr(v, &mut declared, &mut mutated, 0);
                }
                if let PatternKind::Ident { name, .. } = &pattern.kind
                    && !declared.insert(name.as_str().to_string())
                {
                    mutated.insert(name.as_str().to_string());
                }
            }
            StmtKind::Expr { expr, .. } => walk_expr(expr, &mut declared, &mut mutated, 0),
            _ => {}
        }
    }
    mutated
}

fn expr_references_any(expr: &Expr, names: &std::collections::HashSet<String>, depth: usize) -> bool {
    use verum_ast::ExprKind;
    if names.is_empty() {
        return false;
    }
    if depth >= 24 {
        return true;
    }
    match &expr.kind {
        ExprKind::Path(p) => p.as_ident().is_some_and(|id| names.contains(id.as_str())),
        ExprKind::Paren(inner)
        | ExprKind::Unary { expr: inner, .. }
        | ExprKind::Field { expr: inner, .. }
        | ExprKind::TupleIndex { expr: inner, .. }
        | ExprKind::Cast { expr: inner, .. } => expr_references_any(inner, names, depth + 1),
        ExprKind::Binary { left, right, .. } => {
            expr_references_any(left, names, depth + 1)
                || expr_references_any(right, names, depth + 1)
        }
        ExprKind::Index { expr: base, index } => {
            expr_references_any(base, names, depth + 1)
                || expr_references_any(index, names, depth + 1)
        }
        ExprKind::Call { func, args, .. } => {
            expr_references_any(func, names, depth + 1)
                || args.iter().any(|a| expr_references_any(a, names, depth + 1))
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            expr_references_any(receiver, names, depth + 1)
                || args.iter().any(|a| expr_references_any(a, names, depth + 1))
        }
        ExprKind::Tuple(elems) => elems.iter().any(|e| expr_references_any(e, names, depth + 1)),
        ExprKind::Literal(_) => false,
        _ => true,
    }
}

/// Collect EVERY return expression reachable in `stmts` together with the final
/// tail expression `tail`. Returns `None` if any bare `return;` or nested return
/// inside a return value is encountered.
fn collect_block_return_sites<'a>(
    stmts: &'a [verum_ast::stmt::Stmt],
    tail: &'a Expr,
) -> Option<Vec<&'a Expr>> {
    use verum_ast::ExprKind;
    use verum_ast::expr::ConditionKind;
    use verum_ast::stmt::StmtKind;

    fn has_return(expr: &Expr, depth: usize) -> bool {
        if depth >= 24 {
            return true;
        }
        match &expr.kind {
            ExprKind::Closure { .. } | ExprKind::Async(_) => false,
            ExprKind::Return(_) => true,
            ExprKind::Paren(inner)
            | ExprKind::Unary { expr: inner, .. }
            | ExprKind::Field { expr: inner, .. }
            | ExprKind::TupleIndex { expr: inner, .. }
            | ExprKind::Cast { expr: inner, .. }
            | ExprKind::Try(inner)
            | ExprKind::Await(inner) => has_return(inner, depth + 1),
            ExprKind::Binary { left, right, .. } => {
                has_return(left, depth + 1) || has_return(right, depth + 1)
            }
            ExprKind::Index { expr: base, index } => {
                has_return(base, depth + 1) || has_return(index, depth + 1)
            }
            ExprKind::Call { func, args, .. } => {
                has_return(func, depth + 1) || args.iter().any(|a| has_return(a, depth + 1))
            }
            ExprKind::MethodCall { receiver, args, .. } => {
                has_return(receiver, depth + 1) || args.iter().any(|a| has_return(a, depth + 1))
            }
            ExprKind::Tuple(elems) => elems.iter().any(|e| has_return(e, depth + 1)),
            ExprKind::Record { fields, .. } => fields.iter().any(|f| {
                matches!(&f.value, verum_common::Maybe::Some(v) if has_return(v, depth + 1))
            }),
            ExprKind::Block(blk) => {
                blk.stmts.iter().any(|s| match &s.kind {
                    StmtKind::Let {
                        value: verum_common::Maybe::Some(v),
                        ..
                    } => has_return(v, depth + 1),
                    StmtKind::Expr { expr, .. } => has_return(expr, depth + 1),
                    _ => false,
                }) || matches!(&blk.expr, verum_common::Maybe::Some(te) if has_return(te, depth + 1))
            }
            ExprKind::If {
                condition,
                then_branch,
                else_branch,
            } => {
                condition
                    .conditions
                    .iter()
                    .any(|c| matches!(c, ConditionKind::Expr(e) if has_return(e, depth + 1)))
                    || then_branch.stmts.iter().any(|s| match &s.kind {
                        StmtKind::Let {
                            value: verum_common::Maybe::Some(v),
                            ..
                        } => has_return(v, depth + 1),
                        StmtKind::Expr { expr, .. } => has_return(expr, depth + 1),
                        _ => false,
                    })
                    || matches!(&then_branch.expr, verum_common::Maybe::Some(te) if has_return(te, depth + 1))
                    || matches!(else_branch, verum_common::Maybe::Some(eb) if has_return(eb, depth + 1))
            }
            ExprKind::While { .. }
            | ExprKind::For { .. }
            | ExprKind::ForAwait { .. }
            | ExprKind::Loop { .. }
            | ExprKind::Match { .. } => true,
            _ => false,
        }
    }

    fn walk_expr<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>, depth: usize) -> Option<()> {
        if depth >= 32 {
            return None;
        }
        match &expr.kind {
            ExprKind::Closure { .. } | ExprKind::Async(_) => Some(()),
            ExprKind::Return(verum_common::Maybe::Some(inner)) => {
                if has_return(inner, 0) {
                    return None;
                }
                out.push(inner);
                Some(())
            }
            ExprKind::Return(verum_common::Maybe::None) => None,
            ExprKind::Block(blk) => walk_block(blk, out, depth + 1),
            ExprKind::If {
                condition,
                then_branch,
                else_branch,
            } => {
                for c in &condition.conditions {
                    if let ConditionKind::Expr(ce) = c {
                        walk_expr(ce, out, depth + 1)?;
                    }
                }
                walk_block(then_branch, out, depth + 1)?;
                if let verum_common::Maybe::Some(eb) = else_branch {
                    walk_expr(eb, out, depth + 1)?;
                }
                Some(())
            }
            ExprKind::While {
                condition, body, ..
            } => {
                walk_expr(condition, out, depth + 1)?;
                walk_block(body, out, depth + 1)
            }
            ExprKind::For { iter, body, .. } => {
                walk_expr(iter, out, depth + 1)?;
                walk_block(body, out, depth + 1)
            }
            ExprKind::ForAwait {
                async_iterable,
                body,
                ..
            } => {
                walk_expr(async_iterable, out, depth + 1)?;
                walk_block(body, out, depth + 1)
            }
            ExprKind::Loop { body, .. } => walk_block(body, out, depth + 1),
            ExprKind::Match { expr: scrut, arms } => {
                walk_expr(scrut, out, depth + 1)?;
                for arm in arms.iter() {
                    if let verum_common::Maybe::Some(g) = &arm.guard {
                        walk_expr(g, out, depth + 1)?;
                    }
                    walk_expr(&arm.body, out, depth + 1)?;
                }
                Some(())
            }
            ExprKind::Binary { left, right, .. } => {
                walk_expr(left, out, depth + 1)?;
                walk_expr(right, out, depth + 1)
            }
            ExprKind::Unary { expr: inner, .. }
            | ExprKind::Paren(inner)
            | ExprKind::Field { expr: inner, .. }
            | ExprKind::TupleIndex { expr: inner, .. }
            | ExprKind::Cast { expr: inner, .. }
            | ExprKind::Try(inner)
            | ExprKind::Await(inner) => walk_expr(inner, out, depth + 1),
            ExprKind::Index { expr: base, index } => {
                walk_expr(base, out, depth + 1)?;
                walk_expr(index, out, depth + 1)
            }
            ExprKind::Call { func, args, .. } => {
                walk_expr(func, out, depth + 1)?;
                for a in args.iter() {
                    walk_expr(a, out, depth + 1)?;
                }
                Some(())
            }
            ExprKind::MethodCall { receiver, args, .. } => {
                walk_expr(receiver, out, depth + 1)?;
                for a in args.iter() {
                    walk_expr(a, out, depth + 1)?;
                }
                Some(())
            }
            ExprKind::Tuple(elems) => {
                for el in elems.iter() {
                    walk_expr(el, out, depth + 1)?;
                }
                Some(())
            }
            ExprKind::Record { fields, .. } => {
                for f in fields.iter() {
                    if let verum_common::Maybe::Some(v) = &f.value {
                        walk_expr(v, out, depth + 1)?;
                    }
                }
                Some(())
            }
            _ => Some(()),
        }
    }

    fn walk_block<'a>(
        blk: &'a verum_ast::expr::Block,
        out: &mut Vec<&'a Expr>,
        depth: usize,
    ) -> Option<()> {
        if depth >= 32 {
            return None;
        }
        for s in &blk.stmts {
            match &s.kind {
                StmtKind::Let {
                    value: verum_common::Maybe::Some(v),
                    ..
                } => walk_expr(v, out, depth + 1)?,
                StmtKind::Expr { expr, .. } => walk_expr(expr, out, depth + 1)?,
                _ => {}
            }
        }
        if let verum_common::Maybe::Some(te) = &blk.expr {
            walk_expr(te, out, depth + 1)?;
        }
        Some(())
    }

    let mut sites = Vec::new();
    for s in stmts {
        match &s.kind {
            StmtKind::Let {
                value: verum_common::Maybe::Some(v),
                ..
            } => walk_expr(v, &mut sites, 0)?,
            StmtKind::Expr { expr, .. } => walk_expr(expr, &mut sites, 0)?,
            _ => {}
        }
    }
    if has_return(tail, 0) {
        return None;
    }
    sites.push(tail);
    Some(sites)
}

/// `v + c` with `c` a non-negative integer literal or `expr & nonneg_lit`
/// (whose two's-complement result is always non-negative), read as "v grows".
fn is_self_plus_nonneg(e: &Expr, name: &str) -> bool {
    use verum_ast::ExprKind;
    use verum_ast::expr::BinOp;
    use verum_ast::literal::LiteralKind;
    fn is_nonneg_int_lit(expr: &Expr) -> bool {
        let mut cur = expr;
        while let ExprKind::Paren(inner) = &cur.kind {
            cur = inner;
        }
        matches!(&cur.kind, ExprKind::Literal(l) if matches!(&l.kind, LiteralKind::Int(i) if i.value >= 0))
    }
    fn is_nonneg_term(expr: &Expr) -> bool {
        let mut cur = expr;
        while let ExprKind::Paren(inner) = &cur.kind {
            cur = inner;
        }
        if is_nonneg_int_lit(cur) {
            return true;
        }
        if let ExprKind::Binary {
            op: BinOp::BitAnd,
            left,
            right,
        } = &cur.kind
        {
            return is_nonneg_int_lit(left) || is_nonneg_int_lit(right);
        }
        false
    }
    let ExprKind::Binary {
        op: BinOp::Add,
        left,
        right,
    } = &e.kind
    else {
        return false;
    };
    let reads_self = matches!(&left.kind, ExprKind::Path(p)
        if p.as_ident().is_some_and(|i| i.name.as_str() == name));
    if !reads_self {
        return false;
    }
    is_nonneg_term(right)
}

/// Whether `body` returns a record literal (directly, after a block of `let`s,
/// or across `if`/`else` branches). Used so record inline-field refinements are
/// checked at record-construction returns without imposing unprovable opaque
/// field obligations on functions that forward an already-typed record value.
fn body_constructs_record_literal(body: &verum_common::Maybe<verum_ast::decl::FunctionBody>) -> bool {
    use verum_ast::ExprKind;
    use verum_ast::decl::FunctionBody;
    use verum_ast::stmt::StmtKind;

    fn expr_is_record_ctor(expr: &Expr, depth: usize) -> bool {
        if depth >= 16 {
            return false;
        }
        match &expr.kind {
            ExprKind::Record { .. } => true,
            ExprKind::Paren(inner) | ExprKind::Return(verum_common::Maybe::Some(inner)) => {
                expr_is_record_ctor(inner, depth + 1)
            }
            ExprKind::Block(blk) => {
                if let verum_common::Maybe::Some(tail) = &blk.expr {
                    expr_is_record_ctor(tail, depth + 1)
                } else if let Some(last) = blk.stmts.last() {
                    match &last.kind {
                        StmtKind::Expr { expr, .. } => expr_is_record_ctor(expr, depth + 1),
                        _ => false,
                    }
                } else {
                    false
                }
            }
            ExprKind::If {
                then_branch,
                else_branch,
                ..
            } => {
                let then_rec = then_branch
                    .expr
                    .as_ref()
                    .is_some_and(|e| expr_is_record_ctor(e, depth + 1));
                let else_rec = else_branch
                    .as_ref()
                    .is_some_and(|e| expr_is_record_ctor(e, depth + 1));
                then_rec || else_rec
            }
            _ => false,
        }
    }

    match body {
        verum_common::Maybe::Some(FunctionBody::Expr(e)) => expr_is_record_ctor(e, 0),
        verum_common::Maybe::Some(FunctionBody::Block(blk)) => {
            if let verum_common::Maybe::Some(tail) = &blk.expr {
                expr_is_record_ctor(tail, 0)
            } else if let Some(last) = blk.stmts.last() {
                match &last.kind {
                    StmtKind::Expr { expr, .. } => expr_is_record_ctor(expr, 0),
                    _ => false,
                }
            } else {
                false
            }
        }
        verum_common::Maybe::None => false,
    }
}

/// Whether `func` has any mutable reference parameter (`&mut self` or `&mut T`).
fn has_mut_ref_param(func: &FunctionDecl) -> bool {
    func.params.iter().any(|p| match &p.kind {
        FunctionParamKind::SelfRefMut
        | FunctionParamKind::SelfRefCheckedMut
        | FunctionParamKind::SelfRefUnsafeMut => true,
        FunctionParamKind::Regular { ty, .. } => matches!(
            &ty.kind,
            TypeKind::Reference { mutable: true, .. }
                | TypeKind::CheckedReference { mutable: true, .. }
                | TypeKind::UnsafeReference { mutable: true, .. }
        ),
        _ => false,
    })
}

/// Whether `func` is a deterministic function of its arguments for Step 2
/// result binding: allows purely local stack mutation (`let mut`) when no
/// `&mut` parameter and no external/IO/FFI/async effects are present.
fn determines_result_with_local_mut(
    func: &FunctionDecl,
    props: &verum_types::computational_properties::PropertySet,
) -> bool {
    use verum_types::computational_properties::ComputationalProperty;
    if props.determines_result_from_arguments() {
        return true;
    }
    const DISALLOWED: [ComputationalProperty; 6] = [
        ComputationalProperty::IO,
        ComputationalProperty::ReadsExternal,
        ComputationalProperty::WritesExternal,
        ComputationalProperty::FFI,
        ComputationalProperty::Async,
        ComputationalProperty::Spawns,
    ];
    !has_mut_ref_param(func) && !DISALLOWED.iter().any(|p| props.contains(p))
}

/// Audited bodyless IEEE-754 hardware intrinsics whose documented return range
/// is guaranteed directly by the target ISA / LLVM specification (analogous to
/// `llvm.ctpop.i64` in `source_words.rs`). Restricted strictly to the exact
/// IEEE-754 §5.4.1 non-negativity signature `Float{>= 0.0} -> Float{>= 0.0}`
/// (or `Float32{>= 0.0} -> Float32{>= 0.0}`) with no extra `ensures` clauses,
/// so forged bounds on `@intrinsic("llvm.sqrt.*")` can never be trusted.
fn is_audited_ieee_sqrt_intrinsic(func: &FunctionDecl) -> bool {
    use verum_ast::decl::FunctionParamKind;
    use verum_ast::expr::BinOp;
    use verum_ast::literal::LiteralKind;
    use verum_ast::{ExprKind, TypeKind};

    fn is_nonneg_float_refinement(ty: &Type) -> bool {
        let TypeKind::Refined { base, predicate } = &ty.kind else {
            return false;
        };
        let is_float_base = matches!(base.kind, TypeKind::Float)
            || matches!(
                &base.kind,
                TypeKind::Path(p)
                    if p.as_ident()
                        .is_some_and(|id| matches!(id.as_str(), "Float" | "Float32" | "Float64"))
            );
        if !is_float_base {
            return false;
        }
        let ExprKind::Binary {
            op: BinOp::Ge,
            left,
            right,
        } = &predicate.expr.kind
        else {
            return false;
        };
        let lhs_is_it = matches!(
            &left.kind,
            ExprKind::Path(p)
                if p.as_ident().is_some_and(|id| {
                    matches!(id.as_str(), "it" | "self")
                        || predicate
                            .binding
                            .as_ref()
                            .is_some_and(|b| b.as_str() == id.as_str())
                })
        );
        let rhs_is_zero = match &right.kind {
            ExprKind::Literal(lit) => match &lit.kind {
                LiteralKind::Float(f) => f.value == 0.0,
                LiteralKind::Int(i) => i.value == 0,
                _ => false,
            },
            _ => false,
        };
        lhs_is_it && rhs_is_zero
    }

    if func.body.is_some() || !func.requires.is_empty() || !func.ensures.is_empty() {
        return false;
    }
    if func.params.len() != 1 {
        return false;
    }
    let FunctionParamKind::Regular { ty: param_ty, .. } = &func.params[0].kind else {
        return false;
    };
    if !is_nonneg_float_refinement(param_ty) {
        return false;
    }
    let verum_common::Maybe::Some(ret_ty) = &func.return_type else {
        return false;
    };
    if !is_nonneg_float_refinement(ret_ty) {
        return false;
    }
    func.attributes.iter().any(|attr| {
        attr.name.as_str() == "intrinsic"
            && attr.args.as_ref().is_some_and(|args| {
                args.len() == 1
                    && matches!(
                        &args[0].kind,
                        ExprKind::Literal(lit)
                            if matches!(
                                &lit.kind,
                                LiteralKind::Text(
                                    verum_ast::literal::StringLit::Regular(s)
                                ) if matches!(s.as_str(), "llvm.sqrt.f64" | "llvm.sqrt.f32")
                            )
                    )
            })
    })
}

/// Whether `body` contains any `while` or `for` loop carrying explicit
/// user-written `invariant` annotations.
fn body_has_explicit_loop_invariant(
    body: &verum_common::Maybe<verum_ast::decl::FunctionBody>,
) -> bool {
    use verum_ast::ExprKind;
    use verum_ast::decl::FunctionBody;
    use verum_ast::visitor::{IterativeCallbacks, IterativeVisitor, VisitControl};

    struct InvFinder {
        found: bool,
    }
    impl IterativeCallbacks for InvFinder {
        fn enter_expr(&mut self, expr: &Expr) -> VisitControl {
            if self.found {
                return VisitControl::Prune;
            }
            match &expr.kind {
                ExprKind::While { invariants, .. } | ExprKind::For { invariants, .. }
                    if !invariants.is_empty() =>
                {
                    self.found = true;
                    VisitControl::Prune
                }
                _ => VisitControl::Descend,
            }
        }
    }
    let mut visitor = IterativeVisitor::new(InvFinder { found: false });
    match body {
        verum_common::Maybe::Some(FunctionBody::Expr(e)) => {
            let _ = visitor.traverse_expr(e);
        }
        verum_common::Maybe::Some(FunctionBody::Block(b)) => {
            let _ = visitor.traverse_block(b);
        }
        verum_common::Maybe::None => {}
    }
    visitor.into_inner().found
}

/// Extract a concrete string literal from a simple return expression such as
/// `"toml"` or `"toml".to_text()`.
fn extract_concrete_text_literal(expr: &Expr) -> Option<&str> {
    use verum_ast::ExprKind;
    use verum_ast::literal::{LiteralKind, StringLit};
    let mut cur = expr;
    loop {
        match &cur.kind {
            ExprKind::Paren(inner) => cur = inner,
            ExprKind::MethodCall {
                receiver,
                method,
                args,
                ..
            } if method.as_str() == "to_text" && args.is_empty() => cur = receiver,
            ExprKind::Literal(lit) => match &lit.kind {
                LiteralKind::Text(StringLit::Regular(s) | StringLit::MultiLine(s)) => {
                    return Some(s.as_str());
                }
                _ => return None,
            },
            _ => return None,
        }
    }
}

/// Bounded, sound evaluator for pure local byte-slice text predicates of shape
/// `fn pred(value: &Text) -> Bool { let bytes = value.as_bytes(); ... }` on a
/// concrete UTF-8 string literal. Returns `Some(true)` / `Some(false)` ONLY
/// when every operation evaluates exactly within a strict 512-step budget.
fn eval_pure_text_predicate(module: &Module, pred_name: &str, text: &str) -> Option<bool> {
    use verum_ast::decl::FunctionBody;
    use verum_ast::expr::{BinOp, ConditionKind, UnOp};
    use verum_ast::literal::LiteralKind;
    use verum_ast::pattern::PatternKind;
    use verum_ast::stmt::StmtKind;
    use verum_ast::ExprKind;

    let mut matching = module.items.iter().filter_map(|it| match &it.kind {
        ItemKind::Function(f) if f.name.as_str() == pred_name => Some(f),
        _ => None,
    });
    let func = matching.next()?;
    if matching.next().is_some()
        || !func.generics.is_empty()
        || func.params.len() != 1
        || func.is_async
        || func.is_unsafe
        || !func.contexts.is_empty()
    {
        return None;
    }
    let param_name = match &func.params[0].kind {
        FunctionParamKind::Regular { pattern, .. } => match &pattern.kind {
            PatternKind::Ident { name, .. } => name.name.as_str(),
            _ => return None,
        },
        _ => return None,
    };
    let verum_common::Maybe::Some(FunctionBody::Block(block)) = &func.body else {
        return None;
    };

    #[derive(Clone)]
    enum Ev {
        Int(i64),
        Bool(bool),
        Bytes(Vec<u8>),
    }

    fn eval_expr(
        expr: &Expr,
        env: &std::collections::HashMap<String, Ev>,
        fuel: &mut usize,
    ) -> Option<Ev> {
        *fuel = fuel.checked_sub(1)?;
        match &expr.kind {
            ExprKind::Paren(inner) => eval_expr(inner, env, fuel),
            ExprKind::Literal(lit) => match &lit.kind {
                LiteralKind::Int(i) => Some(Ev::Int(i64::try_from(i.value).ok()?)),
                LiteralKind::Bool(b) => Some(Ev::Bool(*b)),
                LiteralKind::ByteChar(b) => Some(Ev::Int(i64::from(*b))),
                LiteralKind::Char(c) => Some(Ev::Int(*c as i64)),
                _ => None,
            },
            ExprKind::Path(p) => env.get(p.as_ident()?.as_str()).cloned(),
            ExprKind::Unary { op: UnOp::Not, expr } => match eval_expr(expr, env, fuel)? {
                Ev::Bool(b) => Some(Ev::Bool(!b)),
                _ => None,
            },
            ExprKind::Unary { op: UnOp::Neg, expr } => match eval_expr(expr, env, fuel)? {
                Ev::Int(n) => Some(Ev::Int(n.checked_neg()?)),
                _ => None,
            },
            ExprKind::MethodCall {
                receiver,
                method,
                args,
                ..
            } if args.is_empty() => match (method.as_str(), eval_expr(receiver, env, fuel)?) {
                ("as_bytes", Ev::Bytes(bs)) => Some(Ev::Bytes(bs)),
                ("len", Ev::Bytes(bs)) => Some(Ev::Int(i64::try_from(bs.len()).ok()?)),
                _ => None,
            },
            ExprKind::Index { expr: arr, index } => {
                let Ev::Bytes(bs) = eval_expr(arr, env, fuel)? else {
                    return None;
                };
                let Ev::Int(idx) = eval_expr(index, env, fuel)? else {
                    return None;
                };
                let u = usize::try_from(idx).ok()?;
                Some(Ev::Int(i64::from(*bs.get(u)?)))
            }
            ExprKind::Binary { op, left, right } => match op {
                BinOp::And => {
                    let Ev::Bool(l) = eval_expr(left, env, fuel)? else {
                        return None;
                    };
                    if !l {
                        return Some(Ev::Bool(false));
                    }
                    let Ev::Bool(r) = eval_expr(right, env, fuel)? else {
                        return None;
                    };
                    Some(Ev::Bool(r))
                }
                BinOp::Or => {
                    let Ev::Bool(l) = eval_expr(left, env, fuel)? else {
                        return None;
                    };
                    if l {
                        return Some(Ev::Bool(true));
                    }
                    let Ev::Bool(r) = eval_expr(right, env, fuel)? else {
                        return None;
                    };
                    Some(Ev::Bool(r))
                }
                _ => {
                    let l = eval_expr(left, env, fuel)?;
                    let r = eval_expr(right, env, fuel)?;
                    match (op, l, r) {
                        (BinOp::Eq, Ev::Int(a), Ev::Int(b)) => Some(Ev::Bool(a == b)),
                        (BinOp::Ne, Ev::Int(a), Ev::Int(b)) => Some(Ev::Bool(a != b)),
                        (BinOp::Lt, Ev::Int(a), Ev::Int(b)) => Some(Ev::Bool(a < b)),
                        (BinOp::Le, Ev::Int(a), Ev::Int(b)) => Some(Ev::Bool(a <= b)),
                        (BinOp::Gt, Ev::Int(a), Ev::Int(b)) => Some(Ev::Bool(a > b)),
                        (BinOp::Ge, Ev::Int(a), Ev::Int(b)) => Some(Ev::Bool(a >= b)),
                        (BinOp::Add, Ev::Int(a), Ev::Int(b)) => Some(Ev::Int(a.checked_add(b)?)),
                        (BinOp::Sub, Ev::Int(a), Ev::Int(b)) => Some(Ev::Int(a.checked_sub(b)?)),
                        _ => None,
                    }
                }
            },
            _ => None,
        }
    }

    fn exec_block(
        blk: &verum_ast::expr::Block,
        env: &mut std::collections::HashMap<String, Ev>,
        fuel: &mut usize,
    ) -> Option<Result<Option<Ev>, Ev>> {
        for stmt in &blk.stmts {
            *fuel = fuel.checked_sub(1)?;
            match &stmt.kind {
                StmtKind::Let {
                    pattern,
                    value: verum_common::Maybe::Some(rhs),
                    ..
                } => {
                    let PatternKind::Ident { name, .. } = &pattern.kind else {
                        return None;
                    };
                    let v = eval_expr(rhs, env, fuel)?;
                    env.insert(name.name.as_str().to_string(), v);
                }
                StmtKind::Expr { expr, .. } => match &expr.kind {
                    ExprKind::Return(verum_common::Maybe::Some(val)) => {
                        return Some(Err(eval_expr(val, env, fuel)?));
                    }
                    ExprKind::Binary {
                        op: op @ (BinOp::Assign | BinOp::AddAssign | BinOp::SubAssign),
                        left,
                        right,
                    } => {
                        let ExprKind::Path(p) = &left.kind else {
                            return None;
                        };
                        let name = p.as_ident()?.as_str().to_string();
                        let rhs = eval_expr(right, env, fuel)?;
                        let next = match (op, env.get(&name)?, rhs) {
                            (BinOp::Assign, _, r) => r,
                            (BinOp::AddAssign, Ev::Int(a), Ev::Int(b)) => {
                                Ev::Int(a.checked_add(b)?)
                            }
                            (BinOp::SubAssign, Ev::Int(a), Ev::Int(b)) => {
                                Ev::Int(a.checked_sub(b)?)
                            }
                            _ => return None,
                        };
                        env.insert(name, next);
                    }
                    ExprKind::If {
                        condition,
                        then_branch,
                        else_branch,
                    } => {
                        let [ConditionKind::Expr(c)] = condition.conditions.as_slice() else {
                            return None;
                        };
                        let Ev::Bool(taken) = eval_expr(c, env, fuel)? else {
                            return None;
                        };
                        if taken {
                            if let Err(ret) = exec_block(then_branch, env, fuel)? {
                                return Some(Err(ret));
                            }
                        } else if let verum_common::Maybe::Some(el) = else_branch {
                            let ExprKind::Block(eb) = &el.kind else {
                                return None;
                            };
                            if let Err(ret) = exec_block(eb, env, fuel)? {
                                return Some(Err(ret));
                            }
                        }
                    }
                    ExprKind::While {
                        condition, body, ..
                    } => loop {
                        let Ev::Bool(keep) = eval_expr(condition, env, fuel)? else {
                            return None;
                        };
                        if !keep {
                            break;
                        }
                        if let Err(ret) = exec_block(body, env, fuel)? {
                            return Some(Err(ret));
                        }
                    },
                    _ => return None,
                },
                _ => return None,
            }
        }
        match &blk.expr {
            verum_common::Maybe::Some(tail) => Some(Ok(Some(eval_expr(tail, env, fuel)?))),
            verum_common::Maybe::None => Some(Ok(None)),
        }
    }

    let mut env = std::collections::HashMap::new();
    env.insert(param_name.to_string(), Ev::Bytes(text.as_bytes().to_vec()));
    let mut fuel = 1024usize;
    match exec_block(block, &mut env, &mut fuel)? {
        Err(Ev::Bool(b)) | Ok(Some(Ev::Bool(b))) => Some(b),
        _ => None,
    }
}

/// Bind `field_result__<name>` (and record projection terms + tracked local
/// collection lengths) for a record-literal body, including shorthand `{ field }`
/// initializers and `if`/`else` branches returning record literals or calls to
/// already-verified functions returning the same record type.
fn bind_record_result_fields(
    expr: &Expr,
    solver: &z3::Solver,
    translator: &Translator<'_>,
    list_lengths: &std::collections::HashMap<String, z3::ast::Int>,
    verified_record_returners: &std::collections::HashMap<Text, Text>,
    return_record_name: Option<&str>,
    return_refinement_ensures: &[Expr],
    excluded_locals: Option<&std::collections::HashSet<String>>,
    guard: Option<&z3::ast::Bool>,
    depth: usize,
) {
    use verum_ast::ExprKind;
    use verum_ast::expr::ConditionKind;
    use z3::ast::Ast;
    if depth >= 12 {
        return;
    }
    match &expr.kind {
        ExprKind::Paren(inner) | ExprKind::Return(verum_common::Maybe::Some(inner)) => {
            bind_record_result_fields(
                inner,
                solver,
                translator,
                list_lengths,
                verified_record_returners,
                return_record_name,
                return_refinement_ensures,
                excluded_locals,
                guard,
                depth + 1,
            );
        }
        ExprKind::Block(blk) if blk.stmts.is_empty() => {
            if let verum_common::Maybe::Some(tail) = &blk.expr {
                bind_record_result_fields(
                    tail,
                    solver,
                    translator,
                    list_lengths,
                    verified_record_returners,
                    return_record_name,
                    return_refinement_ensures,
                    excluded_locals,
                    guard,
                    depth + 1,
                );
            }
        }
        ExprKind::Call { func, .. } => {
            // Modular soundness: if this branch returns the output of a
            // top-level callee that was ALREADY independently proved to return
            // a valid instance of `return_record_name`, then on this branch
            // `result` satisfies the return type's inline record refinements.
            if let Some(expected_rec) = return_record_name
                && let ExprKind::Path(p) = &func.kind
                && let Some(callee) = p.as_ident()
                && verified_record_returners
                    .get(&callee.name)
                    .is_some_and(|r| r.as_str() == expected_rec)
            {
                for ens in return_refinement_ensures {
                    if let Ok(ens_z3) = translator.translate_expr(ens)
                        && let Some(ens_bool) = ens_z3.as_bool()
                    {
                        if let Some(g) = guard {
                            solver.assert(&g.implies(&ens_bool));
                        } else {
                            solver.assert(&ens_bool);
                        }
                    }
                }
            }
        }
        ExprKind::Record { fields, .. } => {
            let result_ident_expr = Expr::new(
                ExprKind::Path(verum_ast::Path::from_ident(verum_ast::ty::Ident::new(
                    "result",
                    expr.span,
                ))),
                expr.span,
            );
            for f in fields.iter() {
                let shorthand_expr;
                let value: &Expr = match &f.value {
                    verum_common::Maybe::Some(v) => v,
                    verum_common::Maybe::None => {
                        shorthand_expr = Expr::new(
                            ExprKind::Path(verum_ast::Path::from_ident(f.name.clone())),
                            f.name.span,
                        );
                        &shorthand_expr
                    }
                };
                if excluded_locals.is_some_and(|ex| expr_references_any(value, ex, 0)) {
                    continue;
                }
                // If this record field is initialized from a local collection
                // variable whose length we tracked (`Context { types: out }`),
                // assert `length_result.<field> == tracked_len`.
                if let ExprKind::Path(vp) = &value.kind
                    && let Some(vid) = vp.as_ident()
                    && let Some(tracked_len) = list_lengths.get(vid.as_str())
                {
                    let len_key = format!("length_result.{}", f.name.name.as_str());
                    let lhs_len = z3::ast::Int::new_const(len_key.as_str());
                    let eq_fact = lhs_len.eq(tracked_len);
                    if let Some(g) = guard {
                        solver.assert(&g.implies(&eq_fact));
                    } else {
                        solver.assert(&eq_fact);
                    }
                }
                let Ok(field_z3) = translator.translate_expr(value) else {
                    continue;
                };
                let result_field_expr = Expr::new(
                    ExprKind::Field {
                        expr: verum_common::Heap::new(result_ident_expr.clone()),
                        field: f.name.clone(),
                    },
                    f.name.span,
                );
                let eq_opt = if let Ok(lhs_dyn) = translator.translate_expr(&result_field_expr)
                    && lhs_dyn.get_sort() == field_z3.get_sort()
                {
                    if let (Some(lb), Some(rb)) = (lhs_dyn.as_bool(), field_z3.as_bool()) {
                        Some(lb.iff(&rb))
                    } else {
                        Some(lhs_dyn.eq(&field_z3))
                    }
                } else {
                    let key = format!("field_result__{}", f.name.name.as_str());
                    if let Some(field_int) = field_z3.as_int() {
                        let lhs = z3::ast::Int::new_const(key.as_str());
                        Some(lhs.eq(&field_int))
                    } else if let Some(field_bool) = field_z3.as_bool() {
                        let lhs = z3::ast::Bool::new_const(key.as_str());
                        Some(lhs.iff(&field_bool))
                    } else if let Some(field_real) = field_z3.as_real() {
                        let lhs = z3::ast::Real::new_const(key.as_str());
                        Some(lhs.eq(&field_real))
                    } else {
                        None
                    }
                };
                if let Some(eq_fact) = eq_opt {
                    if let Some(g) = guard {
                        solver.assert(&g.implies(&eq_fact));
                    } else {
                        solver.assert(&eq_fact);
                    }
                }
            }
        }
        ExprKind::If {
            condition,
            then_branch,
            else_branch,
        } => {
            let [ConditionKind::Expr(cond_expr)] = condition.conditions.as_slice() else {
                return;
            };
            let Ok(cond_z3) = translator.translate_expr(cond_expr) else {
                return;
            };
            let Some(cond_bool) = cond_z3.as_bool() else {
                return;
            };
            let then_guard = match guard {
                Some(g) => z3::ast::Bool::and(&[g, &cond_bool]),
                None => cond_bool.clone(),
            };
            let not_cond = cond_bool.not();
            let else_guard = match guard {
                Some(g) => z3::ast::Bool::and(&[g, &not_cond]),
                None => not_cond,
            };
            if then_branch.stmts.is_empty()
                && let verum_common::Maybe::Some(then_tail) = &then_branch.expr
            {
                bind_record_result_fields(
                    then_tail,
                    solver,
                    translator,
                    list_lengths,
                    verified_record_returners,
                    return_record_name,
                    return_refinement_ensures,
                    excluded_locals,
                    Some(&then_guard),
                    depth + 1,
                );
            }
            if let verum_common::Maybe::Some(else_expr) = else_branch {
                bind_record_result_fields(
                    else_expr,
                    solver,
                    translator,
                    list_lengths,
                    verified_record_returners,
                    return_record_name,
                    return_refinement_ensures,
                    excluded_locals,
                    Some(&else_guard),
                    depth + 1,
                );
            }
        }
        _ => {}
    }
}

/// Iteratively test whether `requires`, `ensures`, or the modeled `tail_expr`
/// mentions any symbol declared in `reflection_registry`. Avoids loading
/// unrelated recursive reflected axioms (e.g., `binom`) into Z3 queries whose
/// contract and bound return expression never touch them.
fn query_references_reflected_symbol(
    requires: &[Expr],
    ensures: &[Expr],
    tail_expr: Option<&Expr>,
    reflection_registry: &verum_smt::refinement_reflection::RefinementReflectionRegistry,
) -> bool {
    use verum_ast::ExprKind;
    use verum_ast::visitor::{IterativeCallbacks, IterativeVisitor, VisitControl};

    struct Finder<'r> {
        registry: &'r verum_smt::refinement_reflection::RefinementReflectionRegistry,
        found: bool,
    }
    impl IterativeCallbacks for Finder<'_> {
        fn enter_expr(&mut self, expr: &Expr) -> VisitControl {
            if self.found {
                return VisitControl::Prune;
            }
            if let ExprKind::Path(path) = &expr.kind
                && let Some(id) = path.as_ident()
                && self.registry.lookup(&id.name).is_some()
            {
                self.found = true;
                return VisitControl::Prune;
            }
            VisitControl::Descend
        }
    }

    let mut visitor = IterativeVisitor::new(Finder {
        registry: reflection_registry,
        found: false,
    });
    for e in requires.iter().chain(ensures.iter()) {
        if visitor.traverse_expr(e).is_err() {
            return true;
        }
    }
    if let Some(e) = tail_expr
        && visitor.traverse_expr(e).is_err()
    {
        return true;
    }
    visitor.into_inner().found
}

/// Canonical SMT length-constant key matching `verum_smt::translate::length_key_for_expr`.
fn smt_length_key(expr: &Expr) -> String {
    let mut cur = expr;
    while let verum_ast::ExprKind::Paren(inner) = &cur.kind {
        cur = inner.as_ref();
    }
    format!("length_{}", verum_ast::pretty::format_expr(cur))
}

/// If `ty` (unwrapping outer references / generic args) names a known record
/// in `record_layouts`, return that record type name.
fn known_record_type_name(
    ty: &Type,
    record_layouts: &std::collections::HashMap<
        String,
        std::collections::HashMap<String, (String, Option<String>)>,
    >,
) -> Option<String> {
    let unwrapped = unwrap_reference_type(ty);
    let candidate = match &unwrapped.kind {
        TypeKind::Path(p) => p.as_ident().map(|id| id.as_str()),
        TypeKind::Generic { base, .. } => match &base.kind {
            TypeKind::Path(p) => p.as_ident().map(|id| id.as_str()),
            _ => None,
        },
        _ => None,
    }?;
    record_layouts
        .contains_key(candidate)
        .then(|| candidate.to_string())
}

fn declared_sort_of(
    ty: &verum_ast::ty::Type,
    record_layouts: &std::collections::HashMap<String, std::collections::HashMap<String, (String, Option<String>)>>,
    variant_names: &[(Text, List<Text>)],
    positional_layouts: &std::collections::HashMap<String, Vec<(String, Option<String>)>>,
) -> (Text, Option<String>) {
    let (sort_name, type_name) = verum_smt::expr_to_smtlib::type_to_sort_and_name(ty);
    let opaque = sort_name.starts_with("Verum!");
    // A NEWTYPE is a declared type like any other. Counting only
    // records and variants as "known" meant a parameter typed
    // `Narrow` — `type Narrow is (Hash<32>)` — was declared to the
    // solver as a plain `Int`, so a reflected definition built over
    // `Verum!Narrow` could not apply to it even when it arrived.
    // Measured with `VERUM_DUMP_SMT_DIR`: the goal read
    // `(declare-fun a () Int)` for a newtype parameter (T0965).
    let known = type_name.as_deref().is_some_and(|n| {
        record_layouts.contains_key(n)
            || variant_names.iter().any(|(t, _)| t.as_str() == n)
            || positional_layouts.contains_key(n)
    });
    if !opaque || known {
        (Text::from(sort_name.as_str()), type_name)
    } else {
        (Text::from("Int"), type_name)
    }
}

impl<'s> VerifyCommand<'s> {
    /// Create new verification command
    pub fn new(session: &'s mut Session) -> Self {
        let budget = session
            .options()
            .verification_budget_secs
            .map(|s| Duration::from_secs(s));
        let slow_threshold =
            Duration::from_secs(session.options().slow_verification_threshold_secs);

        // Enable profiler if requested
        let profiler = if session.options().profile_verification {
            Some(VerificationProfiler::new())
        } else {
            None
        };

        // Honour `CompilerOptions.distributed_cache_url` and
        // `distributed_cache_trust`: when a URL is configured, build a
        // `VerificationCache` that routes lookups through the
        // configured backend with the requested trust policy. Pre-fix
        // both fields landed on `CompilerOptions` (set by
        // `cli::commands::verify::verify_file_proof`) but no production
        // path consulted them — `VerifyCommand` always called
        // `VerificationCache::new()`, so configuring a distributed
        // cache in `verum.toml` had zero observable effect on the
        // verify command. The trust default mirrors the documented
        // safe baseline (`"signatures"`); unknown / mistyped values
        // fall back to `"signatures"` with a warning so a typo never
        // silently downgrades to `All`.
        let cache = Self::build_cache(session);

        Self {
            session,
            cache,
            budget_tracker: BudgetTracker::new(budget, slow_threshold),
            profiler,
            contract_queries: std::cell::Cell::default(),
            body_queries: std::cell::Cell::default(),
            obligation_scratch: std::cell::RefCell::new(List::new()),
        }
    }

    /// Build the `VerificationCache` honouring the session-level
    /// distributed-cache options. Extracted so a unit test can pin
    /// the URL→backend + trust→`TrustLevel` translation independently
    /// of the rest of `VerifyCommand` construction (which requires a
    /// full `Session`).
    fn build_cache(session: &Session) -> VerificationCache {
        let opts = session.options();
        let url = match opts.distributed_cache_url.as_deref() {
            Some(u) if !u.is_empty() => u,
            _ => return VerificationCache::new(),
        };
        let trust = parse_trust_level(opts.distributed_cache_trust.as_deref());
        let dc_config = VerifyDistributedCacheConfig {
            s3_url: Text::from(url),
            cache_dir: Text::from(".verum/verify-cache"),
            trust,
            verify_signatures: trust != VerifyTrustLevel::All,
        };
        VerificationCache::with_config(CacheConfig::default().with_distributed_cache(dc_config))
    }

    fn measure_contract_query<T>(&self, query: impl FnOnce() -> T) -> T {
        if self.profiler.is_none() {
            return query();
        }
        let start = Instant::now();
        let result = query();
        let (count, elapsed) = self.contract_queries.get();
        self.contract_queries.set((count + 1, elapsed + start.elapsed()));
        result
    }

    fn time_obligation(&self, label: impl FnOnce() -> Text) -> Maybe<ObligationTimer<'_>> {
        self.session.options().profile_obligation.then(|| ObligationTimer {
            scratch: &self.obligation_scratch,
            label: label(),
            start: Instant::now(),
        })
    }

    /// Drain the scratch-pad and return the collected timings for
    /// the just-completed `verify_function` call.
    fn drain_obligation_timings(&self) -> List<(Text, Duration)> {
        std::mem::take(&mut *self.obligation_scratch.borrow_mut())
    }

    /// Run verification with cost reporting
    /// Load, check and verify — and answer the REPORT rather than
    /// printing it.
    ///
    /// `run` is this plus the rendering. Split because a verdict is
    /// worth asserting on: a caller that wants to know whether a
    /// theorem could be STATED had no way to ask without parsing
    /// human-facing output, and "unstateable" and "unproved" print
    /// almost the same.
    pub fn run_to_report(
        &mut self,
        function_name: Option<&str>,
    ) -> Result<VerificationReport> {
        info!(
            "SMT verification backend: {:?} (timeout: {}s)",
            self.session.options().smt_solver,
            self.session.options().smt_timeout_secs
        );

        self.contract_queries.set((0, Duration::ZERO));
        self.body_queries.set((0, Duration::ZERO));
        let phase_offset = self.profiler.as_ref().map(|_| self.session.get_phase_timings().len());
        let started = Instant::now();
        // Load and parse source
        let input = self.session.options().input.clone();
        let file_id = self
            .session
            .load_file(&input)
            .with_context(|| format!("Failed to load: {}", input.display()))?;

        // Parse and type check. The check-only pre-pass must NOT run
        // the pipeline's own SMT verification phase — this command IS
        // the verifier and re-runs every obligation below with richer
        // reporting; leaving the default mode would verify each
        // theorem twice and emit duplicate diagnostics.
        self.session.options_mut().verify_mode = crate::options::VerifyMode::Runtime;
        let mut pipeline = CompilationPipeline::new(self.session);
        pipeline.run_check_only()?;
        let bindings = pipeline.take_mounted_proof_types(file_id);
        let mounted = crate::phases::proof_verification::mounted_types(&bindings);

        let module = self
            .session
            .get_module(file_id)
            .ok_or_else(|| anyhow::anyhow!("Module not found after parsing"))?;

        let mut report = self.verify_module(&module, function_name, &mounted)?;
        let finished = Instant::now();
        report.elapsed = Some(finished.duration_since(started));
        if let Some(offset) = phase_offset {
            let (contract_queries, contract_time) = self.contract_queries.get();
            let (body_queries, body_time) = self.body_queries.get();
            let phases = self.session.get_phase_timings().into_iter().skip(offset)
                .map(|(name, duration)| TimingRow::new(name.into(), duration))
                .collect();
            let obligations = if self.session.options().profile_obligation {
                self.collect_per_obligation_rows(&report).into_iter()
                    .map(|(name, duration)| TimingRow::new(name, duration))
                    .collect()
            } else {
                List::new()
            };
            report.timings = Some(VerificationTimings {
                analysis_secs: report.start_time.duration_since(started).as_secs_f64(),
                analysis_phases: phases,
                preparation_secs: report.preparation.as_secs_f64(),
                verification_secs: (finished.duration_since(report.start_time) - report.preparation).as_secs_f64(),
                contract_queries,
                contract_solver_secs: contract_time.as_secs_f64(),
                body_queries,
                body_solver_secs: body_time.as_secs_f64(),
                obligations,
            });
        }
        Ok(report)
    }

    pub fn run(self, function_name: Option<&str>) -> Result<()> {
        self.run_with_report(function_name).1
    }

    /// Run single-file verification and return both the structured JSON report
    /// (when analysis completed) and the verification exit outcome (T5972).
    pub fn run_with_report(
        mut self,
        function_name: Option<&str>,
    ) -> (Option<VerificationReportJson>, Result<()>) {
        let report = match self.run_to_report(function_name) {
            Ok(report) => report,
            Err(error) => return (None, Err(error)),
        };
        let json_report = report.to_json();
        // The renderer cannot change the verdict. Preserve completed results
        // for callers even on a nonzero exit or a failed export.
        let lsp = std::env::var_os("VERUM_LSP_MODE").is_some();
        if lsp {
            self.emit_lsp_diagnostics(&report);
        } else {
            self.render_report(&report);
        }
        if self.session.options().export_verification_json
            && let Err(error) = self.export_json(&json_report, lsp)
        {
            return (Some(json_report), Err(error));
        }
        let outcome = self
            .budget_tracker
            .check_completion(json_report.skipped)
            .and_then(|()| json_report.check_verdict());
        (Some(json_report), outcome)
    }

    fn render_report(&self, report: &VerificationReport) {
        // Display report
        self.display_report(report);

        // Display cache statistics
        self.display_cache_stats(report);

        // Display suggestions if enabled
        if self.session.options().show_verification_costs {
            self.display_suggestions(report);
        }

        if let Some(t) = &report.timings {
            println!("Analysis     {:>12.3} ms", t.analysis_secs * 1000.0);
            for phase in &t.analysis_phases {
                println!("  {:<30} {:>12.3} ms", phase.name, phase.secs * 1000.0);
            }
            println!("Proof setup  {:>12.3} ms", t.preparation_secs * 1000.0);
            println!("Verification {:>12.3} ms", t.verification_secs * 1000.0);
            println!("  SAT checks for requires/ensures ({} calls) {:.3} ms",
                t.contract_queries, t.contract_solver_secs * 1000.0);
            println!("  SAT checks for function bodies ({} calls) {:.3} ms",
                t.body_queries, t.body_solver_secs * 1000.0);
            println!("Total        {:>12.3} ms", report.total_time().as_secs_f64() * 1000.0);
        }

        // Display profiler report if enabled
        if let Some(ref profiler) = self.profiler {
            profiler.print_report();
        }

        // Per-obligation breakdown — enabled by `--profile-obligation`.
        // Renders a "Slowest obligations" table from the obligation
        // timings collected by the verifier. Gated on the CLI flag so
        // the default profile report stays concise.
        if self.session.options().profile_obligation {
            self.display_obligation_breakdown(report);
        }
    }

    /// Verify all functions in module
    fn verify_module(
        &mut self,
        module: &Module,
        filter: Option<&str>,
        mounted: &verum_smt::source_words::MountedTypes<'_>,
    ) -> Result<VerificationReport> {
        let mut report = VerificationReport::new();
        let timeout = Duration::from_secs(self.session.options().smt_timeout_secs);

        // Pre-compute the nominal refinement chain for every type alias
        // declared in this module. `verify_theorem` threads the resulting
        // map through to `verify_proof_body_with_aliases`, which uses it to
        // turn `n: FanoDim` into the implicit hypothesis `n == 7` without
        // forcing the author to repeat the refinement via `requires`.
        let mut alias_map = crate::phases::proof_verification::build_refinement_alias_map(module);
        crate::phases::proof_verification::augment_alias_map_from_mounted_aliases(
            &mut alias_map,
            mounted,
        );
        let record_inline_refinements =
            crate::phases::proof_verification::build_record_inline_refinement_map(module, mounted);
        let mut theorem_alias_map = alias_map.clone();
        for (name, preds) in &record_inline_refinements {
            let entry = theorem_alias_map.entry(name.clone()).or_default();
            for p in preds {
                if !entry.contains(p) {
                    entry.push(p.clone());
                }
            }
        }
        // What a refinement alias IS, beside what it claims. Needed so
        // `result` is declared at the underlying sort rather than the
        // alias's own opaque one (T0964).
        let alias_bases =
            crate::phases::proof_verification::build_refinement_alias_base_map(module);
        // Which record fields carry a refinement alias, so a parameter
        // typed by a record hands the solver its fields' predicates
        // (T0994).
        let record_fields =
            crate::phases::proof_verification::build_record_field_alias_map(module);

        // Pre-build a refinement-reflection registry so `proof by auto`
        // / `by smt` can unfold calls to user-defined pure functions.
        // Without this, a theorem like
        //  theorem double_is_2x(x: Int) ensures double_it(x) == 2 * x
        // failed because `double_it` was an uninterpreted Z3 symbol
        // with no defining axiom — the CLI verification path had
        // never been wired into the reflection pipeline that
        // `pipeline::verify_theorem_proofs` used. This closes that
        // split: both CLI verify and pipeline-time verify now share
        // the same feature set.
        let mut reflection_registry =
            verum_smt::refinement_reflection::RefinementReflectionRegistry::new();

        // Computational properties for this module, seeded to a
        // fixpoint. The verifier needs them to decide whether a body
        // may be bound to `result` at all; without the seeding a callee
        // declared LATER in the file is read as pure, and the question
        // gets the wrong answer for the same reason the type checker
        // did (T0982, T0985).
        let mut module_properties =
            verum_types::computational_properties::PropertyInferrer::new();
        module_properties.seed_from_items(&module.items);
        // Sort signatures for every function declared in the module
        // — including body-less declarations that `try_reflect_function`
        // rejects. The translator's UF-fallback consults this when
        // emitting `FuncDecl`s so Bool-returning functions translate
        // to Bool sort (and not the Int-default that breaks
        // `exists p: Nat. is_prime(p)`-style goals).
        let mut callee_signatures_for_module: Vec<(Text, Vec<Text>, Text)> = Vec::new();
        // Module type facts for member-bearing bodies (T0843) — the
        // same env the pipeline-side reflection scan builds.
        //
        // Retain the legacy sibling scan for methods and positional layouts.
        // Constructor coverage and match reflection share only local and
        // checked imported variants, even if an unrelated sibling is loaded.
        let mut reflection_env =
            verum_smt::expr_to_smtlib::ReflectionTypeEnv::from_module(&module);
        // The MODULE REGISTRY, not the session's parsed-file cache: the
        // cache holds only the file the command was pointed at, while
        // the registry is what cross-file resolution was built against
        // and therefore holds every module the check actually loaded.
        // Measured — the cache reported ONE module for a project whose
        // mount had just resolved.
        // Snapshot handles in registry order. Reflection and variant discovery
        // read the same declarations without holding the lock or copying ASTs.
        let sibling_modules: List<_> = {
            let registry = self.session.module_registry();
            let reg = registry.read();
            reg.all_modules()
                .map(|(_, info)| verum_common::Shared::clone(info))
                .collect()
        };
        for other in &sibling_modules {
            reflection_env.absorb_sibling_members(&other.ast);
        }
        reflection_env.bind_mounted_types(mounted);

        // Collect lexically mounted public functions so exact source-word proofs
        // and refinement reflection can unfold explicitly imported pure helpers
        // (e.g. `refl_int`, `path_inv`, `path_trans`, `walking_arrow_dim`) without
        // leaking unrelated sibling modules.
        let mounted_fn_specs: Vec<(Text, verum_modules::ModuleId, Text)> = {
            use verum_modules::{ImportResolver, exports::ExportKind};
            let registry = self.session.module_registry();
            let reg = registry.read();
            let mut entries = reg.all_modules().filter(|(_, m)| m.file_id == module.file_id);
            let owner = entries
                .next()
                .filter(|_| entries.next().is_none())
                .map(|(_, m)| m.id);
            let mut specs = Vec::new();
            if let Some(owner) = owner {
                let mut resolver = ImportResolver::new();
                for item in &module.items {
                    if !self.session.cfg_evaluator().should_include_item(item) {
                        continue;
                    }
                    let ItemKind::Mount(mount) = &item.kind else {
                        continue;
                    };
                    let Ok(import) = resolver.resolve_import_in_registry(mount, owner, &reg) else {
                        continue;
                    };
                    for binding in &import.items {
                        if binding.kind != ExportKind::Function {
                            continue;
                        }
                        let Some(provider) = reg.get(binding.source_module) else {
                            continue;
                        };
                        let Some(export) = provider.exports.get(&binding.original_name) else {
                            continue;
                        };
                        let original = export
                            .original_name
                            .as_ref()
                            .unwrap_or(&binding.original_name);
                        let local_name = if !import.is_glob && import.items.len() == 1 {
                            mount
                                .alias
                                .as_ref()
                                .map_or(&binding.name, |alias| &alias.name)
                        } else {
                            &binding.name
                        };
                        specs.push((
                            local_name.clone(),
                            export.source_module,
                            original.clone(),
                        ));
                    }
                }
            }
            specs
        };
        let sibling_by_id: std::collections::HashMap<verum_modules::ModuleId, &Module> =
            sibling_modules.iter().map(|info| (info.id, &info.ast)).collect();
        let local_fn_names: verum_common::Set<Text> = module
            .items
            .iter()
            .filter_map(|it| match &it.kind {
                ItemKind::Function(f) => Some(f.name.name.clone()),
                _ => None,
            })
            .collect();
        let mut mounted_fns: verum_smt::source_words::MountedFunctions<'_> =
            verum_smt::source_words::MountedFunctions::new();
        for (local_name, origin_id, original) in &mounted_fn_specs {
            if local_fn_names.contains(local_name) {
                continue;
            }
            let Some(origin_mod) = sibling_by_id.get(origin_id).copied() else {
                continue;
            };
            let mut matched = origin_mod.items.iter().filter_map(|it| match &it.kind {
                ItemKind::Function(fd)
                    if &fd.name.name == original
                        && self.session.cfg_evaluator().should_include_item(it) =>
                {
                    Some(fd)
                }
                _ => None,
            });
            if let Some(fd) = matched.next()
                && matched.next().is_none()
            {
                mounted_fns.insert(local_name.clone(), (origin_mod, fd));
            }
        }
        // Also index inherent methods of mounted types (e.g. `EpistemicStatus::rank`)
        // under their declaring module so `source_words` can unfold them without
        // colliding with top-level function identifiers.
        for (mounted_type_name, mounted_td) in mounted.iter() {
            let Some(owner_mod) = sibling_modules
                .iter()
                .map(|info| &info.ast)
                .find(|m| {
                    m.items.iter().any(|it| {
                        matches!(
                            &it.kind,
                            ItemKind::Type(td)
                                if td.name == mounted_td.name && td.span == mounted_td.span
                        )
                    })
                })
            else {
                continue;
            };
            let mut per_method: std::collections::HashMap<
                String,
                Option<&verum_ast::FunctionDecl>,
            > = std::collections::HashMap::new();
            for it in &owner_mod.items {
                let ItemKind::Impl(imp) = &it.kind else {
                    continue;
                };
                if !imp.generics.is_empty()
                    || imp.generic_where_clause.is_some()
                    || imp.meta_where_clause.is_some()
                {
                    continue;
                }
                let target_ty = match &imp.kind {
                    verum_ast::decl::ImplKind::Inherent(ty) => ty,
                    verum_ast::decl::ImplKind::Protocol { for_type, .. } => for_type,
                };
                let matches_target = matches!(
                    &target_ty.kind,
                    verum_ast::ty::TypeKind::Path(p)
                        if p.as_ident().is_some_and(|id| id.name == mounted_td.name.name)
                );
                if !matches_target {
                    continue;
                }
                for ii in &imp.items {
                    if let verum_ast::decl::ImplItemKind::Function(fd) = &ii.kind {
                        let key = fd.name.as_str().to_string();
                        per_method
                            .entry(key)
                            .and_modify(|slot| *slot = None)
                            .or_insert(Some(fd));
                    }
                }
            }
            for (method_name, fd_opt) in per_method {
                if let Some(fd) = fd_opt {
                    let key = Text::from(format!("{}::{}", mounted_type_name.as_str(), method_name));
                    mounted_fns.insert(key, (owner_mod, fd));
                }
            }
        }

        let variant_facts = crate::phases::proof_verification::ProofVariants::collect(module, mounted);
        let variant_registry = &variant_facts.types;

        let sort_of_declared = |ty: &verum_ast::ty::Type| -> Text {
            declared_sort_of(
                ty,
                &reflection_env.record_fields,
                variant_registry,
                &reflection_env.positional,
            )
            .0
        };

        for item in &module.items {
            if let ItemKind::Function(fd) = &item.kind {
                if let Some(rf) = verum_smt::expr_to_smtlib::try_reflect_function_with_env(
                    fd,
                    &reflection_env,
                ) {
                    let _ = reflection_registry.register(rf);
                }

                // A SIGNATURE SPELLS THE SAME SORTS A THEOREM
                // PARAMETER GETS — `sort_of_declared`, above.
                //
                // This was briefly conditional on the reflector having
                // accepted the function, because giving an unreflected
                // one distinct sorts regressed an `axiom`-style
                // declaration over a non-primitive parameter and a
                // `cases` proof (T0901). Both regressions were caused by
                // the OTHER half of that change — parameters getting
                // sorts for type names nothing knew the shape of — and
                // once that was narrowed to declared shapes, the
                // condition made no difference: measured over the sort
                // ladders and all L3 proof specs, every number
                // identical. One rule beats two.
                let sort_of = &sort_of_declared;
                let param_sorts: Vec<Text> = fd
                    .params
                    .iter()
                    .filter_map(|p| {
                        if let FunctionParamKind::Regular { ty, .. } = &p.kind {
                            Some(sort_of(ty))
                        } else {
                            None
                        }
                    })
                    .collect();
                let ret_sort = match &fd.return_type {
                    // The same rule as the parameters. `Bool` is not
                    // opaque, so a Bool-returning predicate keeps its
                    // sort and the goal stays a proposition — which is
                    // the property that matters here and the one an
                    // Int default would destroy.
                    verum_common::Maybe::Some(t) => sort_of_declared(t),
                    verum_common::Maybe::None => Text::from("Int"),
                };
                callee_signatures_for_module.push((
                    Text::from(fd.name.as_str()),
                    param_sorts,
                    ret_sort,
                ));
            }
        }
        for (local_name, (_, fd)) in mounted_fns.iter() {
            if local_name.as_str().contains("::") {
                continue;
            }
            if let Some(mut rf) =
                verum_smt::expr_to_smtlib::try_reflect_function_with_env(fd, &reflection_env)
            {
                rf.name = local_name.clone();
                let _ = reflection_registry.register(rf);
            }
            let param_sorts: Vec<Text> = fd
                .params
                .iter()
                .filter_map(|p| {
                    if let FunctionParamKind::Regular { ty, .. } = &p.kind {
                        Some(sort_of_declared(ty))
                    } else {
                        None
                    }
                })
                .collect();
            let ret_sort = match &fd.return_type {
                verum_common::Maybe::Some(t) => sort_of_declared(t),
                verum_common::Maybe::None => Text::from("Int"),
            };
            callee_signatures_for_module.push((local_name.clone(), param_sorts, ret_sort));
        }

        // Refinement-reflection soundness gate (T0489): a reflected
        // function whose body names a symbol the SMT-LIB block never
        // declares — a callee that is itself body-less or multi-statement,
        // hence not reflected — makes Z3's `from_string` reject the WHOLE
        // block, silently disabling every reflection axiom in the module.
        // `to_smtlib_block` now closes the registry under its call graph
        // and omits such entries; surface each omission loudly so the skip
        // is never silent.
        for skip in reflection_registry.open_entry_drops() {
            tracing::warn!(
                "refinement reflection: skipping `{}` — its body references `{}`, \
                 which is neither a parameter nor another reflected function; \
                 reflecting it would invalidate the module's entire SMT block. \
                 Other reflections are unaffected.",
                skip.name.as_str(),
                skip.missing_symbol.as_str(),
            );
        }
        variant_facts.register_reflection(&mut reflection_registry);
        debug!(
            "CLI verify: siblings={} record_shapes={} variants={} \
             refinement={} signatures={} variant_distinct_groups={}",
            sibling_modules.len(),
            reflection_env.record_fields.len(),
            variant_registry.len(),
            reflection_registry.len(),
            callee_signatures_for_module.len(),
            variant_facts.distinct_group_count(),
        );

        // Contract table for BODY-OBLIGATION generation (Step 3 of
        // verify_function): every sibling's `requires` is available
        // immediately, while callee `ensures` postconditions stay withheld
        // until the callee independently discharges in topological order
        // (T0657, T6049).
        let mut contract_table =
            verum_verification::VCGenerator::build_module_contract_table(module);
        let source_values = SourceValues::collect(self.session, module);

        use crate::phases::proof_dependencies;
        let ordered = proof_dependencies::ordered(module, filter);
        let variants = variant_registry.iter()
            .filter(|(_, names)| !names.is_empty())
            .map(|(name, names)| (name.clone(), names.clone().into()))
            .collect();
        let mut module_hints = verum_smt::proof_search::HintsDatabase::new();
        proof_dependencies::seed_assumptions(&mut module_hints, &ordered, &theorem_alias_map, &variants);
        proof_dependencies::seed_mounted_assumptions(
            self.session,
            module,
            &mut module_hints,
            &theorem_alias_map,
        );
        let ordered_functions =
            verum_verification::VCGenerator::ordered_top_level_functions(module, filter);
        let mut verified_record_returners: std::collections::HashMap<Text, Text> =
            std::collections::HashMap::new();
        report.preparation = report.start_time.elapsed();
        for (item, is_requested_target) in ordered_functions {
            if let ItemKind::Function(func) = &item.kind {
                debug!("Verifying function: {}", func.name);

                // Check budget before starting
                if self.budget_tracker.should_stop() {
                    if is_requested_target {
                        let result = VerificationResult::Skipped;
                        report.add_result(func.name.as_str().to_text(), result);
                    }
                    continue;
                }

                // Verify the function
                let query_offset = self.contract_queries.get().0 + self.body_queries.get().0;
                let start_time = Instant::now();
                let result = self.verify_function(
                    module,
                    func,
                    &source_values,
                    timeout,
                    &alias_map,
                    &theorem_alias_map,
                    &record_inline_refinements,
                    &alias_bases,
                    &record_fields,
                    &reflection_env.record_fields,
                    &verified_record_returners,
                    &reflection_registry,
                    &callee_signatures_for_module,
                    &contract_table,
                    variant_registry,
                    &mut module_properties,
                );
                let obligation_timings = self.drain_obligation_timings();
                let Some(result) = result.transpose() else {
                    if is_requested_target {
                        report.add_result(func.name.name.clone(), VerificationResult::NoObligations);
                    }
                    continue;
                };
                let elapsed = start_time.elapsed();
                self.budget_tracker.add_time(elapsed, func.name.as_str().to_text());

                // Grant downstream callers access to this callee's clause
                // postconditions ONLY after an independent `Proved` verdict
                // on a function with an actual body (T6049) or an audited
                // IEEE-754 hardware `sqrt` intrinsic matching the exact
                // `Float{>= 0.0} -> Float{>= 0.0}` contract.
                if result.is_ok()
                    && (func.body.is_some() || is_audited_ieee_sqrt_intrinsic(func))
                {
                    contract_table.mark_clause_postcondition_verified(func.name.as_str());
                    if let verum_common::Maybe::Some(ret_ty) = &func.return_type
                        && let Some(rec_name) =
                            known_record_type_name(ret_ty, &reflection_env.record_fields)
                    {
                        verified_record_returners
                            .insert(func.name.name.clone(), Text::from(rec_name));
                    }
                }

                if !is_requested_target {
                    continue;
                }

                // Drain per-obligation timings accumulated during
                // verify_function and associate them with this
                // function's entry in the report. Empty drain
                // (function had no requires/ensures instrumented)
                // is a no-op — the report's fallback view keeps
                // working.
                if !obligation_timings.is_empty() {
                    report.add_obligation_timings(func.name.as_str().to_text(), obligation_timings);
                }

                let (result, verdict) = match result {
                    Ok(proof) => {
                        let verdict = VerificationResult::Proved { elapsed: proof.cost.duration };
                        (Ok(proof), verdict)
                    }
                    Err(error) => {
                        let (failure, verdict) = error.classify(func.name.as_str(), elapsed, timeout);
                        (Err(failure), verdict)
                    }
                };
                // Profile if enabled (extract location before mutable borrow)
                let location = if self.profiler.is_some() {
                    Some(self.extract_file_location(func.span))
                } else {
                    None
                };

                if let (Some(profiler), Some(location)) = (&mut self.profiler, location) {
                    let queries = self.contract_queries.get().0 + self.body_queries.get().0 - query_offset;
                    profiler.record_result(func.name.as_str(), location, elapsed, queries, &result);
                }

                report.add_result(func.name.as_str().to_text(), verdict);
            }
        }

        // Verify methods inside `implement` blocks under canonical owner-qualified
        // labels (`method Type<Args>.name` / `method Proto<Args> for Type.name`)
        // matching `scripts/ci/proof_gate.py` (T6121).
        for item in &module.items {
            let ItemKind::Impl(impl_decl) = &item.kind else {
                continue;
            };
            let owner = format_impl_owner(&impl_decl.kind);
            let self_ty = match &impl_decl.kind {
                verum_ast::decl::ImplKind::Inherent(ty) => ty,
                verum_ast::decl::ImplKind::Protocol { for_type, .. } => for_type,
            };
            for impl_item in &impl_decl.items {
                let verum_ast::decl::ImplItemKind::Function(method) = &impl_item.kind else {
                    continue;
                };
                let label = format_impl_method_label(&impl_decl.kind, method.name.as_str());
                let bare_qualified = format!("{}.{}", owner.as_str(), method.name.as_str());
                let matched_filter = match filter {
                    None => true,
                    Some(target) => {
                        target == label.as_str()
                            || target == method.name.as_str()
                            || target == bare_qualified.as_str()
                    }
                };
                if !matched_filter {
                    continue;
                }

                debug!("Verifying impl method: {}", label);

                if self.budget_tracker.should_stop() {
                    report.add_result(label, VerificationResult::Skipped);
                    continue;
                }

                let query_offset = self.contract_queries.get().0 + self.body_queries.get().0;
                let start_time = Instant::now();
                let result = self.verify_function_in_scope(
                    module,
                    method,
                    Some(self_ty),
                    impl_decl.generics.as_slice(),
                    false,
                    &source_values,
                    timeout,
                    &alias_map,
                    &theorem_alias_map,
                    &record_inline_refinements,
                    &alias_bases,
                    &record_fields,
                    &reflection_env.record_fields,
                    &verified_record_returners,
                    &reflection_registry,
                    &callee_signatures_for_module,
                    &contract_table,
                    variant_registry,
                    &mut module_properties,
                );
                let obligation_timings = self.drain_obligation_timings();
                let Some(result) = result.transpose() else {
                    if filter.is_some() {
                        report.add_result(label, VerificationResult::NoObligations);
                    }
                    continue;
                };
                let elapsed = start_time.elapsed();
                self.budget_tracker.add_time(elapsed, label.clone());

                if !obligation_timings.is_empty() {
                    report.add_obligation_timings(label.clone(), obligation_timings);
                }

                let (result, verdict) = match result {
                    Ok(proof) => {
                        let verdict = VerificationResult::Proved {
                            elapsed: proof.cost.duration,
                        };
                        (Ok(proof), verdict)
                    }
                    Err(error) => {
                        let (failure, verdict) = error.classify(label.as_str(), elapsed, timeout);
                        (Err(failure), verdict)
                    }
                };
                let location = if self.profiler.is_some() {
                    Some(self.extract_file_location(method.span))
                } else {
                    None
                };
                if let (Some(profiler), Some(location)) = (&mut self.profiler, location) {
                    let queries =
                        self.contract_queries.get().0 + self.body_queries.get().0 - query_offset;
                    profiler.record_result(label.as_str(), location, elapsed, queries, &result);
                }

                report.add_result(label, verdict);
            }
        }

        // Verify contracted method specifications inside `type P is protocol { ... }`
        // declarations under `method protocol P.name` (T6121). Abstract protocol
        // methods (without bodies) are checked for contract honesty, precondition
        // satisfiability, and postcondition realizability; default-body protocol
        // methods are verified identically to concrete implementations.
        for item in &module.items {
            let ItemKind::Type(type_decl) = &item.kind else {
                continue;
            };
            let verum_ast::decl::TypeDeclBody::Protocol(proto_body) = &type_decl.body else {
                continue;
            };
            let proto_name = type_decl.name.as_str();
            for proto_item in &proto_body.items {
                let verum_ast::decl::ProtocolItemKind::Function { decl, default_impl } =
                    &proto_item.kind
                else {
                    continue;
                };
                let label = format_protocol_method_label(proto_name, decl.name.as_str());
                let matched_filter = match filter {
                    None => true,
                    Some(target) => target == label.as_str() || target == decl.name.as_str(),
                };
                if !matched_filter {
                    continue;
                }

                let mut effective_decl = decl.clone();
                if effective_decl.body.is_none()
                    && let verum_common::Maybe::Some(default_body) = default_impl
                {
                    effective_decl.body = verum_common::Maybe::Some(default_body.clone());
                }
                let is_abstract_protocol_method = effective_decl.body.is_none();

                if self.budget_tracker.should_stop() {
                    report.add_result(label, VerificationResult::Skipped);
                    continue;
                }

                let start_time = Instant::now();
                let protocol_self_ty = Type::new(
                    TypeKind::Path(verum_ast::ty::Path::from_ident(type_decl.name.clone())),
                    type_decl.span,
                );
                let result = self.verify_function_in_scope(
                    module,
                    &effective_decl,
                    Some(&protocol_self_ty),
                    type_decl.generics.as_slice(),
                    is_abstract_protocol_method,
                    &source_values,
                    timeout,
                    &alias_map,
                    &theorem_alias_map,
                    &record_inline_refinements,
                    &alias_bases,
                    &record_fields,
                    &reflection_env.record_fields,
                    &verified_record_returners,
                    &reflection_registry,
                    &callee_signatures_for_module,
                    &contract_table,
                    variant_registry,
                    &mut module_properties,
                );
                let obligation_timings = self.drain_obligation_timings();
                let Some(result) = result.transpose() else {
                    if filter.is_some() {
                        report.add_result(label, VerificationResult::NoObligations);
                    }
                    continue;
                };
                let elapsed = start_time.elapsed();
                self.budget_tracker.add_time(elapsed, label.clone());

                if !obligation_timings.is_empty() {
                    report.add_obligation_timings(label.clone(), obligation_timings);
                }

                let verdict = match result {
                    Ok(proof) => VerificationResult::Proved {
                        elapsed: proof.cost.duration,
                    },
                    Err(error) => {
                        let (_, verdict) = error.classify(label.as_str(), elapsed, timeout);
                        verdict
                    }
                };
                report.add_result(label, verdict);
            }
        }
        for item in ordered {

            // Verify theorems, lemmas, and corollaries
            let (thm, kind_name) = match &item.kind {
                ItemKind::Axiom(axiom) => {
                    let opts = self.session.options();
                    let is_strict = opts.is_release()
                        || matches!(
                            opts.verify_strategy,
                            crate::options::VerifyStrategy::Thorough
                                | crate::options::VerifyStrategy::Certified
                        );
                    let is_kernel_bridge = axiom
                        .attributes
                        .iter()
                        .any(|a| a.is_named("kernel_discharge") || a.is_named("audit_anchor"));
                    if is_strict && !is_kernel_bridge {
                        let violations =
                            verum_verification::contract_honesty::check_axiom_honesty(axiom);
                        if let Some(first) = violations.first() {
                            let reason = format!(
                                "[{}] {} (clause: {})",
                                first.rule.code(),
                                first.message.as_str(),
                                first.clause_text.as_str()
                            );
                            report.add_result(
                                format!("axiom {}", axiom.name).into(),
                                VerificationResult::OpenObligation {
                                    status: OpenObligation::Unproved,
                                    diagnostic: reason.to_text(),
                                    elapsed: Duration::ZERO,
                                },
                            );
                            continue;
                        }
                    }
                    report.add_result(
                        format!("axiom {}", axiom.name).into(),
                        VerificationResult::Theorem {
                            evidence: ProofEvidence::Assumed,
                            elapsed: Duration::ZERO,
                        },
                    );
                    continue;
                }
                ItemKind::Theorem(t) => (t, "theorem"),
                ItemKind::Lemma(t) => (t, "lemma"),
                ItemKind::Corollary(t) => (t, "corollary"),
                _ => continue,
            };

            debug!(
                "Verifying {} '{}' ({} requires, {} ensures)",
                kind_name,
                thm.name,
                thm.requires.len(),
                thm.ensures.len()
            );

            // Check budget before starting
            if self.budget_tracker.should_stop() {
                report.add_result(
                    format!("{} {}", kind_name, thm.name).to_text(),
                    VerificationResult::Skipped,
                );
                continue;
            }

            let result = self.verify_theorem(
                thm,
                module,
                mounted,
                &mounted_fns,
                kind_name,
                timeout,
                &theorem_alias_map,
                &module_hints,
                &reflection_registry,
                &callee_signatures_for_module,
                &reflection_env.record_fields,
                &variant_facts,
                &reflection_env.positional,
            );

            if matches!(
                &result,
                VerificationResult::Theorem {
                    evidence: ProofEvidence::TacticDischarge,
                    ..
                }
            ) {
                proof_dependencies::insert_theorem(&mut module_hints, thm, &theorem_alias_map, &variants);
            }

            // Note: Profiler is not used for theorem verification (different result type)

            // Track time spent
            match &result {
                VerificationResult::Theorem { elapsed, .. }
                | VerificationResult::Proved { elapsed }
                | VerificationResult::OpenObligation { elapsed, .. }
                | VerificationResult::Failed { elapsed, .. } => {
                    self.budget_tracker
                        .add_time(*elapsed, thm.name.as_str().to_text());
                }
                VerificationResult::Timeout { elapsed, .. } => {
                    self.budget_tracker
                        .add_time(*elapsed, thm.name.as_str().to_text());
                }
                _ => {}
            }

            report.add_result(format!("{} {}", kind_name, thm.name).to_text(), result);
        }

        if let Some(name) = filter
            && report.results.is_empty()
        {
            anyhow::bail!("Unknown verification target `{name}`");
        }
        Ok(report)
    }

    /// Verify a theorem/lemma/corollary using the proof verification engine
    ///
    /// This verifies:
    /// 1. The proposition is well-formed
    /// 2. The proof body (if present) correctly proves the proposition
    /// 3. Preconditions (requires clauses) and postconditions (ensures clauses)
    fn verify_theorem(
        &self,
        theorem: &TheoremDecl,
        module: &Module,
        mounted: &verum_smt::source_words::MountedTypes<'_>,
        mounted_fns: &verum_smt::source_words::MountedFunctions<'_>,
        kind_name: &str,
        timeout: Duration,
        alias_map: &std::collections::HashMap<Text, Vec<Expr>>,
        module_hints: &verum_smt::proof_search::HintsDatabase,
        reflection_registry: &verum_smt::refinement_reflection::RefinementReflectionRegistry,
        callee_signatures_for_module: &[(Text, Vec<Text>, Text)],
        record_layouts: &std::collections::HashMap<
            String,
            std::collections::HashMap<String, (String, Option<String>)>,
        >,
        variant_facts: &crate::phases::proof_verification::ProofVariants,
        positional_layouts: &std::collections::HashMap<String, Vec<(String, Option<String>)>>,
    ) -> VerificationResult {
        let start = Instant::now();

        // A missing body contributes an assumption to the report.
        if theorem.proof.is_none() {
            info!(
                "{} '{}' accepted as axiom (no proof body)",
                kind_name, theorem.name
            );
            return VerificationResult::Theorem {
                evidence: ProofEvidence::Assumed,
                elapsed: start.elapsed(),
            };
        }

        // Create SMT context for proof verification
        let smt_config = ContextConfig {
            timeout: Some(timeout),
            ..Default::default()
        };
        let smt_ctx = SmtContext::with_config(smt_config);

        // Create proof search engine seeded with this module's lemmas so
        // `apply <name>` dispatches to siblings declared in the same file.
        let mut proof_engine = ProofSearchEngine::with_hints(module_hints.clone());

        // Honour the user-configured SMT timeout on the proof search
        // engine. `ProofSearchEngine::with_hints` defaults to 5s
        // (proof_search.rs:2349); the SmtContext above (line 548) gets
        // the configured timeout via `ContextConfig.timeout`, but the
        // proof-search engine's own internal timeout (consulted at
        // depth-bounded search entry points) silently used 5s
        // regardless. Mirror the same fix as the pipeline.rs site
        // (commit 8a80b1ea) so verify_cmd's per-theorem proof-search
        // also honours `--smt-timeout`.
        proof_engine.set_timeout(timeout);

        // Install the pre-built refinement-reflection registry so SMT
        // queries can unfold calls to user-defined pure functions.
        if !reflection_registry.is_empty() {
            proof_engine.set_reflection_registry(reflection_registry.clone());
        }

        // Register sort signatures for every module function — even
        // those without a body or those that `try_reflect_function`
        // rejected. Without this, calls to Bool-returning declared
        // functions translate as Int-UFs and goals like
        //  theorem t(): exists p: Nat. is_prime(p)
        // fail with "exists body must be a boolean expression".
        for (name, ps, r) in callee_signatures_for_module {
            proof_engine.register_callee_signature(name.clone(), ps.clone(), r.clone());
        }

        // Record layouts, from the same module scan the reflection
        // env uses. A goal that projects a record field needs the
        // field's declared sort; without it every field translated as
        // an Int constant, so a `Bool` field could not be stated as a
        // proposition at all, and the goal side named the field
        // differently from the reflection side so the two never met.
        // The theorem's own parameters. The SORT is registered for a
        // type whose SHAPE is known — one with a record layout — and the
        // TYPE NAME wherever there is one, for member access to resolve
        // a layout against.
        //
        // Narrow on purpose. Giving every unrecognised type name its own
        // sort made `theorem add_zero_right(n: Nat): n + 0 == n`
        // ill-typed, and a bare type parameter `T` broke every
        // comparison the same way; both were measured (T0901).
        //
        // A DECLARED SHAPE is a record layout or a variant's constructor
        // list — the two things this module actually knows about a named
        // type. Only records counted at first, so a theorem parameter
        // typed as a variant kept the `Int` default while the predicate
        // it was passed to was declared over the variant's own sort, and
        // the application was refused as an "unsupported argument sort".
        // The registry's `verify_accepts_exactly_agreeing_evidence`,
        // whose fifth parameter is an `AuthorityRole`, could not be
        // stated at all for that reason.
        for p in &theorem.params {
            if let verum_ast::decl::FunctionParamKind::Regular { pattern, ty, .. } = &p.kind
                && let verum_ast::pattern::PatternKind::Ident { name, .. } = &pattern.kind
            {
                // Registered unconditionally: `declared_sort_of`
                // already answers `Int` for a type whose shape is
                // unknown, and Int is what the translator would have
                // defaulted to anyway — so writing it down changes
                // nothing except that the sort now has ONE source.
                let (sort_name, type_name) =
                    declared_sort_of(ty, record_layouts, &variant_facts.types, positional_layouts);
                proof_engine.register_value_sort(name.name.clone(), sort_name);
                if let Some(tn) = type_name {
                    proof_engine
                        .register_value_type(name.name.clone(), Text::from(tn.as_str()));
                }
            }
        }

        for (type_name, fields) in record_layouts.iter() {
            proof_engine.register_record_type(Text::from(type_name.as_str()), fields.clone());
        }
        for (type_name, positions) in positional_layouts.iter() {
            proof_engine.register_positional_type(
                Text::from(type_name.as_str()),
                positions.iter().map(|(s, _)| s.clone()).collect(),
            );
        }

        variant_facts.register_theorems(&mut proof_engine);

        // Determine anti-reward-hacking & admit policy for this theorem.
        let opts = self.session.options();
        let is_strict = opts.is_release()
            || matches!(
                opts.verify_strategy,
                crate::options::VerifyStrategy::Thorough
                    | crate::options::VerifyStrategy::Certified
            );
        let is_draft = opts
            .cfg_features
            .iter()
            .any(|f| matches!(f.as_str(), "draft" | "allow_admits"))
            || opts
                .cfg_custom
                .iter()
                .any(|(k, v)| k.as_str() == "proof_mode" && v.as_str() == "draft")
            || crate::phases::proof_verification::has_draft_admit_attribute(
                module.attributes.as_slice(),
            )
            || crate::phases::proof_verification::has_draft_admit_attribute(
                theorem.attributes.as_slice(),
            );
        let policy = if is_strict && !is_draft {
            crate::phases::proof_verification::ProofVerificationPolicy::strict()
        } else if is_strict && is_draft {
            crate::phases::proof_verification::ProofVerificationPolicy {
                allow_admits: true,
                ..crate::phases::proof_verification::ProofVerificationPolicy::strict()
            }
        } else {
            crate::phases::proof_verification::ProofVerificationPolicy::draft()
        };

        // Run the full proof verification pipeline under the active honesty/admit policy.
        match crate::phases::proof_verification::verify_proof_body_with_policy_and_functions(
            &mut proof_engine,
            &smt_ctx,
            theorem,
            alias_map,
            None,
            Some(module),
            mounted,
            mounted_fns,
            policy,
        ) {
            ProofVerificationResult::Verified(cert) => {
                let has_incomplete = cert.has_incomplete_steps();
                info!(
                    "{} '{}' verified ({} steps, {:.1}ms){}",
                    kind_name,
                    theorem.name,
                    cert.steps.len(),
                    cert.total_duration.as_secs_f64() * 1000.0,
                    if has_incomplete {
                        " [incomplete: uses admit/sorry]"
                    } else {
                        ""
                    }
                );
                VerificationResult::Theorem {
                    evidence: cert.evidence,
                    elapsed: start.elapsed(),
                }
            }
            ProofVerificationResult::Failed { kind, unproved, .. } => {
                let error_msg = if let Some(first) = unproved.first() {
                    let mut msg = format!("unproved goal: {}", first.goal);
                    if !first.suggestions.is_empty() {
                        msg.push_str(&format!(
                            " (hint: {})",
                            first
                                .suggestions
                                .iter()
                                .next()
                                .map(|s| s.as_str())
                                .unwrap_or("")
                        ));
                    }
                    msg
                } else {
                    "proof verification failed".to_string()
                };

                warn!(
                    "{} '{}' verification failed: {} unproved goal(s)",
                    kind_name,
                    theorem.name,
                    unproved.len()
                );

                VerificationResult::obligation_failure(kind, error_msg.to_text(), start.elapsed(), timeout)
            }
        }
    }

    /// Verify a single function using Z3 SMT solver
    ///
    /// This performs real verification of:
    /// 1. Preconditions (requires clauses) - must be satisfiable
    /// 2. Postconditions (ensures clauses) - must hold given preconditions
    /// 3. Refinement types in parameters and return type
    fn verify_function(
        &self,
        module: &Module,
        func: &FunctionDecl,
        source_values: &SourceValues,
        timeout: Duration,
        alias_map: &std::collections::HashMap<Text, Vec<Expr>>,
        param_alias_map: &std::collections::HashMap<Text, Vec<Expr>>,
        record_inline_refinements: &std::collections::HashMap<Text, Vec<Expr>>,
        alias_bases: &std::collections::HashMap<Text, Type>,
        record_fields: &std::collections::HashMap<Text, Vec<(Text, Text)>>,
        record_layouts: &std::collections::HashMap<
            String,
            std::collections::HashMap<String, (String, Option<String>)>,
        >,
        verified_record_returners: &std::collections::HashMap<Text, Text>,
        reflection_registry: &verum_smt::refinement_reflection::RefinementReflectionRegistry,
        callee_signatures_for_module: &[(Text, Vec<Text>, Text)],
        contract_table: &verum_verification::SymbolTable,
        variant_registry: &[(Text, List<Text>)],
        module_properties: &mut verum_types::computational_properties::PropertyInferrer,
    ) -> Result<Maybe<verum_smt::ProofResult>, VerifyError> {
        self.verify_function_in_scope(
            module,
            func,
            None,
            &[],
            false,
            source_values,
            timeout,
            alias_map,
            param_alias_map,
            record_inline_refinements,
            alias_bases,
            record_fields,
            record_layouts,
            verified_record_returners,
            reflection_registry,
            callee_signatures_for_module,
            contract_table,
            variant_registry,
            module_properties,
        )
    }

    fn verify_function_in_scope(
        &self,
        module: &Module,
        func: &FunctionDecl,
        self_ty: Option<&Type>,
        owner_generics: &[verum_ast::ty::GenericParam],
        is_abstract_protocol_method: bool,
        source_values: &SourceValues,
        timeout: Duration,
        alias_map: &std::collections::HashMap<Text, Vec<Expr>>,
        param_alias_map: &std::collections::HashMap<Text, Vec<Expr>>,
        record_inline_refinements: &std::collections::HashMap<Text, Vec<Expr>>,
        alias_bases: &std::collections::HashMap<Text, Type>,
        record_fields: &std::collections::HashMap<Text, Vec<(Text, Text)>>,
        record_layouts: &std::collections::HashMap<
            String,
            std::collections::HashMap<String, (String, Option<String>)>,
        >,
        verified_record_returners: &std::collections::HashMap<Text, Text>,
        reflection_registry: &verum_smt::refinement_reflection::RefinementReflectionRegistry,
        callee_signatures_for_module: &[(Text, Vec<Text>, Text)],
        contract_table: &verum_verification::SymbolTable,
        variant_registry: &[(Text, List<Text>)],
        module_properties: &mut verum_types::computational_properties::PropertyInferrer,
    ) -> Result<Maybe<verum_smt::ProofResult>, VerifyError> {
        let start = Instant::now();
        let has_self_param = func
            .params
            .iter()
            .any(|p| !matches!(p.kind, FunctionParamKind::Regular { .. }));
        let effective_return_type: Option<Type> = match (&func.return_type, self_ty) {
            (Some(ret_ty), Some(st)) => Some(substitute_self_type(ret_ty, st, 0)),
            (Some(ret_ty), None) => Some(ret_ty.clone()),
            (None, _) => None,
        };

        // Check if function has any verifiable content.
        // The alias-map catches refinements that arrive through a named
        // type alias (`type PageNo is Int where |n| { n >= 1 };`) so
        // functions taking `p: PageNo` get the implicit `n >= 1`
        // precondition without repeating it in a `requires` clause.
        let has_requires = !func.requires.is_empty();
        let has_ensures = !func.ensures.is_empty();

        // Anti-reward-hacking contract honesty gate (`ARH-001..004`) on function
        // `requires`/`ensures` clauses before any SMT work or short-circuit.
        if has_requires || has_ensures {
            let honesty_violations =
                verum_verification::contract_honesty::check_ast_contract_honesty(
                    func.requires.as_slice(),
                    func.ensures.as_slice(),
                );
            if let Some(first) = honesty_violations.first() {
                let mut suggestions = List::new();
                suggestions.push(Text::from(format!(
                    "Offending clause ({}): {}",
                    first.rule.tag(),
                    first.clause_text.as_str()
                )));
                return Err(VerifyError::Existing(VerificationError::CannotProve {
                    constraint: Text::from(format!(
                        "[{}] {}",
                        first.rule.code(),
                        first.message.as_str()
                    )),
                    counterexample: None,
                    cost: verum_smt::VerificationCost::new(
                        func.name.as_str().into(),
                        start.elapsed(),
                        false,
                    ),
                    suggestions,
                }));
            }
        }
        let has_refined_self = has_self_param
            && self_ty.is_some_and(|st| self.type_has_refinement_with_aliases(st, param_alias_map));
        let has_refined_params =
            self.has_refinement_types_in_params_with_aliases(func, param_alias_map)
                || has_refined_self;
        let constructs_record_return = body_constructs_record_literal(&func.body);
        let return_refinement_map = if constructs_record_return {
            param_alias_map
        } else {
            alias_map
        };
        let has_refined_return =
            self.has_refinement_type_with_aliases(&effective_return_type, return_refinement_map);

        // Synthesise implicit `requires` clauses from alias-wrapped and
        // inline-record refinements on parameters (and `self` when verifying
        // a method on a refined owner type such as `ValidFd`, `Z3`, or `BitVec`).
        let mut implicit_requires =
            self.synthesize_alias_refinement_requires(func, param_alias_map, record_fields);
        if has_self_param && let Some(st) = self_ty {
            self.append_alias_refinement_requires_for_binding(
                "self",
                st,
                param_alias_map,
                record_fields,
                &mut implicit_requires,
            );
        }
        // Refined meta-generic parameters on the enclosing `implement<...>`
        // or `protocol<...>` (e.g. `D: meta USize{D > 0}`) contribute their
        // predicates as preconditions for methods in that scope.
        let mut owner_meta_bindings: Vec<(Text, Type)> = Vec::new();
        for gp in owner_generics.iter().chain(func.generics.iter()) {
            if let verum_ast::ty::GenericParamKind::Meta { name, ty, .. } = &gp.kind {
                if let TypeKind::Refined { base, predicate } = &ty.kind {
                    let subst_ident = verum_ast::ty::Ident::new(name.as_str(), predicate.expr.span);
                    let subs: Vec<(Text, verum_ast::ty::Ident)> = match &predicate.binding {
                        Some(b) => vec![(b.name.clone(), subst_ident)],
                        None => vec![
                            (Text::from("it"), subst_ident.clone()),
                            (Text::from("self"), subst_ident),
                        ],
                    };
                    implicit_requires.push(
                        crate::phases::proof_verification::substitute_ident(&predicate.expr, &subs),
                    );
                    owner_meta_bindings.push((name.name.clone(), (**base).clone()));
                } else {
                    owner_meta_bindings.push((name.name.clone(), ty.clone()));
                }
            }
        }
        let has_implicit_requires = !implicit_requires.is_empty();

        // Certified strategy: run the proof kernel's K-rule recheck
        // over the function's refinement surface BEFORE any SMT.
        // A kernel formation error is a hard failure no SMT proof
        // can recover (same short-circuit contract as
        // `SmtVerificationPass`). (T0671)
        let strategy = self.session.options().verify_strategy;
        if strategy.kernel_recheck() {
            for (label, outcome) in
                verum_verification::KernelRecheck::recheck_function(func).iter()
            {
                if let Err(err) = outcome {
                    return Err(VerifyError::Existing(VerificationError::CannotProve {
                        constraint: Text::from(format!(
                            "kernel recheck rejected {}: {}",
                            label.as_str(),
                            err
                        )),
                        counterexample: None,
                        cost: verum_smt::VerificationCost::new(
                            func.name.as_str().into(),
                            start.elapsed(),
                            false,
                        ),
                        suggestions: List::new(),
                    }));
                }
            }
        }

        // Body obligations (Step 3): wp-woven call-site
        // preconditions, division guards, bounds checks, and the
        // loop-invariant family. Generated for EVERY function —
        // a caller with no contracts of its own still has to honour
        // its callees' preconditions; the pre-fix short-circuit
        // below returned "no_verification"-Proved without ever
        // looking at the body, which is how `divide(10, 0)` against
        // `requires b != 0` verified (T0657). Generation is pure
        // formula construction (no solver), so doing it before the
        // short-circuit costs nothing measurable.
        //
        // Under `--mode=thorough|certified` termination obligations
        // are MANDATORY for every loop (T0671); per-function
        // `@verify(thorough|certified)` attributes force the same
        // inside the generator regardless of the session strategy.
        let mut body_vcgen = verum_verification::VCGenerator::new()
            .with_mandatory_termination(strategy.mandatory_termination())
            .with_self_type(self_ty)
            .with_owner_generics(owner_generics)
            .with_symbol_table(contract_table.clone());
        let func_with_implicit;
        let func_for_body_vc = if implicit_requires.is_empty() {
            func
        } else {
            let mut cloned = func.clone();
            cloned.requires.extend(implicit_requires.iter().cloned());
            func_with_implicit = cloned;
            &func_with_implicit
        };
        let mut body_vcs = body_vcgen.generate_body_obligation_vcs(func_for_body_vc);
        let has_body_obligations = !body_vcs.is_empty();

        if !has_requires
            && !has_ensures
            && !has_refined_params
            && !has_refined_return
            && !has_implicit_requires
            && !has_body_obligations
        {
            return Ok(None);
        }

        // Inline refinement predicates on parameters flow in here too:
        // `fn foo(x: Int { self > 0 })` should see `x > 0` as a
        // hypothesis during postcondition verification. The theorem
        // path uses `refinement_hypotheses_from_params` — reuse the
        // same helper (the alias_map is already the correct shape) so
        // inline + nominal refinements are handled uniformly.
        let inline_refinement_requires =
            crate::phases::proof_verification::refinement_hypotheses_from_params(
                &func.params,
                param_alias_map,
            );

        // Build the effective requires list — declared + alias-implicit
        // + inline refinement predicates.
        let effective_requires: List<Expr> = {
            let mut list = List::new();
            for e in &func.requires {
                list.push(e.clone());
            }
            for e in &implicit_requires {
                list.push(e.clone());
            }
            for e in &inline_refinement_requires {
                list.push(e.clone());
            }
            list
        };

        // Zero milliseconds means unlimited to Z3.
        if timeout.as_millis() == 0 {
            return Err(VerifyError::Stopped(
                SolverStop::Timeout,
                func.name.as_str().into(),
            ));
        }
        // Create Z3 context with timeout
        let config = ContextConfig {
            timeout: Some(timeout),
            ..Default::default()
        };
        let ctx = SmtContext::with_config(config);

        // Create translator for AST -> Z3 conversion
        let mut translator = Translator::new(&ctx);

        // Return-type refinement → implicit `ensures` (T0678). The
        // validity claim of `fn foo(n: Int) -> Int{P} { body }` is
        // "the RETURNED VALUE satisfies P" — exactly a postcondition
        // with the predicate's binder rewritten to `result`. A
        // previous revision left this as a comment asserting the
        // synthesis had happened elsewhere; nothing synthesized it,
        // so a refined-return-only function skipped Step 1 (no
        // requires), skipped Step 2 (no ensures), and returned
        // "Proved in 0.00s" unconditionally. Constant predicates were
        // saved upstream by the type checker's static evaluation
        // (E500), which is why exactly the parameter-referencing
        // predicates — the ones only SMT can decide — escaped as
        // false "Proved". The check pipeline rejected the same
        // programs, inverting the trust order between `check` and
        // `verify`.
        let implicit_return_ensures =
            self.synthesize_return_refinement_ensures(&effective_return_type, return_refinement_map);
        let _ = record_inline_refinements;

        let effective_ensures: List<Expr> = func
            .ensures
            .iter()
            .cloned()
            .chain(implicit_return_ensures.iter().cloned())
            .collect();
        source_values.bind(
            func,
            effective_requires.iter().chain(&effective_ensures),
            &mut translator,
            &mut body_vcs,
        )?;

        // THE SAME VARIANTS THE OTHER TWO REGISTRIES GET.
        //
        // `variant_registry` is already pushed into the reflection
        // registry and into `ProofSearchEngine`. This translator — the
        // one that binds `result` to the function body — was the third
        // consumer and nobody told it, so a variant CONSTANT fell to the
        // Int default while a variant-typed PARAMETER correctly carried
        // its opaque sort. The arm test a `match` builds is an equality
        // between exactly those two:
        //
        //     incompatible types for binary operation ==
        //         (left is Verum!K, right is Int)
        //
        // The equality could not be built, so `translate_match` failed,
        // so the body→result binding was skipped, so `result` was a free
        // constant and every refined return over a `match` reported a
        // counterexample that named no cause (T0914). Three registries
        // for one fact; two of them were fed.
        for (tname, ctors) in variant_registry {
            let ctor_names: Vec<String> =
                ctors.iter().map(|c| c.as_str().to_string()).collect();
            translator.register_variant_type(tname.as_str(), ctor_names);
        }

        // Register declared record layouts so field accesses like
        // `result.min_confidence >= 0.0` (Float -> Real) and
        // `self.format` (`FormatId` alias -> Text -> String) carry their
        // declared SMT sort instead of falling back to Int.
        for (tname, fields) in record_layouts {
            let mut resolved_fields = std::collections::HashMap::with_capacity(fields.len());
            for (fname, (sort_name, field_ty_name)) in fields {
                let resolved_sort = if let Some(ftn) = field_ty_name.as_deref()
                    && let Some(base_ty) = alias_bases.get(&Text::from(ftn))
                {
                    verum_smt::expr_to_smtlib::type_to_sort_and_name(base_ty).0
                } else {
                    sort_name.clone()
                };
                resolved_fields.insert(fname.clone(), (resolved_sort, field_ty_name.clone()));
            }
            translator.register_record_type(tname.as_str(), resolved_fields);
        }

        // Bind `self` when verifying a method inside an `implement` block.
        if has_self_param && let Some(st) = self_ty {
            let unwrapped_st = unwrap_reference_type(st);
            let resolved_self: Option<Type> = match &unwrapped_st.kind {
                TypeKind::Path(path) => path
                    .as_ident()
                    .and_then(|id| alias_bases.get(&id.name))
                    .cloned(),
                _ => None,
            };
            let effective_self_ty = resolved_self.as_ref().unwrap_or(unwrapped_st);
            if let Ok(z3_self) = translator.create_var("self", effective_self_ty) {
                translator.bind(Text::from("self"), z3_self);
            }
            if let Some(rec_name) = known_record_type_name(effective_self_ty, record_layouts) {
                translator.register_value_type("self", rec_name.as_str());
            }
        }
        // Bind enclosing meta-generic parameters (e.g. `D: meta USize{D > 0}`).
        for (meta_name, meta_ty) in &owner_meta_bindings {
            if let Ok(z3_meta) = translator.create_var(meta_name.as_str(), meta_ty) {
                translator.bind(meta_name.clone(), z3_meta);
            }
        }

        // Bind function parameters as Z3 variables
        for param in &func.params {
            if let FunctionParamKind::Regular { pattern, ty, .. } = &param.kind {
                if let Some(name) = self.extract_param_name(pattern) {
                    // A NAMED refinement is unwrapped to what it IS, for
                    // the same reason the return type is: the hypothesis
                    // `synthesize_alias_refinement_requires` states
                    // speaks about the underlying value, and a parameter
                    // declared at the alias's opaque sort cannot be
                    // compared to an integer (T0964).
                    let unwrapped_ty = unwrap_reference_type(ty);
                    let resolved: Option<Type> = match &unwrapped_ty.kind {
                        TypeKind::Path(path) => path
                            .as_ident()
                            .and_then(|id| alias_bases.get(&id.name))
                            .cloned(),
                        _ => None,
                    };
                    let effective_ty: &Type = resolved.as_ref().unwrap_or(unwrapped_ty);
                    if let Ok(z3_var) = translator.create_var(name.as_str(), effective_ty) {
                        translator.bind(name.clone(), z3_var);
                    }
                    if let Some(rec_name) = known_record_type_name(effective_ty, record_layouts) {
                        translator.register_value_type(name.as_str(), rec_name.as_str());
                    }
                }
            }
        }

        // Reflection registry + module-level callee signatures wired
        // identically to the theorem-path (verify_theorem above).
        //

        // Theorem-path (`ProofSearchEngine::set_reflection_registry`
        // + `register_callee_signature`) routes these into the same
        // translator API. Function-path calls the translator API
        // directly — no engine wrapper is needed because function
        // verification is a single SMT query, not a structured proof.
        //

        // For every `@logic` function in the module, the translator
        // now knows both the sort signature AND the SMT-LIB defining
        // block, so calls like `safe_div(a, b)` unfold their body
        // during solve — instead of becoming an opaque Int-returning
        // UF symbol that defeats any non-trivial postcondition.
        //

        // Body-less or unreflected functions still get their sort
        // signature registered, so Bool-returning declared-only
        // functions (e.g. `fn is_prime(n: Int) -> Bool;`) translate
        // to Bool-sorted UFs instead of the Int default, which was
        // making `exists n: Nat. is_prime(n)`-style ensures clauses
        // fail with "exists body must be a boolean expression."
        //

        // Pinned by:
        //  vcs/specs/L1-core/verification_phase/reflection_function_level.vr
        for rf in reflection_registry.iter() {
            let param_sorts: Vec<String> = rf
                .parameter_sorts
                .iter()
                .map(|s| s.as_str().to_string())
                .collect();
            translator.register_callee_signature(
                rf.name.as_str(),
                param_sorts,
                rf.return_sort.as_str().to_string(),
            );
        }
        for (name, ps, r) in callee_signatures_for_module {
            let param_sorts: Vec<String> = ps.iter().map(|s| s.as_str().to_string()).collect();
            translator.register_callee_signature(
                name.as_str(),
                param_sorts,
                r.as_str().to_string(),
            );
        }

        // Step 1: Verify preconditions are satisfiable (not contradictory)
        if !effective_requires.is_empty() {
            let _timer = self.time_obligation(|| "precondition".into());
            self.verify_preconditions(&ctx, &mut translator, &effective_requires)?;
            debug!("Preconditions verified for {}", func.name);
        }

        // Step 2: Verify postconditions hold given preconditions. Also
        // pass the function body so `result` gets a proper Z3 binding:
        // for expression-body / block-with-tail-expr functions we assert
        // `result == body` so the SMT can check ensures against the actual
        // return value rather than an unconstrained fresh variable.
        //
        // Declared `ensures` and the return-refinement's implicit
        // ensures run through the SAME pipeline — the body→result
        // binding is what makes the obligation non-vacuous.
        if !effective_ensures.is_empty() {
            // Per-ensures timings are recorded inside
            // verify_postconditions (one row per clause),
            // so no aggregate "postcondition" record here —
            // that would double-count when a function has
            // multiple ensures clauses.
            // Bind `result` in the TRANSLATOR with the sort of the
            // declared return type (Refined unwraps to its base) so
            // the ensures-side `result` and the solver-side
            // body-equality constant agree. Without this, `result`
            // fell to the translator's Int default and every
            // Float-returning refined function died in translation
            // ("incompatible types for binary operation").
            let mut return_record_name: Option<String> = None;
            if let Some(ret_ty) = &effective_return_type {
                let unwrapped_ret = unwrap_reference_type(ret_ty);
                let resolved: Option<Type> = match &unwrapped_ret.kind {
                    TypeKind::Path(path) => path
                        .as_ident()
                        .and_then(|id| alias_bases.get(&id.name))
                        .cloned(),
                    _ => None,
                };
                let base_ty: &Type = match (&resolved, &unwrapped_ret.kind) {
                    (Some(b), _) => b,
                    (None, TypeKind::Refined { base, .. }) => base,
                    _ => unwrapped_ret,
                };
                if let Ok(z3_result) = translator.create_var("result", base_ty) {
                    translator.bind(Text::from("result"), z3_result);
                }
                if let Some(rec_name) = known_record_type_name(base_ty, record_layouts) {
                    translator.register_value_type("result", rec_name.as_str());
                    return_record_name = Some(rec_name);
                }
            }

            if is_abstract_protocol_method || is_audited_ieee_sqrt_intrinsic(func) {
                let _timer = self.time_obligation(|| "protocol realizability".into());
                self.verify_protocol_contract_realizable(
                    &ctx,
                    &mut translator,
                    &effective_requires,
                    &effective_ensures,
                    reflection_registry,
                )?;
                debug!("Protocol contract realizability verified for {}", func.name);
            } else {
                let props = module_properties.infer_function_decl(func);
                let body_for_binding = match () {
                    _ if !determines_result_with_local_mut(func, &props) => {
                        tracing::debug!(
                            "verify: `{}` gets no body binding — its result is not a function of its arguments ({:?})",
                            func.name,
                            props
                        );
                        verum_common::Maybe::None
                    }
                    _ => func.body.as_ref(),
                };

                let post_result = self.verify_postconditions(
                    module,
                    func,
                    &ctx,
                    &mut translator,
                    &effective_requires,
                    &effective_ensures,
                    &implicit_return_ensures,
                    return_record_name.as_deref(),
                    verified_record_returners,
                    alias_map,
                    contract_table,
                    body_for_binding,
                    timeout,
                    reflection_registry,
                );
                if let Err(orig_err) = post_result {
                    if body_has_explicit_loop_invariant(&func.body) {
                        // Explicit Hoare loop-invariant postcondition proof:
                        // generate init + preservation + exit VCs for the
                        // function's effective requires/ensures and discharge
                        // them through the Hoare Z3 backend.
                        let mut hoare_func = func.clone();
                        hoare_func.requires = effective_requires.clone();
                        hoare_func.ensures = effective_ensures.clone();
                        let mut hoare_vcgen = verum_verification::VCGenerator::new()
                            .with_mandatory_termination(strategy.mandatory_termination())
                            .with_self_type(self_ty)
                            .with_owner_generics(owner_generics)
                            .with_symbol_table(contract_table.clone());
                        let hoare_vcs = hoare_vcgen.generate_vcs(&hoare_func);
                        if !hoare_vcs.is_empty()
                            && self
                                .verify_body_obligations(
                                    &hoare_vcgen,
                                    &hoare_vcs,
                                    &hoare_func,
                                    timeout,
                                    start,
                                )
                                .is_ok()
                        {
                            debug!(
                                "Postconditions verified via Hoare loop invariant for {}",
                                func.name
                            );
                        } else {
                            return Err(orig_err);
                        }
                    } else {
                        return Err(orig_err);
                    }
                }
                debug!("Postconditions verified for {}", func.name);
            }
        }

        // Parameter refinement predicates have already been added to
        // `effective_requires` above (via `refinement_hypotheses_from_params`
        // and `synthesize_alias_refinement_requires`), so they are now
        // visible as SMT hypotheses during the postcondition check.
        //

        // The obsolete "step 3" used to call `verify_refinement(ty, None)`
        // on each refined parameter, but with `value_expr = None` that
        // asserts "the predicate holds for some/all unconstrained value"
        // which is nonsense for a type-level declaration (an
        // `Int { self >= 0 }` type doesn't claim every Int is ≥ 0).
        // The real obligation — "call sites pass values that satisfy
        // the refinement" — belongs at call sites, not inside the
        // callee, and type-checking handles it via standard refinement
        // subtyping.
        //

        // Removing the standalone parameter-refinement check silences a
        // cascade of spurious counterexamples for every refined-param
        // function without losing any soundness: the predicate is still
        // the postcondition hypothesis.

        // Step 3: discharge the body obligations generated above —
        // `P => wp(body, true)` with every call-site precondition,
        // division guard and bounds check woven in as a labeled
        // conjunct, plus the loop-invariant side family. One solver
        // query per VC; a Sat model is re-evaluated per label so the
        // failure names the exact obligation, not just "the body".
        if has_body_obligations {
            let _timer = self.time_obligation(|| "body obligations".into());
            self.verify_body_obligations(&body_vcgen, &body_vcs, func, timeout, start)?;
            debug!("Body obligations verified for {}", func.name);
        }

        // All checks passed - create proof result with cost tracking
        let cost = verum_smt::VerificationCost::new(
            func.name.as_str().into(),
            start.elapsed(),
            true, // succeeded
        );

        Ok(Some(verum_smt::ProofResult::new(cost)))
    }

    /// Step 3 worker: discharge wp-generated body-obligation VCs
    /// through the Hoare Z3 backend, translating a failure into the
    /// same `CannotProve`/`Timeout` surface Steps 1-2 use.
    fn verify_body_obligations(
        &self,
        body_vcgen: &verum_verification::VCGenerator,
        body_vcs: &verum_common::List<verum_verification::VerificationCondition>,
        func: &FunctionDecl,
        timeout: Duration,
        fn_start: Instant,
    ) -> Result<(), VerifyError> {
        // A fresh context per function keeps solver state disjoint
        // from the Steps 1-2 context (different translator, different
        // variable universe).
        let config = ContextConfig {
            timeout: Some(timeout),
            ..Default::default()
        };
        let body_ctx = SmtContext::with_config(config);
        let verifier = verum_verification::HoareZ3Verifier::new(&body_ctx)
            .with_timeout(timeout.as_millis().min(u32::MAX as u128) as u32);

        let record = |duration: Duration| {
            let (count, elapsed) = self.body_queries.get();
            self.body_queries.set((count + 1, elapsed + duration));
        };
        let observer = self.profiler.is_some().then_some(&record as &dyn Fn(Duration));

        for vc in body_vcs.iter() {
            // Trivial formulas were already skipped at generation;
            // simplify() here catches the loop-family VCs that are
            // pushed unsimplified.
            let formula = vc.formula.simplify();
            if formula == verum_verification::Formula::True {
                continue;
            }

            let outcome = match verifier.verify_labeled_formula_observed(&formula, observer) {
                Ok(o) => o,
                Err(verum_verification::WPError::Unknown { reason, .. }) => {
                    return Err(VerifyError::Stopped(
                        SolverStop::from_z3(Some(reason.as_str())),
                        vc.description.as_str().into(),
                    ));
                }
                Err(error) => {
                    return Err(VerifyError::Stopped(
                        SolverStop::Unknown(error.to_string().into()),
                        vc.description.as_str().into(),
                    ));
                }
            };

            if outcome.valid {
                continue;
            }

            // Blame: name the exact violated obligations when the
            // model pins them; fall back to the VC description.
            let mut blamed: Vec<Text> = Vec::new();
            for label in &outcome.failed_labels {
                if let Some(meta) = body_vcgen.obligation_meta(*label) {
                    blamed.push(Text::from(format!(
                        "{} ({})",
                        meta.message.as_str(),
                        meta.kind.description()
                    )));
                }
            }
            let constraint = if blamed.is_empty() {
                Text::from(vc.description.as_str())
            } else {
                Text::from(blamed.join("; "))
            };

            // Model assignment → structured counterexample, minus
            // the translator's internal fresh terms.
            let mut assignments: verum_common::Map<Text, verum_smt::CounterExampleValue> =
                verum_common::Map::new();
            for (name, value) in outcome.counterexample.iter() {
                if name.as_str().starts_with(verum_verification::vcgen::GENERATED_SYMBOL_PREFIX) {
                    continue;
                }
                let as_str = value.as_str();
                if let Some(ty) = witness::input(func, name) {
                    let diagnostic = |reason: Text| {
                        let span = outcome.failed_labels.iter()
                            .filter_map(|id| body_vcgen.obligation_meta(*id))
                            .find_map(|meta| meta.location.span)
                            .or(vc.source_location.span).unwrap_or(func.span);
                        let loc = self.extract_file_location(span);
                        witness::unresolved(name, &reason, &format!("{loc}:{} ({constraint})", loc.column))
                    };
                    let checked = if let Some(element) = verum_verification::vcgen::slice_element(ty) {
                        Some(witness::slice(element, outcome.array_values.get(name),
                            !outcome.failed_labels.is_empty()).map_err(diagnostic)?)
                    } else {
                        witness::check_number(ty, as_str).map_err(diagnostic)?
                    };
                    if let Some(typed) = checked {
                        assignments.insert(name.clone(), typed);
                        continue;
                    }
                }
                let typed = if let Ok(i) = as_str.parse::<i64>() {
                    verum_smt::CounterExampleValue::Int(i)
                } else if as_str == "true" {
                    verum_smt::CounterExampleValue::Bool(true)
                } else if as_str == "false" {
                    verum_smt::CounterExampleValue::Bool(false)
                } else if let Ok(f) = as_str.parse::<f64>() {
                    verum_smt::CounterExampleValue::Float(f)
                } else {
                    verum_smt::CounterExampleValue::Unknown(value.clone())
                };
                assignments.insert(name.clone(), typed);
            }
            // The constraint text already names the violated
            // obligation ("call to 'divide' requires b != 0"); the
            // display path renders it after "Violates:", so no
            // extra prefix here.
            // WP supplies an empty map if no model was available. Keep
            // the failed obligation, without inventing an assignment.
            let counterexample = (!assignments.is_empty()).then(|| {
                verum_smt::CounterExample::new(assignments, constraint.clone())
            });

            return Err(VerifyError::Existing(VerificationError::CannotProve {
                constraint,
                counterexample,
                cost: verum_smt::VerificationCost::new(
                    func.name.as_str().into(),
                    fn_start.elapsed(),
                    false,
                ),
                suggestions: List::new(),
            }));
        }

        Ok(())
    }

    /// Check if function has any refinement types in parameters
    fn has_refinement_types_in_params(&self, func: &FunctionDecl) -> bool {
        func.params.iter().any(|p| {
            if let FunctionParamKind::Regular { pattern: _, ty, .. } = &p.kind {
                self.type_has_refinement(ty)
            } else {
                false
            }
        })
    }

    /// Same as `has_refinement_types_in_params` but also counts aliases
    /// whose target type contains refinement predicates.
    fn has_refinement_types_in_params_with_aliases(
        &self,
        func: &FunctionDecl,
        alias_map: &std::collections::HashMap<Text, Vec<Expr>>,
    ) -> bool {
        if self.has_refinement_types_in_params(func) {
            return true;
        }
        func.params.iter().any(|p| {
            if let FunctionParamKind::Regular { pattern: _, ty, .. } = &p.kind {
                self.type_has_refinement_with_aliases(ty, alias_map)
            } else {
                false
            }
        })
    }

    /// Same as `has_refinement_type` but also follows name aliases.
    fn has_refinement_type_with_aliases(
        &self,
        ty: &Option<Type>,
        alias_map: &std::collections::HashMap<Text, Vec<Expr>>,
    ) -> bool {
        match ty {
            Some(t) => self.type_has_refinement_with_aliases(t, alias_map),
            None => false,
        }
    }

    /// Recursive variant that treats `TypeKind::Path(Name)` as refined
    /// if the alias chain contains refinement predicates.
    fn type_has_refinement_with_aliases(
        &self,
        ty: &Type,
        alias_map: &std::collections::HashMap<Text, Vec<Expr>>,
    ) -> bool {
        match &ty.kind {
            TypeKind::Refined { .. } => true,
            TypeKind::Path(path) => path
                .as_ident()
                .map(|id| alias_map.contains_key(&id.name))
                .unwrap_or(false),
            TypeKind::Generic { base, args } => {
                self.type_has_refinement_with_aliases(base, alias_map)
                    || args.iter().any(|arg| {
                        if let verum_ast::ty::GenericArg::Type(t) = arg {
                            self.type_has_refinement_with_aliases(t, alias_map)
                        } else {
                            false
                        }
                    })
            }
            TypeKind::Tuple(types) => types
                .iter()
                .any(|t| self.type_has_refinement_with_aliases(t, alias_map)),
            TypeKind::Reference { inner, .. }
            | TypeKind::CheckedReference { inner, .. }
            | TypeKind::UnsafeReference { inner, .. } => {
                self.type_has_refinement_with_aliases(inner, alias_map)
            }
            TypeKind::Function {
                params,
                return_type,
                ..
            } => {
                params
                    .iter()
                    .any(|t| self.type_has_refinement_with_aliases(t, alias_map))
                    || self.type_has_refinement_with_aliases(return_type, alias_map)
            }
            _ => false,
        }
    }

    /// Build implicit `requires` clauses from alias-wrapped refinements
    /// on parameters. Returns a fresh list of `Expr` values; each one
    /// is the alias's flattened predicate with `self` rewritten to the
    /// actual parameter identifier, so the SMT translator can lower it
    /// against the bound param variable directly.
    fn synthesize_alias_refinement_requires(
        &self,
        func: &FunctionDecl,
        alias_map: &std::collections::HashMap<Text, Vec<Expr>>,
        record_fields: &std::collections::HashMap<Text, Vec<(Text, Text)>>,
    ) -> Vec<Expr> {
        let mut out: Vec<Expr> = Vec::new();
        for param in &func.params {
            let FunctionParamKind::Regular { pattern, ty, .. } = &param.kind else {
                continue;
            };
            let Some(param_name) = self.extract_param_name(pattern) else {
                continue;
            };
            self.append_alias_refinement_requires_for_binding(
                param_name.as_str(),
                ty,
                alias_map,
                record_fields,
                &mut out,
            );
        }
        out
    }

    fn append_alias_refinement_requires_for_binding(
        &self,
        binding_name: &str,
        ty: &Type,
        alias_map: &std::collections::HashMap<Text, Vec<Expr>>,
        record_fields: &std::collections::HashMap<Text, Vec<(Text, Text)>>,
        out: &mut Vec<Expr>,
    ) {
        use crate::phases::proof_verification::substitute_ident;
        let unwrapped = unwrap_reference_type(ty);
        let alias_name = match &unwrapped.kind {
            TypeKind::Path(p) => p.as_ident().map(|id| id.name.clone()),
            _ => None,
        };
        let Some(alias_name) = alias_name else {
            return;
        };
        if let Some(fields) = record_fields.get(&alias_name) {
            for (field_name, field_alias) in fields {
                let Some(field_preds) = alias_map.get(field_alias) else {
                    continue;
                };
                for pred in field_preds {
                    let access = Expr::new(
                        verum_ast::ExprKind::Field {
                            expr: verum_common::Heap::new(Expr::new(
                                verum_ast::ExprKind::Path(verum_ast::ty::Path::single(
                                    verum_ast::ty::Ident::new(binding_name, pred.span),
                                )),
                                pred.span,
                            )),
                            field: verum_ast::ty::Ident::new(field_name.as_str(), pred.span),
                        },
                        pred.span,
                    );
                    out.push(verum_smt::expr_to_smtlib::substitute_ident_with_expr(
                        pred, "self", &access,
                    ));
                }
            }
        }
        let Some(preds) = alias_map.get(&alias_name) else {
            return;
        };
        for pred in preds {
            let substituted = substitute_ident(
                pred,
                &[(
                    Text::from("self"),
                    verum_ast::ty::Ident::new(binding_name, pred.span),
                )],
            );
            out.push(substituted);
        }
    }

    /// Synthesize the implicit `ensures` clauses carried by a refined
    /// return type (T0678). `fn f(n: Int) -> Int{== n + 1000}` means
    /// `ensures result == n + 1000`; the predicate's binder — the
    /// implicit `it` (the parser's desugar target for leading-operator
    /// forms), the legacy `self` spelling, or an explicit `|x|`
    /// binding — is rewritten to `result` so the postcondition
    /// pipeline's body→result binding makes the obligation
    /// non-vacuous. Alias-wrapped returns (`-> PageNo` where the alias
    /// chain carries predicates) contribute their flattened
    /// predicates the same way.
    fn synthesize_return_refinement_ensures(
        &self,
        return_type: &Option<Type>,
        alias_map: &std::collections::HashMap<Text, Vec<Expr>>,
    ) -> Vec<Expr> {
        synthesize_return_refinement_ensures_impl(return_type, alias_map)
    }
}

/// Pure core of [`VerifyCommand::synthesize_return_refinement_ensures`]
/// (T0678) — a free function so the binder-rewrite contract is unit-
/// testable without constructing a compilation session.
pub(crate) fn synthesize_return_refinement_ensures_impl(
    return_type: &Option<Type>,
    alias_map: &std::collections::HashMap<Text, Vec<Expr>>,
) -> Vec<Expr> {
    use crate::phases::proof_verification::substitute_ident;
    let Some(ret_ty) = return_type else {
        return Vec::new();
    };
        let mut out: Vec<Expr> = Vec::new();
        match &ret_ty.kind {
            TypeKind::Refined { base: _, predicate } => {
                let result_ident = |span| verum_ast::ty::Ident::new("result", span);
                let substitutions: Vec<(Text, verum_ast::ty::Ident)> = match &predicate.binding {
                    Some(binder) => vec![(
                        binder.name.clone(),
                        result_ident(predicate.expr.span),
                    )],
                    None => vec![
                        (Text::from("it"), result_ident(predicate.expr.span)),
                        (Text::from("self"), result_ident(predicate.expr.span)),
                    ],
                };
                out.push(substitute_ident(&predicate.expr, &substitutions));
            }
            TypeKind::Path(path) => {
                if let Some(id) = path.as_ident()
                    && let Some(preds) = alias_map.get(&id.name)
                {
                    for pred in preds {
                        let substitutions = vec![
                            (
                                Text::from("it"),
                                verum_ast::ty::Ident::new("result", pred.span),
                            ),
                            (
                                Text::from("self"),
                                verum_ast::ty::Ident::new("result", pred.span),
                            ),
                        ];
                        out.push(substitute_ident(pred, &substitutions));
                    }
                }
            }
            _ => {}
        }
        out
}

impl<'s> VerifyCommand<'s> {
    /// Recursively check if type has refinement
    fn type_has_refinement(&self, ty: &Type) -> bool {
        match &ty.kind {
            TypeKind::Refined { .. } => true,
            TypeKind::Generic { args, .. } => args.iter().any(|arg| {
                if let verum_ast::ty::GenericArg::Type(t) = arg {
                    self.type_has_refinement(t)
                } else {
                    false
                }
            }),
            TypeKind::Tuple(types) => types.iter().any(|t| self.type_has_refinement(t)),
            TypeKind::Function {
                params,
                return_type,
                ..
            } => {
                params.iter().any(|t| self.type_has_refinement(t))
                    || self.type_has_refinement(return_type)
            }
            _ => false,
        }
    }

    /// Extract parameter name from pattern
    fn extract_param_name(&self, pattern: &verum_ast::Pattern) -> Option<Text> {
        match &pattern.kind {
            verum_ast::PatternKind::Ident { name, .. } => Some(name.as_str().to_text()),
            _ => None,
        }
    }

    /// Extract file location (path, line, column) from a span
    ///
    /// Converts a byte-offset Span to a human-readable FileLocation
    /// by looking up the source file and computing line/column positions.
    fn extract_file_location(&self, span: Span) -> FileLocation {
        use std::path::PathBuf;

        // Try to get the source file for this span
        if let Some(source_file) = self.session.get_source(span.file_id) {
            // Convert byte offsets to line/column positions
            let (line, column) = source_file.line_col(span.start);

            // Get the file path (or name if path is not available)
            let file_path = if let Some(ref path) = source_file.path {
                path.clone()
            } else {
                PathBuf::from(source_file.name.as_str())
            };

            FileLocation::new(
                file_path,
                line + 1,   // Convert from 0-indexed to 1-indexed
                column + 1, // Convert from 0-indexed to 1-indexed
            )
        } else {
            // Source file not found - return unknown location
            FileLocation::unknown()
        }
    }

    /// Verify preconditions are satisfiable (not contradictory)
    fn verify_preconditions(
        &self,
        ctx: &SmtContext,
        translator: &mut Translator<'_>,
        requires: &[Expr],
    ) -> Result<(), VerifyError> {
        if requires.is_empty() {
            return Ok(());
        }
        let solver = ctx.solver().map_err(|error| {
            VerifyError::Stopped(
                SolverStop::Unknown(format!("Z3 parameters: {error}").into()),
                "requires".into(),
            )
        })?;
        Self::assert_requirements(&solver, translator, requires)?;
        let result = self.measure_contract_query(|| solver.check());
        let reason = if matches!(result, z3::SatResult::Unknown) {
            solver.get_reason_unknown()
        } else {
            None
        };
        VerifyError::precondition_verdict(result, reason.as_deref())
    }

    /// Verify that an abstract protocol method's contract (`body: None`) is
    /// consistent and realizable: there exists an input/result pair satisfying
    /// `requires && ensures`. Unrealizable interfaces (e.g. `-> Int{>= 0} ensures result < 0`)
    /// are rejected as `Failed`.
    fn verify_protocol_contract_realizable(
        &self,
        ctx: &SmtContext,
        translator: &mut Translator<'_>,
        requires: &[Expr],
        ensures: &[Expr],
        reflection_registry: &verum_smt::refinement_reflection::RefinementReflectionRegistry,
    ) -> Result<(), VerifyError> {
        if ensures.is_empty() {
            return Ok(());
        }
        let solver = ctx.solver().map_err(|error| {
            VerifyError::Stopped(
                SolverStop::Unknown(format!("Z3 parameters: {error}").into()),
                "protocol realizability".into(),
            )
        })?;
        if !reflection_registry.is_empty()
            && query_references_reflected_symbol(
                requires,
                ensures,
                None,
                reflection_registry,
            )
        {
            let block = reflection_registry.to_smtlib_block();
            solver.load_smtlib2(block.as_str()).map_err(|error| {
                VerifyError::Stopped(
                    SolverStop::Unknown(format!("invalid reflected SMT-LIB: {error}").into()),
                    "protocol realizability".into(),
                )
            })?;
        }
        Self::assert_requirements(&solver, translator, requires)?;
        for ens in ensures {
            let expr = translator.translate_expr(ens).map_err(|e| {
                VerifyError::Stopped(
                    SolverStop::Unknown(e.to_string().into()),
                    "protocol realizability".into(),
                )
            })?;
            let Some(predicate) = expr.as_bool() else {
                return Err(VerifyError::Failed(
                    format!(
                        "Postcondition is not boolean: {}",
                        verum_ast::pretty::format_expr(ens)
                    )
                    .into(),
                    None,
                ));
            };
            solver.assert(&predicate);
        }
        for axiom in translator.drain_stdlib_axioms() {
            solver.assert(&axiom);
        }
        match self.measure_contract_query(|| solver.check()) {
            z3::SatResult::Sat => Ok(()),
            z3::SatResult::Unsat => Err(VerifyError::Failed(
                Text::from("Protocol contract is unrealizable (unsatisfiable postcondition)"),
                None,
            )),
            z3::SatResult::Unknown => {
                let reason = solver.get_reason_unknown();
                Err(VerifyError::Stopped(
                    SolverStop::from_z3(reason.as_deref()),
                    "protocol realizability".into(),
                ))
            }
        }
    }

    fn assert_requirements(
        solver: &z3::Solver,
        translator: &mut Translator<'_>,
        requires: &[Expr],
    ) -> Result<(), VerifyError> {
        // Under IEEE-754, every ordered comparison (`<`, `<=`, `>`, `>=`) is
        // false on NaN. Whenever a requirement constrains a Real-sorted input
        // variable via an ordered comparison (e.g. `x >= 1.0`), assert
        // `!is_nan(x)` so unreachable `if is_nan(x) { return NAN; }` guards do
        // not produce spurious counterexamples in Real mode.
        let mut ordered_real_vars: Vec<z3::ast::Real> = Vec::new();
        let mut stack: Vec<&Expr> = requires.iter().collect();
        let mut steps = 0usize;
        while let Some(e) = stack.pop() {
            steps += 1;
            if steps > 512 {
                break;
            }
            match &e.kind {
                verum_ast::ExprKind::Paren(inner) => stack.push(inner),
                verum_ast::ExprKind::Binary {
                    op: verum_ast::BinOp::And,
                    left,
                    right,
                } => {
                    stack.push(right);
                    stack.push(left);
                }
                verum_ast::ExprKind::Binary {
                    op:
                        verum_ast::BinOp::Lt
                        | verum_ast::BinOp::Le
                        | verum_ast::BinOp::Gt
                        | verum_ast::BinOp::Ge,
                    left,
                    right,
                } => {
                    for side in [left.as_ref(), right.as_ref()] {
                        if let verum_ast::ExprKind::Path(p) = &side.kind
                            && let Some(id) = p.as_ident()
                            && let verum_common::Maybe::Some(bound) = translator.get(id.as_str())
                            && let Some(r) = bound.as_real()
                        {
                            ordered_real_vars.push(r);
                        }
                    }
                }
                _ => {}
            }
        }
        for req in requires {
            let expr = translator.translate_expr(req).map_err(|e| {
                VerifyError::Stopped(SolverStop::Unknown(e.to_string().into()), "requires".into())
            })?;
            let Some(predicate) = expr.as_bool() else {
                return Err(VerifyError::Failed(
                    format!("Precondition is not boolean: {}", verum_ast::pretty::format_expr(req)).into(),
                    None,
                ));
            };
            solver.assert(&predicate);
        }
        if !ordered_real_vars.is_empty() {
            let is_nan_decl = z3::FuncDecl::new(
                "verum_ieee_is_nan",
                &[&z3::Sort::real()],
                &z3::Sort::bool(),
            );
            for r in ordered_real_vars {
                if let Some(b) = is_nan_decl.apply(&[&r]).as_bool() {
                    solver.assert(&b.not());
                }
            }
        }
        Ok(())
    }

    /// Instantiate T6049-verified callee postconditions for direct calls
    /// occurring in `tail_expr`: for each verified callee `f(args)` whose
    /// preconditions and postconditions translate to Bool, assert
    /// `(AND reqs[params := args]) => (AND ensures[params := args, result := f(args)])`.
    fn assert_verified_callee_postconditions(
        module: &Module,
        tail_expr: &Expr,
        alias_map: &std::collections::HashMap<Text, Vec<Expr>>,
        contract_table: &verum_verification::SymbolTable,
        translator: &mut Translator<'_>,
        solver: &z3::Solver,
    ) {
        use verum_ast::decl::FunctionParamKind;
        use verum_ast::pattern::PatternKind;
        use verum_ast::{ExprKind, ItemKind, TypeKind};

        let mut work: Vec<&Expr> = vec![tail_expr];
        let mut calls: Vec<(&str, &Expr, &[Expr])> = Vec::new();
        let mut visited = 0usize;
        while let Some(e) = work.pop() {
            visited += 1;
            if visited > 2048 || calls.len() >= 32 {
                break;
            }
            match &e.kind {
                ExprKind::Call {
                    func,
                    type_args,
                    args,
                } => {
                    if type_args.is_empty()
                        && let ExprKind::Path(p) = &func.kind
                        && let Some(id) = p.as_ident()
                    {
                        calls.push((id.as_str(), e, args.as_slice()));
                    }
                    for a in args.iter() {
                        work.push(a);
                    }
                }
                ExprKind::MethodCall { receiver, args, .. } => {
                    work.push(receiver);
                    for a in args.iter() {
                        work.push(a);
                    }
                }
                ExprKind::Binary { left, right, .. } => {
                    work.push(right);
                    work.push(left);
                }
                ExprKind::Unary { expr: inner, .. }
                | ExprKind::Paren(inner)
                | ExprKind::Field { expr: inner, .. }
                | ExprKind::TupleIndex { expr: inner, .. }
                | ExprKind::Cast { expr: inner, .. } => work.push(inner),
                ExprKind::If {
                    condition,
                    then_branch,
                    else_branch,
                } => {
                    for c in &condition.conditions {
                        if let verum_ast::expr::ConditionKind::Expr(ce) = c {
                            work.push(ce);
                        }
                    }
                    if let verum_common::Maybe::Some(tb) = &then_branch.expr {
                        work.push(tb);
                    }
                    if let verum_common::Maybe::Some(eb) = else_branch {
                        work.push(eb);
                    }
                }
                ExprKind::Block(blk) => {
                    if let verum_common::Maybe::Some(te) = &blk.expr {
                        work.push(te);
                    }
                }
                ExprKind::Tuple(elems) => {
                    for el in elems.iter() {
                        work.push(el);
                    }
                }
                _ => {}
            }
        }

        let mut seen: std::collections::HashSet<String> = std::collections::HashSet::new();
        for (callee_name, call_expr, args) in calls {
            if !contract_table.is_postcondition_verified(callee_name) {
                continue;
            }
            let dedup_key = format!(
                "{callee_name}({})",
                verum_ast::pretty::format_expr(call_expr)
            );
            if !seen.insert(dedup_key) {
                continue;
            }
            let mut matches = module.items.iter().filter_map(|it| match &it.kind {
                ItemKind::Function(fd) if fd.name.as_str() == callee_name => Some(fd),
                _ => None,
            });
            let Some(callee_fd) = matches.next() else {
                continue;
            };
            if matches.next().is_some()
                || !callee_fd.generics.is_empty()
                || callee_fd.params.len() != args.len()
            {
                continue;
            }
            let mut param_names: Vec<&str> = Vec::with_capacity(args.len());
            let mut params_ok = true;
            for p in callee_fd.params.iter() {
                if let FunctionParamKind::Regular { pattern, .. } = &p.kind
                    && let PatternKind::Ident { name, .. } = &pattern.kind
                {
                    param_names.push(name.as_str());
                } else {
                    params_ok = false;
                    break;
                }
            }
            if !params_ok {
                continue;
            }

            let subst_params = |expr: &Expr| -> Expr {
                let mut cur = expr.clone();
                let mut tmps: Vec<(String, &Expr)> = Vec::with_capacity(param_names.len());
                for (idx, pname) in param_names.iter().enumerate() {
                    let tmp = format!("__t6141_callee_arg_{idx}__");
                    let tmp_expr = Expr::new(
                        ExprKind::Path(verum_ast::Path::single(verum_ast::Ident::new(
                            tmp.as_str(),
                            expr.span,
                        ))),
                        expr.span,
                    );
                    cur = verum_smt::expr_to_smtlib::substitute_ident_with_expr(
                        &cur,
                        pname,
                        &tmp_expr,
                    );
                    tmps.push((tmp, &args[idx]));
                }
                for (tmp, arg) in tmps {
                    cur = verum_smt::expr_to_smtlib::substitute_ident_with_expr(
                        &cur,
                        tmp.as_str(),
                        arg,
                    );
                }
                cur
            };

            let mut callee_reqs =
                crate::phases::proof_verification::refinement_hypotheses_from_params(
                    &callee_fd.params,
                    alias_map,
                );
            callee_reqs.extend(callee_fd.requires.iter().cloned());

            let mut callee_enss: Vec<Expr> = callee_fd.ensures.iter().cloned().collect();
            let result_ident_expr = Expr::new(
                ExprKind::Path(verum_ast::Path::single(verum_ast::Ident::new(
                    "result",
                    call_expr.span,
                ))),
                call_expr.span,
            );
            if let verum_common::Maybe::Some(ret_ty) = &callee_fd.return_type
                && let TypeKind::Refined { predicate, .. } = &ret_ty.kind
            {
                let mut p_expr = predicate.expr.clone();
                if let verum_common::Maybe::Some(ref binder) = predicate.binding {
                    p_expr = verum_smt::expr_to_smtlib::substitute_ident_with_expr(
                        &p_expr,
                        binder.as_str(),
                        &result_ident_expr,
                    );
                }
                p_expr = verum_smt::expr_to_smtlib::substitute_ident_with_expr(
                    &p_expr,
                    "it",
                    &result_ident_expr,
                );
                p_expr = verum_smt::expr_to_smtlib::substitute_ident_with_expr(
                    &p_expr,
                    "self",
                    &result_ident_expr,
                );
                callee_enss.push(p_expr);
            }
            if callee_enss.is_empty() {
                continue;
            }

            let mut req_bools: Vec<z3::ast::Bool> = Vec::new();
            let mut req_ok = true;
            for r in &callee_reqs {
                let inst = subst_params(r);
                match translator.translate_expr(&inst) {
                    Ok(z) if z.as_bool().is_some() => req_bools.push(z.as_bool().unwrap()),
                    _ => {
                        req_ok = false;
                        break;
                    }
                }
            }
            if !req_ok {
                continue;
            }

            // Substitute callee parameters FIRST, then replace `result` with
            // `call_expr`, so caller variables inside `call_expr` that share a
            // name with a callee parameter (e.g. `x` in `acosh(1.0 / x)`) are
            // never doubly substituted.
            let mut ens_bools: Vec<z3::ast::Bool> = Vec::new();
            for q in &callee_enss {
                let q_params = subst_params(q);
                let inst = verum_smt::expr_to_smtlib::substitute_ident_with_expr(
                    &q_params,
                    "result",
                    call_expr,
                );
                if let Ok(z) = translator.translate_expr(&inst)
                    && let Some(b) = z.as_bool()
                {
                    ens_bools.push(b);
                }
            }
            if ens_bools.is_empty() {
                continue;
            }

            let ens_conj = if ens_bools.len() == 1 {
                ens_bools.pop().unwrap()
            } else {
                let refs: Vec<&z3::ast::Bool> = ens_bools.iter().collect();
                z3::ast::Bool::and(&refs)
            };
            if req_bools.is_empty() {
                solver.assert(&ens_conj);
            } else {
                let refs: Vec<&z3::ast::Bool> = req_bools.iter().collect();
                let req_conj = z3::ast::Bool::and(&refs);
                solver.assert(&req_conj.implies(&ens_conj));
            }
        }
    }

    /// Verify postconditions hold given preconditions
    fn verify_postconditions(
        &self,
        module: &Module,
        func: &FunctionDecl,
        ctx: &SmtContext,
        translator: &mut Translator<'_>,
        requires: &[Expr],
        ensures: &[Expr],
        implicit_return_ensures: &[Expr],
        return_record_name: Option<&str>,
        verified_record_returners: &std::collections::HashMap<Text, Text>,
        alias_map: &std::collections::HashMap<Text, Vec<Expr>>,
        contract_table: &verum_verification::SymbolTable,
        body: verum_common::Maybe<&verum_ast::decl::FunctionBody>,
        timeout: Duration,
        reflection_registry: &verum_smt::refinement_reflection::RefinementReflectionRegistry,
    ) -> Result<(), VerifyError> {
        if ensures.is_empty() {
            return Ok(());
        }

        let solver = ctx.solver().map_err(|error| {
            VerifyError::Stopped(
                SolverStop::Unknown(format!("Z3 parameters: {error}").into()),
                "ensures".into(),
            )
        })?;

        Self::assert_requirements(&solver, translator, requires)?;

        if std::env::var("VERUM_TRACE_RESULT_BIND").is_ok() {
            eprintln!(
                "[result-bind] enter: body_present={} ensures={}",
                matches!(body, verum_common::Maybe::Some(_)),
                ensures.len(),
            );
        }

        let mut concrete_text_return: Option<String> = None;
        let mut bound_tail_expr: Option<Expr> = None;
        let mut list_lengths: std::collections::HashMap<String, z3::ast::Int> =
            std::collections::HashMap::new();

        if let verum_common::Maybe::Some(b) = body {
            use verum_ast::ExprKind;
            use verum_ast::decl::FunctionBody;
            use verum_ast::expr::{ArrayExpr, ConditionKind};
            use verum_ast::pattern::PatternKind;
            use verum_ast::stmt::{Stmt, StmtKind};

            // Helper: recognize `target.push(...)` returning target ident name.
            let push_target = |e: &Expr| -> Option<String> {
                if let ExprKind::MethodCall {
                    receiver,
                    method,
                    args,
                    ..
                } = &e.kind
                    && method.as_str() == "push"
                    && args.len() == 1
                    && let ExprKind::Path(p) = &receiver.kind
                {
                    return p.as_ident().map(|id| id.as_str().to_string());
                }
                None
            };

            let mut tail_expr: Option<&Expr> = None;
            let mut safe_encoding = true;
            let folded_body: Option<Expr>;
            let mut has_semi_stmt = false;
            let mut multi_return_block: Option<(&[Stmt], &Expr)> = None;
            let mut mutated_locals: std::collections::HashSet<String> =
                std::collections::HashSet::new();
            let mut saw_control_flow = false;
            let mut has_assert_after_cf = false;

            match b {
                FunctionBody::Expr(e) => {
                    tail_expr = Some(e);
                }
                FunctionBody::Block(blk) => {
                    let loop_locals = loop_assigned_locals(&blk.stmts);
                    mutated_locals = all_mutated_or_shadowed_locals(&func.params, &blk.stmts);
                    let all_loop_locals_summarised =
                        loop_locals.values().all(|monotone| *monotone);
                    let mut has_unmodelled_stmt = false;
                    let last_index = blk.stmts.len().saturating_sub(1);
                    for (i, stmt) in blk.stmts.iter().enumerate() {
                        let is_the_tail = i == last_index
                            && matches!(blk.expr, verum_common::Maybe::None)
                            && matches!(
                                &stmt.kind,
                                StmtKind::Expr { has_semi: false, .. }
                                    | StmtKind::Expr {
                                        expr: Expr {
                                            kind: ExprKind::Return(verum_common::Maybe::Some(_)),
                                            ..
                                        },
                                        ..
                                    }
                            );
                        match &stmt.kind {
                            StmtKind::Let {
                                pattern,
                                value: verum_common::Maybe::Some(val),
                                ..
                            } => {
                                if let PatternKind::Ident { name, .. } = &pattern.kind {
                                    let n = name.as_str();
                                    // Track initial length of fresh local lists
                                    // (`List.new()`, `[]`, `[a, b]`, `src.clone()`).
                                    match &val.kind {
                                        ExprKind::Array(ArrayExpr::List(elems)) => {
                                            list_lengths.insert(
                                                n.to_string(),
                                                z3::ast::Int::from_i64(elems.len() as i64),
                                            );
                                        }
                                        ExprKind::MethodCall {
                                            receiver,
                                            method,
                                            args,
                                            ..
                                        } if matches!(
                                            method.as_str(),
                                            "new" | "with_capacity"
                                        ) && matches!(
                                            &receiver.kind,
                                            ExprKind::Path(p)
                                                if p.as_ident().is_some_and(|id| id.as_str() == "List")
                                        ) =>
                                        {
                                            list_lengths
                                                .insert(n.to_string(), z3::ast::Int::from_i64(0));
                                        }
                                        ExprKind::MethodCall {
                                            receiver,
                                            method,
                                            args,
                                            ..
                                        } if method.as_str() == "clone" && args.is_empty() => {
                                            let key = smt_length_key(receiver);
                                            let src_len = z3::ast::Int::new_const(key.as_str());
                                            solver.assert(&src_len.ge(&z3::ast::Int::from_i64(0)));
                                            list_lengths.insert(n.to_string(), src_len);
                                        }
                                        _ => {}
                                    }

                                    if let Ok(val_z3) = translator.translate_expr(val) {
                                        if let Some(monotone) = loop_locals.get(n) {
                                            if *monotone && let Some(v_int) = val_z3.as_int() {
                                                let var = z3::ast::Int::new_const(n);
                                                solver.assert(&var.ge(&v_int));
                                            }
                                        } else if !mutated_locals.contains(n) {
                                            if let Some(v_int) = val_z3.as_int() {
                                                let var = z3::ast::Int::new_const(n);
                                                solver.assert(&var.eq(&v_int));
                                                if n != "result" {
                                                    translator.bind(
                                                        Text::from(n),
                                                        z3::ast::Dynamic::from_ast(&var),
                                                    );
                                                }
                                            } else if let Some(v_bool) = val_z3.as_bool() {
                                                let var = z3::ast::Bool::new_const(n);
                                                solver.assert(&var.iff(&v_bool));
                                                if n != "result" {
                                                    translator.bind(
                                                        Text::from(n),
                                                        z3::ast::Dynamic::from_ast(&var),
                                                    );
                                                }
                                            } else if let Some(v_real) = val_z3.as_real() {
                                                let var = z3::ast::Real::new_const(n);
                                                solver.assert(&var.eq(&v_real));
                                                if n != "result" {
                                                    translator.bind(
                                                        Text::from(n),
                                                        z3::ast::Dynamic::from_ast(&var),
                                                    );
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                            StmtKind::Expr { expr, .. } => {
                                let is_assert_guard = if let ExprKind::Call { func, args, .. } = &expr.kind
                                    && let ExprKind::Path(p) = &func.kind
                                    && p.as_ident().is_some_and(|id| id.as_str() == "assert")
                                    && let Some(cond) = args.first()
                                {
                                    if let Ok(cond_z3) = translator.translate_expr(cond)
                                        && let Some(cond_bool) = cond_z3.as_bool()
                                    {
                                        if saw_control_flow {
                                            has_assert_after_cf = true;
                                        }
                                        solver.assert(&cond_bool);
                                        true
                                    } else {
                                        false
                                    }
                                } else {
                                    false
                                };

                                // Track exact list-length effect of straight-line
                                // `out.push(...)`, single-push `for _ in src[.iter()] { out.push(...); }`,
                                // and `if out.is_empty() { out.push(...); }`.
                                let mut modeled_list_stmt = false;
                                if !is_the_tail && !is_assert_guard {
                                    if let Some(target) = push_target(expr)
                                        && let Some(cur) = list_lengths.get(&target).cloned()
                                    {
                                        list_lengths.insert(target, cur + z3::ast::Int::from_i64(1));
                                        modeled_list_stmt = true;
                                    } else if let ExprKind::For { iter, body, .. } = &expr.kind
                                        && body.stmts.len() == 1
                                        && body.expr.is_none()
                                        && let StmtKind::Expr { expr: inner, .. } = &body.stmts[0].kind
                                        && let Some(target) = push_target(inner)
                                        && let Some(cur) = list_lengths.get(&target).cloned()
                                    {
                                        let iter_src: &Expr = match &iter.kind {
                                            ExprKind::MethodCall {
                                                receiver,
                                                method,
                                                args,
                                                ..
                                            } if method.as_str() == "iter" && args.is_empty() => {
                                                receiver.as_ref()
                                            }
                                            _ => iter.as_ref(),
                                        };
                                        let key = smt_length_key(iter_src);
                                        let iter_len = z3::ast::Int::new_const(key.as_str());
                                        solver.assert(&iter_len.ge(&z3::ast::Int::from_i64(0)));
                                        list_lengths.insert(target, cur + iter_len);
                                        modeled_list_stmt = true;
                                    } else if let ExprKind::If {
                                        condition,
                                        then_branch,
                                        else_branch: verum_common::Maybe::None,
                                    } = &expr.kind
                                        && let [ConditionKind::Expr(c)] = condition.conditions.as_slice()
                                        && let ExprKind::MethodCall {
                                            receiver: c_recv,
                                            method: c_m,
                                            args: c_args,
                                            ..
                                        } = &c.kind
                                        && c_m.as_str() == "is_empty"
                                        && c_args.is_empty()
                                        && let ExprKind::Path(cp) = &c_recv.kind
                                        && let Some(cid) = cp.as_ident()
                                        && then_branch.stmts.len() == 1
                                        && then_branch.expr.is_none()
                                        && let StmtKind::Expr { expr: inner, .. } =
                                            &then_branch.stmts[0].kind
                                        && let Some(target) = push_target(inner)
                                        && target == cid.as_str()
                                        && let Some(cur) = list_lengths.get(&target).cloned()
                                    {
                                        let zero = z3::ast::Int::from_i64(0);
                                        let one = z3::ast::Int::from_i64(1);
                                        let next = cur.eq(&zero).ite(&one, &cur);
                                        list_lengths.insert(target, next);
                                        modeled_list_stmt = true;
                                    }
                                }

                                if !is_the_tail && !is_assert_guard && !modeled_list_stmt {
                                    // Conservatively drop tracked list lengths on
                                    // any unmodeled statement so stale lengths
                                    // can never be asserted soundly.
                                    list_lengths.clear();
                                    has_semi_stmt = true;
                                    saw_control_flow = true;
                                    let is_loop = matches!(
                                        &expr.kind,
                                        ExprKind::While { .. }
                                            | ExprKind::For { .. }
                                            | ExprKind::ForAwait { .. }
                                    );
                                    if !is_loop {
                                        has_unmodelled_stmt = true;
                                    }
                                }
                            }
                            _ => {
                                list_lengths.clear();
                                safe_encoding = false;
                                break;
                            }
                        }
                    }
                    if safe_encoding {
                        let (body_stmts, body_tail) = match &blk.expr {
                            verum_common::Maybe::Some(boxed) => match &boxed.kind {
                                ExprKind::Return(verum_common::Maybe::Some(inner)) => {
                                    (blk.stmts.as_slice(), Some(inner.as_ref()))
                                }
                                _ => (blk.stmts.as_slice(), Some(boxed.as_ref())),
                            },
                            verum_common::Maybe::None => match blk.stmts.split_last() {
                                Some((
                                    Stmt {
                                        kind:
                                            StmtKind::Expr {
                                                expr:
                                                    Expr {
                                                        kind:
                                                            ExprKind::Return(
                                                                verum_common::Maybe::Some(inner),
                                                            ),
                                                        ..
                                                    },
                                                ..
                                            },
                                        ..
                                    },
                                    rest,
                                )) => (rest, Some(inner.as_ref())),
                                Some((
                                    Stmt {
                                        kind:
                                            StmtKind::Expr {
                                                expr,
                                                has_semi: false,
                                            },
                                        ..
                                    },
                                    rest,
                                )) => (rest, Some(expr)),
                                _ => (blk.stmts.as_slice(), None),
                            },
                        };
                        if let Some(boxed) = body_tail {
                            folded_body =
                                verum_smt::expr_to_smtlib::fold_block_to_expr(body_stmts, boxed);
                            tail_expr = match &folded_body {
                                Some(f) => Some(f),
                                None if has_semi_stmt
                                    && (has_unmodelled_stmt
                                        || !all_loop_locals_summarised) =>
                                {
                                    multi_return_block = Some((body_stmts, boxed));
                                    None
                                }
                                None => Some(boxed),
                            };
                        }
                    } else {
                        tail_expr = None;
                    }
                }
            }

            if let Some(e) = tail_expr {
                bound_tail_expr = Some(e.clone());
                if let Some(lit) = extract_concrete_text_literal(e) {
                    concrete_text_return = Some(lit.to_string());
                }
                // Assert tracked final list lengths onto `length_<var>` so
                // `values.len()` in record literals or return expressions sees
                // the exact post-statement length.
                for (var_name, tracked_len) in &list_lengths {
                    let key = format!("length_{var_name}");
                    let len_const = z3::ast::Int::new_const(key.as_str());
                    solver.assert(&len_const.eq(tracked_len));
                }

                let translated = translator.translate_expr(e);
                if let Err(why) = &translated {
                    if std::env::var("VERUM_TRACE_RESULT_BIND").is_ok() {
                        eprintln!(
                            "[result-bind] SKIPPED: body did not translate: {:?}",
                            why
                        );
                    }
                    tracing::debug!(
                        "result binding skipped: body did not translate: {:?}",
                        why
                    );
                }
                bind_record_result_fields(
                    e,
                    &solver,
                    translator,
                    &list_lengths,
                    verified_record_returners,
                    return_record_name,
                    implicit_return_ensures,
                    None,
                    None,
                    0,
                );
                if let Ok(body_z3) = translated {
                    use z3::ast::Ast;
                    if std::env::var("VERUM_TRACE_RESULT_BIND").is_ok() {
                        eprintln!(
                            "[result-bind] int={} bool={} real={} sort={}",
                            body_z3.as_int().is_some(),
                            body_z3.as_bool().is_some(),
                            body_z3.as_real().is_some(),
                            body_z3.get_sort(),
                        );
                        eprintln!("[result-bind] body ast={}", body_z3);
                    }
                    if let verum_common::Maybe::Some(result_var) = translator.get("result")
                        && result_var.get_sort() == body_z3.get_sort()
                    {
                        if let (Some(r_b), Some(b_b)) = (result_var.as_bool(), body_z3.as_bool()) {
                            solver.assert(&r_b.iff(&b_b));
                        } else {
                            solver.assert(&result_var.eq(&body_z3));
                        }
                    } else if let Some(body_int) = body_z3.as_int() {
                        let result_var = z3::ast::Int::new_const("result");
                        solver.assert(&result_var.eq(&body_int));
                    } else if let Some(body_bool) = body_z3.as_bool() {
                        let result_var = z3::ast::Bool::new_const("result");
                        solver.assert(&result_var.iff(&body_bool));
                    } else if let Some(body_real) = body_z3.as_real() {
                        let result_var = z3::ast::Real::new_const("result");
                        solver.assert(&result_var.eq(&body_real));
                    }
                }
            } else if safe_encoding
                && !has_assert_after_cf
                && return_record_name.is_some()
                && let Some((mr_stmts, mr_tail)) = multi_return_block
                && let Some(return_sites) = collect_block_return_sites(mr_stmts, mr_tail)
                && !return_sites.is_empty()
            {
                // Sound per-return-site verification for record-returning functions
                // with loops and/or early `return`s: EVERY reachable return site
                // (all early `return`s + final tail) must independently prove ALL
                // `ensures` using ONLY immutable top-level bindings (any field
                // mentioning a mutated or shadowed local is skipped).
                for axiom in translator.drain_stdlib_axioms() {
                    solver.assert(&axiom);
                }
                let empty_lengths: std::collections::HashMap<String, z3::ast::Int> =
                    std::collections::HashMap::new();
                for site in return_sites {
                    solver.push();
                    bind_record_result_fields(
                        site,
                        &solver,
                        translator,
                        &empty_lengths,
                        verified_record_returners,
                        return_record_name,
                        implicit_return_ensures,
                        Some(&mutated_locals),
                        None,
                        0,
                    );
                    for axiom in translator.drain_stdlib_axioms() {
                        solver.assert(&axiom);
                    }
                    for (ens_idx, ens) in ensures.iter().enumerate() {
                        let _timer =
                            self.time_obligation(|| format!("ensures[{ens_idx}]").into());
                        let z3_expr = match translator.translate_expr(ens) {
                            Ok(e) => e,
                            Err(e) => {
                                let _ = solver.pop(1);
                                return Err(VerifyError::Stopped(
                                    SolverStop::Unknown(e.to_string().into()),
                                    "ensures".into(),
                                ));
                            }
                        };
                        let Some(bool_expr) = z3_expr.as_bool() else {
                            let _ = solver.pop(1);
                            return Err(VerifyError::Failed(
                                "Postcondition is not boolean".into(),
                                None,
                            ));
                        };
                        solver.push();
                        for axiom in translator.drain_stdlib_axioms() {
                            solver.assert(&axiom);
                        }
                        solver.assert(&bool_expr.not());
                        match self.measure_contract_query(|| solver.check()) {
                            z3::SatResult::Unsat => {
                                solver.pop(1).map_err(|error| {
                                    VerifyError::Stopped(
                                        SolverStop::Unknown(
                                            format!("Z3 scope restoration failed: {error}").into(),
                                        ),
                                        "ensures".into(),
                                    )
                                })?;
                            }
                            z3::SatResult::Sat => {
                                let (ce_opt, ce_summary) = match solver.get_model() {
                                    Some(m) => {
                                        let ce = build_counterexample_from_model(&m, func)
                                            .map_err(|(name, reason)| {
                                                let loc = self.extract_file_location(func.span);
                                                witness::unresolved(
                                                    &name,
                                                    &reason,
                                                    &format!("{loc}:{} (ensures)", loc.column),
                                                )
                                            })?;
                                        let summary = ce.format_with_suggestions(&[]);
                                        (Some(ce), summary)
                                    }
                                    None => (
                                        None,
                                        Text::from("counterexample exists (model unavailable)"),
                                    ),
                                };
                                let _ = solver.pop(1);
                                let _ = solver.pop(1);
                                return Err(VerifyError::Failed(
                                    format!("Postcondition violation\n{}", ce_summary.as_str())
                                        .to_text(),
                                    ce_opt,
                                ));
                            }
                            z3::SatResult::Unknown => {
                                let stop =
                                    SolverStop::from_z3(solver.get_reason_unknown().as_deref());
                                let _ = solver.pop(1);
                                let _ = solver.pop(1);
                                return Err(VerifyError::Stopped(stop, "ensures".into()));
                            }
                        }
                    }
                    solver.pop(1).map_err(|error| {
                        VerifyError::Stopped(
                            SolverStop::Unknown(
                                format!("Z3 scope restoration failed: {error}").into(),
                            ),
                            "ensures".into(),
                        )
                    })?;
                }
                return Ok(());
            }
        }

        // Load reflected `@logic` definitions ONLY when `requires`, `ensures`,
        // or the actually-bound `tail_expr` mentions a reflected symbol. This
        // prevents unrelated recursive axioms (e.g. `binom` inside an
        // unmodeled loop) from stalling Z3 on trivial field refinements.
        if !reflection_registry.is_empty()
            && query_references_reflected_symbol(
                requires,
                ensures,
                bound_tail_expr.as_ref(),
                reflection_registry,
            )
        {
            let block = reflection_registry.to_smtlib_block();
            solver.load_smtlib2(block.as_str()).map_err(|error| {
                VerifyError::Stopped(
                    SolverStop::Unknown(format!("invalid reflected SMT-LIB: {error}").into()),
                    "ensures".into(),
                )
            })?;
        }

        if let Some(ref e) = bound_tail_expr {
            Self::assert_verified_callee_postconditions(
                module,
                e,
                alias_map,
                contract_table,
                translator,
                &solver,
            );
        }

        for axiom in translator.drain_stdlib_axioms() {
            solver.assert(&axiom);
        }

        // For each postcondition, try to find a counterexample
        // (i.e., check if NOT(postcondition) is satisfiable)
        for (ens_idx, ens) in ensures.iter().enumerate() {
            let _timer = self.time_obligation(|| format!("ensures[{ens_idx}]").into());
            // Sound bounded ground evaluation for `pred(result)` / `pred(&result)`
            // when the function returns a concrete string literal (e.g. `"toml"`).
            if let Some(lit_str) = concrete_text_return.as_deref()
                && let verum_ast::ExprKind::Call {
                    func: pred_fn,
                    args: pred_args,
                    ..
                } = &ens.kind
                && pred_args.len() == 1
                && let verum_ast::ExprKind::Path(pp) = &pred_fn.kind
                && let Some(pred_ident) = pp.as_ident()
            {
                let arg_is_result = match &pred_args[0].kind {
                    verum_ast::ExprKind::Path(ap) => {
                        ap.as_ident().is_some_and(|id| id.as_str() == "result")
                    }
                    verum_ast::ExprKind::Unary {
                        op: verum_ast::UnOp::Ref | verum_ast::UnOp::RefMut,
                        expr: inner,
                    } => matches!(
                        &inner.kind,
                        verum_ast::ExprKind::Path(ap)
                            if ap.as_ident().is_some_and(|id| id.as_str() == "result")
                    ),
                    _ => false,
                };
                if arg_is_result
                    && let Some(holds) =
                        eval_pure_text_predicate(module, pred_ident.as_str(), lit_str)
                {
                    if holds {
                        continue;
                    }
                    return Err(VerifyError::Failed(
                        format!(
                            "Postcondition violation: {}({:?}) evaluated to false",
                            pred_ident.as_str(),
                            lit_str
                        )
                        .to_text(),
                        None,
                    ));
                }
            }
            match translator.translate_expr(ens) {
                Ok(z3_expr) => {
                    if let Some(bool_expr) = z3_expr.as_bool() {
                        // Push a new scope
                        solver.push();

                        // Flush any stdlib axioms the ensures
                        // translation just introduced — typically the
                        // non-negativity of fresh `length_X` consts
                        // that this particular postcondition names.
                        // They live inside the push/pop so they don't
                        // pollute the base context.
                        for axiom in translator.drain_stdlib_axioms() {
                            solver.assert(&axiom);
                        }

                        // Assert negation of postcondition
                        solver.assert(&bool_expr.not());

                        match self.measure_contract_query(|| solver.check()) {
                            z3::SatResult::Sat => {
                                // Found counterexample — postcondition can
                                // be violated. Extract a structured
                                // CounterExample from the model so the CLI
                                // shows the witnessing variable assignment
                                // rather than Debug-formatted Z3 output.
                                let (ce_opt, ce_summary) = match solver.get_model() {
                                    Some(m) => {
                                        let ce = build_counterexample_from_model(&m, func)
                                            .map_err(|(name, reason)| {
                                                let loc = self.extract_file_location(func.span);
                                                witness::unresolved(&name, &reason, &format!("{loc}:{} (ensures)",loc.column))
                                            })?;
                                        let summary = ce.format_with_suggestions(&[]);
                                        (Some(ce), summary)
                                    }
                                    None => (
                                        None,
                                        Text::from("counterexample exists (model unavailable)"),
                                    ),
                                };
                                solver.pop(1).map_err(|error| {
                                    VerifyError::Stopped(
                                        SolverStop::Unknown(format!("Z3 scope restoration failed: {error}").into()),
                                        "ensures".into(),
                                    )
                                })?;
                                return Err(VerifyError::Failed(
                                    format!("Postcondition violation\n{}", ce_summary.as_str())
                                        .to_text(),
                                    ce_opt,
                                ));
                            }
                            z3::SatResult::Unsat => {
                                // No counterexample - postcondition holds
                                solver.pop(1).map_err(|error| {
                                    VerifyError::Stopped(
                                        SolverStop::Unknown(format!("Z3 scope restoration failed: {error}").into()),
                                        "ensures".into(),
                                    )
                                })?;
                            }
                            z3::SatResult::Unknown => {
                                let stop = SolverStop::from_z3(solver.get_reason_unknown().as_deref());
                                solver.pop(1).map_err(|error| {
                                    VerifyError::Stopped(
                                        SolverStop::Unknown(format!("Z3 scope restoration failed: {error}").into()),
                                        "ensures".into(),
                                    )
                                })?;
                                if !matches!(stop, SolverStop::Unknown(_)) {
                                    return Err(VerifyError::Stopped(stop, "ensures".into()));
                                }
                                let cvc5_result = self.cvc5_discharge_negated(ens, requires, timeout);
                                match cvc5_result {
                                    Cvc5Outcome::Valid => {
                                        // ensures holds per CVC5
                                    }
                                    Cvc5Outcome::Invalid | Cvc5Outcome::Unknown => {
                                        // The fallback asserts only requires and !ensures,
                                        // without the function's result binding. SAT here
                                        // cannot establish a source-level counterexample.
                                        return Err(VerifyError::Stopped(stop, "ensures".into()));
                                    }
                                    Cvc5Outcome::Timeout => {
                                        return Err(VerifyError::Stopped(SolverStop::Timeout, "ensures".into()));
                                    }
                                }
                            }
                        }
                    } else {
                        return Err(VerifyError::Failed("Postcondition is not boolean".into(), None));
                    }
                }
                Err(e) => {
                    return Err(VerifyError::Stopped(
                        SolverStop::Unknown(e.to_string().into()),
                        "ensures".into(),
                    ));
                }
            }
        }

        Ok(())
    }

    /// Outcome of a CVC5 fallback check for a function ensures.
    /// Same trichotomy Z3 uses: Valid (ensures holds), Invalid
    /// (counterexample), Unknown (solver can't decide).
    fn cvc5_discharge_negated(
        &self,
        ensures: &Expr,
        requires: &[Expr],
        timeout: Duration,
    ) -> Cvc5Outcome {
        use verum_smt::cvc5_backend::{Cvc5Backend, Cvc5Config, SatResult};
        let mut config = Cvc5Config::default();
        let budget = timeout.as_millis().min(u64::MAX as u128) as u64;
        if budget == 0 {
            return Cvc5Outcome::Timeout;
        }
        config.timeout_ms = Some(config.timeout_ms.unwrap_or(budget).min(budget));
        let mut cvc5 = match Cvc5Backend::new(config) {
            Ok(b) => b,
            Err(_) => return Cvc5Outcome::Unknown,
        };
        // Assert preconditions, then the negated postcondition.
        for req in requires {
            if cvc5.assert_formula_from_expr(req).is_err() {
                return Cvc5Outcome::Unknown;
            }
        }
        let neg = Expr::new(
            verum_ast::ExprKind::Unary {
                op: verum_ast::UnOp::Not,
                expr: verum_common::Heap::new(ensures.clone()),
            },
            ensures.span,
        );
        if cvc5.assert_formula_from_expr(&neg).is_err() {
            return Cvc5Outcome::Unknown;
        }
        match self.measure_contract_query(|| cvc5.check_sat()) {
            Ok(SatResult::Unsat) => Cvc5Outcome::Valid,
            Ok(SatResult::Sat) => Cvc5Outcome::Invalid,
            Err(verum_smt::cvc5_backend::Cvc5Error::Timeout(_)) => Cvc5Outcome::Timeout,
            _ => Cvc5Outcome::Unknown,
        }
    }

    /// Display verification report
    fn display_report(&self, report: &VerificationReport) {
        println!("{}", "\nVerification Report:".bold());
        println!("{}", "=".repeat(60));

        for (name, result) in &report.results {
            match result {
                VerificationResult::NoObligations => {
                    println!("  {}: no obligations", name.as_str().dimmed());
                }
                VerificationResult::Theorem { evidence, elapsed } => {
                    println!("  {}: {} ({:.3}ms)", name.as_str().bold(), evidence.status(), elapsed.as_secs_f64() * 1000.0);
                }
                VerificationResult::Proved { elapsed } => {
                    println!(
                        "  {} {}: Proved in {:.3}ms",
                        "✓".green().bold(),
                        name.as_str().bold(),
                        elapsed.as_secs_f64() * 1000.0
                    );
                }
                VerificationResult::OpenObligation { status, diagnostic, elapsed } => {
                    println!("  {} {}: {} in {:.3}ms", "✗".red().bold(), name.as_str().bold(),
                        status.label(), elapsed.as_secs_f64() * 1000.0);
                    println!("      {}", diagnostic.as_str().yellow());
                }
                VerificationResult::Failed {
                    counterexample,
                    elapsed,
                } => {
                    println!(
                        "  {} {}: Failed in {:.3}ms",
                        "✗".red().bold(),
                        name.as_str().bold(),
                        elapsed.as_secs_f64() * 1000.0
                    );
                    if let Some(ce) = counterexample {
                        // The formatted counterexample is a multi-line
                        // block that already opens with its own
                        // "Counterexample:" header — indent it as-is
                        // rather than prefixing a second header.
                        for line in ce.as_str().lines() {
                            if line.is_empty() {
                                println!();
                            } else {
                                println!("      {}", line.yellow());
                            }
                        }
                    }
                }
                VerificationResult::Timeout { elapsed, timeout } => {
                    println!(
                        "  {} {}: Timeout after {:.2}s (limit: {:.2}s)",
                        "⚠".yellow().bold(),
                        name.as_str().bold(),
                        elapsed.as_secs_f64(),
                        timeout.as_secs_f64()
                    );
                    println!("      {}", "Verification remains incomplete. Split the goal or retry with a larger time budget.".yellow());
                }
                VerificationResult::Skipped => {
                    println!(
                        "  {} {}: Skipped ({BUDGET_EXHAUSTED})",
                        "-".dimmed(),
                        name.as_str().dimmed()
                    );
                }
            }
        }

        println!();
        println!(
            "Summary: {} proved, {} tactic-checked, {} assumed, {} admitted, {} failed, {} timeout, {} skipped, {} without obligations",
            report.num_proved().to_string().green(),
            report.num_with_evidence(ProofEvidence::TacticDischarge),
            report.num_with_evidence(ProofEvidence::Assumed),
            report.num_with_evidence(ProofEvidence::Admitted),
            report.num_failed().to_string().red(),
            report.num_timeout().to_string().yellow(),
            report.num_skipped().to_string().dimmed(),
            report.num_without_obligations()
        );
    }

    /// Display optimization suggestions
    fn display_suggestions(&self, report: &VerificationReport) {
        if !report.has_failures() && report.num_timeout() == 0 {
            return;
        }

        println!("{}", "\nSuggestions:".bold());
        println!("{}", "=".repeat(60));

        for (name, result) in &report.results {
            match result {
                VerificationResult::OpenObligation { diagnostic, .. } => {
                    println!("  {} {}: {}", "•".yellow(), name, diagnostic);
                }
                VerificationResult::Timeout { .. } => {
                    println!(
                        "  {} Isolate the slow obligation in {} and check intermediate claims separately.",
                        "•".yellow(),
                        name
                    );
                }
                VerificationResult::Failed { counterexample, .. } => {
                    println!("  {} Compare {} with the intended contract.", "•".red(), name);
                    if let Some(ce) = counterexample {
                        println!("      Check the reported case against the implementation: {}", ce);
                    }
                }
                _ => {}
            }
        }

        // Display slow functions
        let slow_threshold = self.budget_tracker.slow_threshold;
        let slow_funcs = self.budget_tracker.get_slow_functions();
        if !slow_funcs.is_empty() {
            println!(
                "\n  {} Slow verifications (>{:.1}s):",
                "⚠".yellow(),
                slow_threshold.as_secs_f64()
            );
            for (name, time) in slow_funcs {
                println!("      {} took {:.1}s", name.as_str(), time.as_secs_f64());
            }
        }

        println!();
    }

    /// Render the per-obligation breakdown ("Slowest obligations").
    ///
    /// Sorts every verified function by its elapsed time descending and
    /// prints the top 10 as a ranked table. At current instrumentation
    /// obligation-level timing is not yet collected separately from
    /// function-level (each `VerificationResult::Proved { elapsed }`
    /// aggregates every obligation discharged inside that function), so
    /// this rendering is the function-granularity view — it will
    /// transparently upgrade to true per-obligation rows once the
    /// verifier instruments individual obligation discharges. That
    /// upgrade is a pure collection change; the display surface here
    /// does not need to move.
    fn display_obligation_breakdown(&self, report: &VerificationReport) {
        println!("{}", "\nSlowest obligations:".bold());
        println!("{}", "=".repeat(60));

        // When obligation-level instrumentation is available,
        // render true per-obligation rows (function.obligation,
        // one row per discharge). Otherwise fall back to the
        // function-granular view (one row per function).
        let rows: Vec<(Text, Duration)> = if report.total_obligation_count() > 0 {
            self.collect_per_obligation_rows(report)
        } else {
            self.collect_per_function_rows(report)
        };

        if rows.is_empty() {
            println!("  (no obligations discharged in this run)");
            println!();
            return;
        }

        let mut sorted = rows;
        sorted.sort_by(|a, b| b.1.cmp(&a.1));
        let take = sorted.len().min(10);

        println!(
            "  {:<40} {:>12} {:>10}",
            "obligation", "time (ms)", "share %"
        );
        println!("  {}", "-".repeat(64));

        let total_ms: f64 = sorted.iter().map(|(_, d)| d.as_secs_f64() * 1000.0).sum();

        for (name, elapsed) in sorted.iter().take(take) {
            let ms = elapsed.as_secs_f64() * 1000.0;
            let share = if total_ms > 0.0 {
                100.0 * ms / total_ms
            } else {
                0.0
            };
            println!("  {:<40} {:>12.1} {:>9.1}%", name.as_str(), ms, share);
        }

        if sorted.len() > take {
            println!(
                "  (… {} more obligations omitted; pass --export to dump full list)",
                sorted.len() - take
            );
        }

        println!();
    }

    /// Collect rows from instrumented per-obligation timings.
    /// Row label is `function.obligation` so the renderer can
    /// tell which function each obligation came from.
    fn collect_per_obligation_rows(&self, report: &VerificationReport) -> Vec<(Text, Duration)> {
        let mut rows = Vec::new();
        for (fn_name, timings) in &report.obligation_timings {
            for (label, elapsed) in timings {
                let composite = Text::from(format!("{}.{}", fn_name.as_str(), label.as_str()));
                rows.push((composite, *elapsed));
            }
        }
        rows
    }

    /// Collect rows from function-granular aggregate timings.
    /// Used when obligation-level instrumentation is
    /// unavailable. One row per function.
    fn collect_per_function_rows(&self, report: &VerificationReport) -> Vec<(Text, Duration)> {
        let mut rows = Vec::new();
        for (name, result) in &report.results {
            let elapsed = match result {
                VerificationResult::Proved { elapsed } | VerificationResult::Theorem { elapsed, .. } => Some(*elapsed),
                VerificationResult::Failed { elapsed, .. }
                | VerificationResult::OpenObligation { elapsed, .. } => Some(*elapsed),
                VerificationResult::Timeout { elapsed, .. } => Some(*elapsed),
                VerificationResult::Skipped | VerificationResult::NoObligations => None,
            };
            if let Some(e) = elapsed {
                rows.push((name.clone(), e));
            }
        }
        rows
    }

    /// Emit newline-delimited JSON LSP-format diagnostics for every
    /// failed / timed-out verification result. Gated on
    /// `VERUM_LSP_MODE=1`. Each line is a single
    /// `textDocument/publishDiagnostics` payload that an external
    /// JSON-RPC adapter can forward directly to the IDE.
    ///
    /// Schema per line:
    ///
    ///  { "function": "<name>",
    ///  "severity": "error" | "warning",
    ///  "message": "<one-line summary>",
    ///  "elapsed_ms": <number>,
    ///  "counterexample": "<string>" | null }
    ///
    /// We deliberately emit a Verum-flavored JSON object rather than a
    /// verbatim LSP `Diagnostic` — the LSP shape needs `range`
    /// (start/end line+column), which the verifier doesn't track at
    /// function granularity. The adapter responsible for piping
    /// through JSON-RPC attaches the range from the LSP document's
    /// symbol index using the `function` field as the lookup key.
    fn emit_lsp_diagnostics(&self, report: &VerificationReport) {
        for (name, result) in &report.results {
            let (severity, message, elapsed_ms, counterexample): (
                &str,
                String,
                f64,
                Option<String>,
            ) = match result {
                VerificationResult::NoObligations => ("info", "no_obligations".into(), 0.0, None),
                VerificationResult::Theorem { evidence, elapsed } => (
                    if *evidence == ProofEvidence::TacticDischarge { "info" } else { "warning" },
                    evidence.status().to_owned(), elapsed.as_secs_f64() * 1000.0, None,
                ),
                VerificationResult::Proved { elapsed } => (
                    "info",
                    "proved".to_string(),
                    elapsed.as_secs_f64() * 1000.0,
                    None,
                ),
                VerificationResult::OpenObligation { status, diagnostic, elapsed } => (
                    "error",
                    format!("{}: {}", status.label(), diagnostic),
                    elapsed.as_secs_f64() * 1000.0,
                    None,
                ),
                VerificationResult::Failed {
                    elapsed,
                    counterexample,
                } => (
                    "error",
                    "verification failed".to_string(),
                    elapsed.as_secs_f64() * 1000.0,
                    counterexample.as_ref().map(|t| t.as_str().to_string()),
                ),
                VerificationResult::Timeout { elapsed, timeout } => (
                    "warning",
                    format!(
                        "verification timed out after {:.1}s (budget: {:.1}s)",
                        elapsed.as_secs_f64(),
                        timeout.as_secs_f64()
                    ),
                    elapsed.as_secs_f64() * 1000.0,
                    None,
                ),
                VerificationResult::Skipped => ("warning", BUDGET_EXHAUSTED.into(), 0.0, None),
            };

            // Hand-roll the JSON to avoid dragging the full
            // serde_json dependency graph into the LSP emission
            // path. Fields are simple strings + numbers; escape
            // quotes and backslashes.
            let ce_json: String = match counterexample {
                Some(ref ce) => format!("\"{}\"", Self::json_escape(ce.as_str())),
                None => "null".to_string(),
            };
            println!(
                "{{\"function\":\"{}\",\"severity\":\"{}\",\"message\":\"{}\",\"elapsed_ms\":{:.1},\"counterexample\":{}}}",
                Self::json_escape(name.as_str()),
                severity,
                Self::json_escape(&message),
                elapsed_ms,
                ce_json
            );
        }
    }

    /// JSON-escape a string. Handles the minimum set of characters
    /// the JSON spec requires: `"`, `\`, newline, tab. Extended
    /// Unicode escapes would be overkill for our diagnostic payload.
    fn json_escape(s: &str) -> String {
        let mut out = String::with_capacity(s.len());
        for ch in s.chars() {
            match ch {
                '"' => out.push_str("\\\""),
                '\\' => out.push_str("\\\\"),
                '\n' => out.push_str("\\n"),
                '\r' => out.push_str("\\r"),
                '\t' => out.push_str("\\t"),
                c if (c as u32) < 0x20 => {
                    out.push_str(&format!("\\u{:04x}", c as u32));
                }
                c => out.push(c),
            }
        }
        out
    }

    /// Display cache statistics
    fn display_cache_stats(&self, report: &VerificationReport) {
        let stats = self.cache.stats();
        if stats.cache_hits == 0 && stats.cache_misses == 0 {
            return; // No cache activity
        }

        println!("{}", "\nCache Statistics:".bold());
        println!("{}", "=".repeat(60));

        let total_time = report.total_time();
        print!("{}", stats.format_report(total_time).as_str());

        if let Some(expired) = self.cache.count_expired().checked_sub(0) {
            if expired > 0 {
                println!("Cache evictions:  {} (TTL expired)", expired);
            }
        }

        println!();
    }

    /// Export verification results to JSON
    fn export_json(&self, report: &VerificationReportJson, lsp: bool) -> Result<()> {
        let json_path = self
            .session
            .options()
            .verification_json_path
            .clone()
            .unwrap_or_else(|| "verification_report.json".into());

        let json_str = serde_json::to_string_pretty(report)
            .context("Failed to serialize verification report")?;

        let input = self.session.options().input.canonicalize()?;
        if json_path.canonicalize().is_ok_and(|path| path == input) {
            anyhow::bail!("Choose an --export path different from the source file");
        }
        // Publish only a complete report. A previous report may share an
        // inode with another file, so never truncate the destination in place.
        let parent = json_path.parent().filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| std::path::Path::new("."));
        let mut file = tempfile::NamedTempFile::new_in(parent)
            .with_context(|| format!("Failed to create {}", json_path.display()))?;

        file.write_all(json_str.as_bytes())
            .with_context(|| format!("Failed to write to {}", json_path.display()))?;
        file.persist(&json_path)
            .with_context(|| format!("Failed to publish {}", json_path.display()))?;

        if !lsp {
            println!("Exported verification report to: {}", json_path.display());
        }

        Ok(())
    }
}

/// Verification result for a single function
#[derive(Debug, Clone)]
pub enum VerificationResult {    /// No contract, refinement or body obligation was generated for this function.
    NoObligations,
    /// Evidence produced by the tactic frontend for a source theorem.
    Theorem {
        evidence: ProofEvidence,
        elapsed: Duration,
    },
    /// Successfully proved all refinements
    Proved { elapsed: Duration },

    /// Unresolved obligation or failed policy check without a model.
    OpenObligation {
        status: OpenObligation,
        diagnostic: Text,
        elapsed: Duration,
    },
    /// Verification failed with counterexample
    Failed {
        counterexample: Option<Text>,
        elapsed: Duration,
    },

    /// Verification timeout
    Timeout {
        elapsed: Duration,
        timeout: Duration,
    },

    /// Not started because the verification budget was exhausted.
    Skipped,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OpenObligation {
    Unproved,
    Interrupted,
    Inconclusive,
}

impl OpenObligation {
    fn label(self) -> &'static str {
        match self {
            Self::Unproved => "failed",
            Self::Interrupted => "interrupted",
            Self::Inconclusive => "inconclusive",
        }
    }
}

impl VerificationResult {
    fn obligation_failure(
        kind: ProofFailureKind,
        diagnostic: Text,
        elapsed: Duration,
        timeout: Duration,
    ) -> Self {
        let status = match kind {
            ProofFailureKind::Timeout => return Self::Timeout { elapsed, timeout },
            ProofFailureKind::Counterexample => {
                return Self::Failed {
                    counterexample: Some(diagnostic),
                    elapsed,
                };
            }
            ProofFailureKind::Unproved => OpenObligation::Unproved,
            ProofFailureKind::Interrupted => OpenObligation::Interrupted,
            ProofFailureKind::Inconclusive => OpenObligation::Inconclusive,
        };
        Self::OpenObligation {
            status,
            diagnostic,
            elapsed,
        }
    }
}

// Record failures and timeouts too. An early return must not erase the slow clause.
struct ObligationTimer<'a> {
    scratch: &'a std::cell::RefCell<List<(Text, Duration)>>,
    label: Text,
    start: Instant,
}

impl Drop for ObligationTimer<'_> {
    fn drop(&mut self) {
        let elapsed = self.start.elapsed();
        self.scratch.borrow_mut().push((std::mem::take(&mut self.label), elapsed));
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TimingRow {
    pub name: Text,
    pub secs: f64,
}

impl TimingRow {
    fn new(name: Text, duration: Duration) -> Self {
        Self { name, secs: duration.as_secs_f64() }
    }
}

/// Analysis, preparation and verification partition the command through
/// completion of the report. Nested measurements are never added to this total.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct VerificationTimings {
    pub analysis_secs: f64,
    /// Recorded parts of analysis, scoped to this invocation.
    pub analysis_phases: List<TimingRow>,
    pub preparation_secs: f64,
    pub verification_secs: f64,
    /// Direct SAT calls for requires and ensures only. Body VC discharge
    /// and tactic execution are part of verification_secs.
    pub contract_queries: usize,
    pub contract_solver_secs: f64,
    /// SAT checks on body VCs, excluding translation, model and blame work.
    pub body_queries: usize,
    pub body_solver_secs: f64,
    pub obligations: List<TimingRow>,
}

/// Complete verification report
#[derive(Debug, Clone)]
pub struct VerificationReport {
    results: List<(Text, VerificationResult)>,
    start_time: Instant,
    elapsed: Maybe<Duration>,
    preparation: Duration,
    timings: Maybe<VerificationTimings>,
    /// Attempted obligations in execution order, grouped by function.
    obligation_timings: List<(Text, List<(Text, Duration)>)>,
}

impl VerificationReport {
    /// Create a new empty verification report
    pub fn new() -> Self {
        Self {
            elapsed: None,
            preparation: Duration::ZERO,
            timings: None,
            obligation_timings: List::new(),
            results: List::new(),
            start_time: Instant::now(),
        }
    }

    /// Add a verification result for a function
    /// The names of every obligation that did not verify — whatever
    /// the reason. A caller asserting that a claim is STATEABLE reads
    /// this: it must not contain the claim's name.
    pub fn failed_names(&self) -> Vec<&str> {
        self.results
            .iter()
            .filter(|(_, r)| !matches!(r, VerificationResult::NoObligations | VerificationResult::Proved { .. } | VerificationResult::Theorem { evidence: ProofEvidence::TacticDischarge, .. }))
            .map(|(n, _)| n.as_str())
            .collect()
    }

    pub fn add_result(&mut self, name: Text, result: VerificationResult) {
        self.results.push((name, result));
    }

    /// Record per-obligation timings for a function.
    ///
    /// Called by instrumentation-aware verifiers after
    /// discharging each obligation. Labels are caller-chosen
    /// (typical: `"pre"`, `"post"`, `"refinement(x)"`,
    /// `"loop_inv(i)"`, `"termination"`) — the renderer
    /// displays them verbatim.
    ///
    /// Multiple calls for the same function name append to
    /// the existing timing list, preserving discharge order.
    pub fn add_obligation_timings(&mut self, function: Text, timings: List<(Text, Duration)>) {
        // Look up existing entry for this function; append or
        // create. List<(K, V)> is the stdlib pattern for
        // order-preserving maps — we match it here.
        for (name, existing) in self.obligation_timings.iter_mut() {
            if name.as_str() == function.as_str() {
                for t in timings {
                    existing.push(t);
                }
                return;
            }
        }
        self.obligation_timings.push((function, timings));
    }

    /// Return the per-obligation timings for `function`, or
    /// empty if none were recorded.
    pub fn obligation_timings_for(&self, function: &str) -> &[(Text, Duration)] {
        for (name, timings) in &self.obligation_timings {
            if name.as_str() == function {
                return timings.as_slice();
            }
        }
        &[]
    }

    /// Total number of recorded obligations across every
    /// function in the report. Zero when no instrumentation
    /// is available — the caller should fall back to the
    /// function-granular view.
    pub fn total_obligation_count(&self) -> usize {
        self.obligation_timings.iter().map(|(_, t)| t.len()).sum()
    }

    /// Count of successfully proved functions
    pub fn num_proved(&self) -> usize {
        self.results
            .iter()
            .filter(|(_, r)| matches!(r, VerificationResult::Proved { .. }))
            .count()
    }

    pub fn num_without_obligations(&self) -> usize {
        self.results
            .iter()
            .filter(|(_, r)| matches!(r, VerificationResult::NoObligations))
            .count()
    }

    pub fn num_with_evidence(&self, kind: ProofEvidence) -> usize {
        self.results.iter().filter(|(_, r)| matches!(r, VerificationResult::Theorem { evidence, .. } if *evidence == kind)).count()
    }

    /// Count of failed verifications
    pub fn num_failed(&self) -> usize {
        self.results
            .iter()
            .filter(|(_, r)| matches!(r, VerificationResult::Failed { .. } | VerificationResult::OpenObligation { .. }))
            .count()
    }

    /// Count of timed out verifications
    pub fn num_timeout(&self) -> usize {
        self.results
            .iter()
            .filter(|(_, r)| matches!(r, VerificationResult::Timeout { .. }))
            .count()
    }

    /// Count of requested targets skipped for lack of budget.
    pub fn num_skipped(&self) -> usize {
        self.results
            .iter()
            .filter(|(_, r)| matches!(r, VerificationResult::Skipped))
            .count()
    }

    /// Check if any verification failed
    pub fn has_failures(&self) -> bool {
        self.num_failed() > 0
    }

    /// Completed runs include analysis and exclude formatting / file I/O.
    pub fn total_time(&self) -> Duration {
        self.elapsed.unwrap_or_else(|| self.start_time.elapsed())
    }

    /// Convert to JSON representation
    pub fn to_json(&self) -> VerificationReportJson {
        let results: List<_> = self
            .results
            .iter()
            .map(|(name, result)| {
                let (status, elapsed, counterexample) = match result {
                    VerificationResult::Theorem { evidence, elapsed } =>
                        (evidence.status().to_owned(), Some(elapsed.as_secs_f64()), None),
                    VerificationResult::Proved { elapsed } => {
                        ("proved".to_string(), Some(elapsed.as_secs_f64()), None)
                    }
                    VerificationResult::Failed {
                        elapsed,
                        counterexample,
                    } => (
                        "failed".to_string(),
                        Some(elapsed.as_secs_f64()),
                        counterexample.clone().map(|t| t.to_string()),
                    ),
                    VerificationResult::OpenObligation { status, elapsed, .. } => {
                        (status.label().to_owned(), Some(elapsed.as_secs_f64()), None)
                    }
                    VerificationResult::Timeout { elapsed, .. } => {
                        ("timeout".to_string(), Some(elapsed.as_secs_f64()), None)
                    }
                    VerificationResult::Skipped => ("skipped".to_string(), None, None),
                    VerificationResult::NoObligations => ("no_obligations".to_string(), None, None),
                };

                FunctionResultJson {
                    function: name.to_string(),
                    status,
                    elapsed_secs: elapsed,
                    counterexample,
                    diagnostic: match result {
                        VerificationResult::OpenObligation { diagnostic, .. } => Some(diagnostic.clone()),
                        VerificationResult::Skipped => Some(BUDGET_EXHAUSTED.into()),
                        _ => None,
                    },
                }
            })
            .collect();

        VerificationReportJson {
            total_functions: self.results.len(),
            proved: self.num_proved(),
            no_obligations: self.num_without_obligations(),
            tactic_checked: self.num_with_evidence(ProofEvidence::TacticDischarge),
            assumed: self.num_with_evidence(ProofEvidence::Assumed),
            admitted: self.num_with_evidence(ProofEvidence::Admitted),
            failed: self.num_failed(),
            timeout: self.num_timeout(),
            skipped: self.num_skipped(),
            total_time_secs: self.total_time().as_secs_f64(),
            timings: self.timings.clone(),
            results,
        }
    }
}

/// Outcome of a CVC5 fallback discharge.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Cvc5Outcome {
    /// Negation of the claim is Unsat — the claim is valid.
    Valid,
    /// The weaker fallback query is satisfiable.
    Invalid,
    Timeout,
    /// Solver returned Unknown or initialisation failed.
    Unknown,
}

enum VerifyError {
    Existing(VerificationError),
    Stopped(SolverStop, Text),
    /// Verification failed; the optional counterexample carries the
    /// SMT model that witnessed the failure.
    Failed(Text, Option<verum_smt::CounterExample>),
}

impl VerifyError {
    fn precondition_verdict(
        result: z3::SatResult,
        reason: verum_common::Maybe<&str>,
    ) -> Result<(), Self> {
        match result {
            z3::SatResult::Sat => Ok(()),
            z3::SatResult::Unsat => Err(Self::Failed(
                "Preconditions are contradictory (unsatisfiable)".into(),
                None,
            )),
            z3::SatResult::Unknown => Err(Self::Stopped(
                SolverStop::from_z3(reason),
                "requires".into(),
            )),
        }
    }

    /// Keep the profiler's existing error type and retain the typed
    /// solver stop for the report before rendering the diagnostic.
    fn classify(
        self,
        name: &str,
        elapsed: Duration,
        timeout: Duration,
    ) -> (VerificationError, VerificationResult) {
        let cost = || verum_smt::VerificationCost::new(name.into(), elapsed, false);
        let failure = match self {
            Self::Existing(error) => error,
            Self::Failed(constraint, counterexample) => VerificationError::CannotProve {
                constraint,
                counterexample,
                cost: cost(),
                suggestions: List::new(),
            },
            Self::Stopped(stop, phase) => {
                let kind = ProofFailureKind::from(&stop);
                let message: Text = format!("{phase}: {stop}").into();
                let error = match stop {
                    SolverStop::Timeout => VerificationError::Timeout {
                        constraint: phase,
                        timeout,
                        cost: cost().with_timeout(),
                    },
                    _ => VerificationError::Unknown(message.clone()),
                };
                return (
                    error,
                    VerificationResult::obligation_failure(kind, message, elapsed, timeout),
                );
            }
        };
        let verdict = match &failure {
            VerificationError::CannotProve {
                counterexample: Some(model),
                ..
            } => VerificationResult::Failed {
                counterexample: Some(model.format_with_suggestions(&[])),
                elapsed,
            },
            VerificationError::CannotProve { constraint, .. } => {
                VerificationResult::obligation_failure(
                    ProofFailureKind::Unproved,
                    constraint.clone(),
                    elapsed,
                    timeout,
                )
            }
            VerificationError::Timeout { timeout, .. } => VerificationResult::Timeout {
                elapsed,
                timeout: *timeout,
            },
            other => VerificationResult::obligation_failure(
                ProofFailureKind::Inconclusive,
                other.to_string().into(),
                elapsed,
                timeout,
            ),
        };
        (failure, verdict)
    }
}

/// Extract a structured [`verum_smt::CounterExample`] from a Z3
/// model. Iterates every 0-arity declaration in the model and
/// records its value as a [`CounterExampleValue`]. Complex values
/// (records, arrays, non-finite bitvectors) fall through to
/// `Unknown(text)` with the Z3 display form so users still see
/// something actionable.
fn build_counterexample_from_model(
    model: &z3::Model,
    func: &FunctionDecl,
) -> Result<verum_smt::CounterExample, (Text, Text)> {
    use verum_common::{Map, Text};
    use verum_smt::{CounterExample, CounterExampleValue};

    let mut assignments: Map<Text, CounterExampleValue> = Map::new();

    for decl in model.iter() {
        // Only 0-ary constants carry a concrete value; functions are
        // handled separately via `advanced_model::CompleteFunctionModel`
        // when refinements need them.
        if decl.arity() != 0 {
            continue;
        }
        let name = decl.name().to_string();
        let applied = decl.apply(&[]);
        let evaluated = match model.eval(&applied, true) {
            Some(v) => v,
            None => continue,
        };
        let as_text = evaluated.as_int().and_then(|i| i.as_i64())
            .map_or_else(|| evaluated.to_string(), |i| i.to_string());
        if let Some(ty) = witness::input(func, &name) {
            if verum_verification::vcgen::slice_element(ty).is_some() {
                return Err((name.into(), "contract model has no typed slice contents or length".into()));
            }
            if let Some(value) = witness::check_number(ty, &as_text)
                .map_err(|reason| (Text::from(name.as_str()), reason))?
            {
                assignments.insert(name.into(), value);
                continue;
            }
        }

        // Try to narrow the Z3 AST into a typed counterexample value.
        // The Z3 bindings don't expose a stable "AST kind" API, so we
        // fall back on parsing the display form — reliable for the
        // primitive sorts verification actually hits (Int, Bool, Real,
        // BitVector-as-hex, String).
        let value = if let Ok(i) = as_text.parse::<i64>() {
            CounterExampleValue::Int(i)
        } else if as_text == "true" {
            CounterExampleValue::Bool(true)
        } else if as_text == "false" {
            CounterExampleValue::Bool(false)
        } else if let Ok(f) = as_text.parse::<f64>() {
            CounterExampleValue::Float(f)
        } else if as_text.starts_with('"') && as_text.ends_with('"') && as_text.len() >= 2 {
            CounterExampleValue::Text(Text::from(&as_text[1..as_text.len() - 1]))
        } else {
            CounterExampleValue::Unknown(Text::from(as_text.clone()))
        };

        assignments.insert(Text::from(name.as_str()), value);
    }

    Ok(CounterExample::new(assignments, Text::from("postcondition violation")))
}

// ==================== JSON Export Structures ====================

/// JSON representation of verification report
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct VerificationReportJson {
    pub total_functions: usize,
    pub proved: usize,
    #[serde(default)]
    pub no_obligations: usize,
    #[serde(default)]
    pub tactic_checked: usize,
    #[serde(default)]
    pub assumed: usize,
    #[serde(default)]
    pub admitted: usize,
    pub failed: usize,
    pub timeout: usize,
    pub skipped: usize,
    pub total_time_secs: f64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub timings: Maybe<VerificationTimings>,
    pub results: List<FunctionResultJson>,
}

/// Completed checks have a typed failure independent of UI text. An error
/// outside this set (e.g. a parser or I/O error) is a command failure.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VerificationFailure {
    Failed,
    Timeout,
    Incomplete,
    BudgetExceeded(Duration),
    BudgetExhausted(usize),
}

impl std::fmt::Display for VerificationFailure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Failed => f.write_str("Verification failed"),
            Self::Timeout => f.write_str("Verification timed out"),
            Self::Incomplete => f.write_str(
                "Verification contains theorem obligations without a completed proof",
            ),
            Self::BudgetExceeded(over) => {
                write!(f, "Verification budget exceeded by {:.1}s", over.as_secs_f64())
            }
            Self::BudgetExhausted(count) => write!(f, "{BUDGET_EXHAUSTED}: {count} target(s) skipped"),
        }
    }
}

impl std::error::Error for VerificationFailure {}

impl VerificationReportJson {
    fn check_verdict(&self) -> Result<()> {
        if self.failed > 0 {
            return Err(VerificationFailure::Failed.into());
        }
        if self.timeout > 0 {
            return Err(VerificationFailure::Timeout.into());
        }
        if self.assumed > 0 || self.admitted > 0 {
            return Err(VerificationFailure::Incomplete.into());
        }
        Ok(())
    }
}

/// JSON representation of a single function result
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FunctionResultJson {
    pub function: String,
    pub status: String,
    pub elapsed_secs: Option<f64>,
    pub counterexample: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub diagnostic: Maybe<Text>,
}

// ==================== Budget Tracking ====================

const BUDGET_EXHAUSTED: &str = "verification budget exhausted";

/// Tracks verification budget and slow functions
pub struct BudgetTracker {
    /// Total budget (None = unlimited)
    budget: Option<Duration>,
    /// Slow function threshold
    slow_threshold: Duration,
    /// Time spent so far
    time_spent: Duration,
    /// Function times
    function_times: Map<Text, Duration>,
}

impl BudgetTracker {
    pub fn new(budget: Option<Duration>, slow_threshold: Duration) -> Self {
        Self {
            budget,
            slow_threshold,
            time_spent: Duration::ZERO,
            function_times: Map::new(),
        }
    }

    pub fn add_time(&mut self, elapsed: Duration, function_name: Text) {
        self.time_spent += elapsed;
        self.function_times.insert(function_name, elapsed);
    }

    /// At the limit there is no time to start another target.
    pub fn should_stop(&self) -> bool {
        if let Some(budget) = self.budget {
            self.time_spent >= budget
        } else {
            false
        }
    }

    /// Finishing exactly on the limit is permitted.
    pub fn is_exceeded(&self) -> bool {
        if let Some(budget) = self.budget {
            self.time_spent > budget
        } else {
            false
        }
    }

    /// Equality is successful only when no requested target was skipped.
    fn check_completion(&self, skipped: usize) -> Result<()> {
        if self.is_exceeded() {
            return Err(VerificationFailure::BudgetExceeded(self.exceeded_by()).into());
        }
        if skipped != 0 {
            return Err(VerificationFailure::BudgetExhausted(skipped).into());
        }
        Ok(())
    }

    pub fn exceeded_by(&self) -> Duration {
        if let Some(budget) = self.budget {
            if self.time_spent > budget {
                return self.time_spent - budget;
            }
        }
        Duration::ZERO
    }

    pub fn get_slow_functions(&self) -> List<(Text, Duration)> {
        let mut slow: List<_> = self
            .function_times
            .iter()
            .filter(|(_, time)| **time > self.slow_threshold)
            .map(|(name, time)| (name.clone(), *time))
            .collect();

        // Sort by time descending
        slow.sort_by(|a, b| b.1.cmp(&a.1));
        slow
    }

    pub fn remaining_budget(&self) -> Option<Duration> {
        self.budget.map(|b| {
            if self.time_spent < b {
                b - self.time_spent
            } else {
                Duration::ZERO
            }
        })
    }
}

#[cfg(test)]
#[path = "../tests/unit/function_verdicts.rs"]
mod function_verdicts;

/// Unwrap outer reference wrappers (`&T`, `&mut T`, `&checked T`, `&unsafe T`)
/// with an explicit depth bound so receiver/parameter aliases resolve cleanly.
fn unwrap_reference_type(mut ty: &Type) -> &Type {
    for _ in 0..16 {
        match &ty.kind {
            TypeKind::Reference { inner, .. }
            | TypeKind::CheckedReference { inner, .. }
            | TypeKind::UnsafeReference { inner, .. } => ty = inner,
            _ => break,
        }
    }
    ty
}

/// Replace `Self` occurrences inside a method return type with the enclosing
/// implementation's target type (depth-bounded, zero unbounded recursion).
fn substitute_self_type(ty: &Type, self_ty: &Type, depth: usize) -> Type {
    if depth >= 32 {
        return ty.clone();
    }
    let kind = match &ty.kind {
        TypeKind::Path(path) if path.as_ident().is_some_and(|id| id.as_str() == "Self") => {
            return self_ty.clone();
        }
        TypeKind::Reference { mutable, inner } => TypeKind::Reference {
            mutable: *mutable,
            inner: verum_common::Heap::new(substitute_self_type(inner, self_ty, depth + 1)),
        },
        TypeKind::CheckedReference { mutable, inner } => TypeKind::CheckedReference {
            mutable: *mutable,
            inner: verum_common::Heap::new(substitute_self_type(inner, self_ty, depth + 1)),
        },
        TypeKind::UnsafeReference { mutable, inner } => TypeKind::UnsafeReference {
            mutable: *mutable,
            inner: verum_common::Heap::new(substitute_self_type(inner, self_ty, depth + 1)),
        },
        TypeKind::Generic { base, args } => TypeKind::Generic {
            base: verum_common::Heap::new(substitute_self_type(base, self_ty, depth + 1)),
            args: args
                .iter()
                .map(|arg| match arg {
                    verum_ast::ty::GenericArg::Type(t) => {
                        verum_ast::ty::GenericArg::Type(substitute_self_type(t, self_ty, depth + 1))
                    }
                    other => other.clone(),
                })
                .collect(),
        },
        TypeKind::Tuple(elems) => TypeKind::Tuple(
            elems
                .iter()
                .map(|t| substitute_self_type(t, self_ty, depth + 1))
                .collect(),
        ),
        TypeKind::Refined { base, predicate } => TypeKind::Refined {
            base: verum_common::Heap::new(substitute_self_type(base, self_ty, depth + 1)),
            predicate: predicate.clone(),
        },
        _ => return ty.clone(),
    };
    Type::new(kind, ty.span)
}

fn compact_no_ws(raw: &str) -> String {
    raw.chars().filter(|c| !c.is_whitespace()).collect()
}

fn format_path_compact(path: &verum_ast::ty::Path) -> String {
    let mut parts: Vec<String> = Vec::new();
    for seg in path.segments.iter() {
        match seg {
            verum_ast::ty::PathSegment::Name(id) => parts.push(id.as_str().to_string()),
            verum_ast::ty::PathSegment::SelfValue => parts.push("self".to_string()),
            verum_ast::ty::PathSegment::Super => parts.push("super".to_string()),
            verum_ast::ty::PathSegment::Cog => parts.push("cog".to_string()),
            verum_ast::ty::PathSegment::Relative => parts.push(".".to_string()),
        }
    }
    parts.join(".")
}

fn format_generic_args_compact(args: &[verum_ast::ty::GenericArg]) -> String {
    let mut parts: Vec<String> = Vec::new();
    for arg in args {
        match arg {
            verum_ast::ty::GenericArg::Type(t) => {
                parts.push(compact_no_ws(verum_ast::pretty::format_type(t).as_str()));
            }
            verum_ast::ty::GenericArg::Const(e) => {
                parts.push(compact_no_ws(verum_ast::pretty::format_expr(e).as_str()));
            }
            verum_ast::ty::GenericArg::Lifetime(lt) => parts.push(lt.name.as_str().to_string()),
            verum_ast::ty::GenericArg::Binding(b) => parts.push(format!(
                "{}={}",
                b.name.as_str(),
                compact_no_ws(verum_ast::pretty::format_type(&b.ty).as_str())
            )),
        }
    }
    parts.join(",")
}

/// Canonical owner spelling for an `implement` block matching
/// `scripts/ci/proof_gate.py`'s `contract_goals()` label convention (T6121).
pub fn format_impl_owner(kind: &verum_ast::decl::ImplKind) -> Text {
    match kind {
        verum_ast::decl::ImplKind::Inherent(ty) => {
            Text::from(compact_no_ws(verum_ast::pretty::format_type(ty).as_str()))
        }
        verum_ast::decl::ImplKind::Protocol {
            protocol,
            protocol_args,
            for_type,
        } => {
            let proto = format_path_compact(protocol);
            let proto_full = if protocol_args.is_empty() {
                proto
            } else {
                format!("{}<{}>", proto, format_generic_args_compact(protocol_args))
            };
            let target = compact_no_ws(verum_ast::pretty::format_type(for_type).as_str());
            Text::from(format!("{} for {}", proto_full, target))
        }
    }
}

/// Canonical method label for `implement` methods:
/// `method Type<Args>.name` or `method Proto<Args> for Type<Args>.name`.
pub fn format_impl_method_label(kind: &verum_ast::decl::ImplKind, method_name: &str) -> Text {
    let owner = format_impl_owner(kind);
    Text::from(format!("method {}.{}", owner.as_str(), method_name))
}

/// Canonical method label for `protocol` method specifications:
/// `method protocol Proto.name`.
pub fn format_protocol_method_label(proto_name: &str, method_name: &str) -> Text {
    Text::from(format!("method protocol {}.{}", proto_name, method_name))
}

#[cfg(test)]
mod trust_level_tests {
    use super::*;


    #[test]
    fn return_refinement_synthesis_rewrites_binder_to_result() {
        // T0678 — the soundness hole was a refined-return-only
        // function generating NO postcondition obligation at all.
        // Pin the synthesis contract: an inline `Int{ it == n + 1000 }`
        // return type yields exactly one implicit ensures whose binder
        // occurrences are rewritten to `result` (so the postcondition
        // pipeline's body->result binding applies), with the parameter
        // reference `n` left intact.
        use verum_ast::expr::{Expr, ExprKind};
        use verum_ast::ty::{Ident, Path, RefinementPredicate, Type, TypeKind};
        use verum_common::span::Span;

        let sp = Span::default();
        let ident_expr = |name: &str| {
            Expr::new(
                ExprKind::Path(Path::single(Ident::new(verum_common::Text::from(name), sp))),
                sp,
            )
        };
        // it == n  (the arithmetic tail is irrelevant to the rewrite)
        let pred_expr = Expr::new(
            ExprKind::Binary {
                op: verum_ast::expr::BinOp::Eq,
                left: verum_common::Heap::new(ident_expr("it")),
                right: verum_common::Heap::new(ident_expr("n")),
            },
            sp,
        );
        let ret_ty = Type::new(
            TypeKind::Refined {
                base: verum_common::Heap::new(Type::new(
                    TypeKind::Path(Path::single(Ident::new(verum_common::Text::from("Int"), sp))),
                    sp,
                )),
                predicate: verum_common::Heap::new(RefinementPredicate {
                    expr: pred_expr,
                    binding: verum_common::Maybe::None,
                    span: sp,
                }),
            },
            sp,
        );
        let out = synthesize_return_refinement_ensures_impl(
            &Some(ret_ty),
            &std::collections::HashMap::new(),
        );
        assert_eq!(out.len(), 1, "one implicit ensures per refined return");
        let rendered = format!("{:?}", out[0]);
        assert!(rendered.contains("result"), "binder rewritten to result: {rendered}");
        assert!(!rendered.contains("\"it\""), "no bare `it` remains: {rendered}");
        assert!(rendered.contains("\"n\""), "parameter reference survives: {rendered}");
        // An unrefined return synthesizes nothing.
        assert!(synthesize_return_refinement_ensures_impl(&None, &std::collections::HashMap::new()).is_empty());
    }

    #[test]
    fn parse_trust_level_default_is_signatures() {
        // Pin: missing / empty trust strings default to the documented
        // safe baseline. Anything else would mean a `verum.toml` that
        // declares only `distributed_cache = "..."` (no trust line)
        // silently downgrades to a different trust stance.
        assert_eq!(parse_trust_level(None), VerifyTrustLevel::Signatures);
        assert_eq!(parse_trust_level(Some("")), VerifyTrustLevel::Signatures);
        assert_eq!(parse_trust_level(Some("   ")), VerifyTrustLevel::Signatures);
    }

    #[test]
    fn parse_trust_level_recognises_documented_values() {
        // Pin: the three documented trust stances ("all",
        // "signatures", "signatures_and_expiry") parse to the
        // matching `TrustLevel` variant. Case-insensitive; surrounding
        // whitespace tolerated. Locks the contract surface so a typo
        // in the verum.toml schema docs can't drift the parser.
        assert_eq!(parse_trust_level(Some("all")), VerifyTrustLevel::All);
        assert_eq!(parse_trust_level(Some("ALL")), VerifyTrustLevel::All);
        assert_eq!(
            parse_trust_level(Some("signatures")),
            VerifyTrustLevel::Signatures
        );
        assert_eq!(
            parse_trust_level(Some(" Signatures ")),
            VerifyTrustLevel::Signatures
        );
        assert_eq!(
            parse_trust_level(Some("signatures_and_expiry")),
            VerifyTrustLevel::SignaturesAndExpiry
        );
        assert_eq!(
            parse_trust_level(Some("Signatures_And_Expiry")),
            VerifyTrustLevel::SignaturesAndExpiry
        );
    }

    #[test]
    fn parse_trust_level_unknown_falls_back_to_signatures() {
        // Pin: load-bearing safety contract — an unknown value MUST
        // never silently downgrade trust to `All`. Defaults to the
        // safe baseline and emits a warning (not asserted here; the
        // warning travels via `tracing` and is part of the user-
        // visible story, not the wire contract).
        assert_eq!(
            parse_trust_level(Some("trust_everything")),
            VerifyTrustLevel::Signatures
        );
        assert_eq!(
            parse_trust_level(Some("none")),
            VerifyTrustLevel::Signatures
        );
        assert_eq!(parse_trust_level(Some("0")), VerifyTrustLevel::Signatures);
    }
}
