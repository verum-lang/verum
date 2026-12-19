//! Live CBGR Escape-Analysis Heatmap & Proof Infoview for Verum Studio (Milestone S4).
//!
//! Provides two Verum-native intelligence surfaces that no general-purpose IDE can match:
//! 1. **CBGR Reference Tier Heatmap (`cbgr_heatmap`)**: scans every `&T`, `&mut T`,
//!    `&checked T`, `&checked mut T`, `&unsafe T`, and `&unsafe mut T` in the open
//!    `.vr` document, classifies its reference tier and escape safety (`NoEscape`
//!    local/parameter eligibility), and computes exact replacement spans for 1-click
//!    zero-cost promotion (`&` -> `&checked`, saving ~15ns per dereference).
//! 2. **Proof Infoview (`proof_infoview`)**: extracts every `theorem`, `lemma`,
//!    `corollary`, `axiom`, and contract-annotated function (`requires`/`ensures`),
//!    structured proof steps (`have`/`show`/`suffices`/`calc`/`cases`), verification
//!    strategy (`@verify(...)`), and live Anti-Reward-Hacking honesty status
//!    (`ARH-001..007`, `ATS-V-AP-043`) synced to the active cursor line.
//!
//! 100% solver-agnostic: third-party SMT engine names never appear anywhere.

use crate::verify_gate::{GateFinding, GateSeverity, impl_owner_label, verify_parsed_module};
use verum_common::Map;
use serde::Serialize;
use verum_ast::{
    FileId, ItemKind, Module,
    decl::{FunctionDecl, FunctionParamKind, ImplItemKind, ProofBody, ProofStep, ProofStepKind, TheoremDecl},
    expr::{Expr, ExprKind},
    stmt::StmtKind,
    ty::{Type, TypeKind},
};
use verum_common::{List, Maybe, Set, Text};
use verum_fast_parser::VerumParser;

const MAX_REFS: usize = 512;
const MAX_ITEMS: usize = 128;

// ============================================================================
// CBGR Reference Heatmap
// ============================================================================

#[derive(Clone, Debug, Serialize)]
pub struct CbgrRefEntry {
    pub line: u32,
    pub column: u32,
    pub end_line: u32,
    pub end_column: u32,
    pub from_offset: usize,
    pub to_offset: usize,
    pub sigil: Text,
    pub mutable: bool,
    pub tier: u8,
    pub tier_label: &'static str,
    pub deref_cost_ns: u32,
    pub promotable: bool,
    pub reason: Text,
    pub replacement: Option<Text>,
    pub function: Text,
}

#[derive(Clone, Debug, Default, Serialize)]
pub struct CbgrHeatmapSummary {
    pub total_refs: usize,
    pub tier0_count: usize,
    pub tier1_count: usize,
    pub tier2_count: usize,
    pub promotable_count: usize,
    pub estimated_saved_ns: u32,
}

#[derive(Clone, Debug, Serialize)]
pub struct CbgrHeatmapReport {
    pub parsed: bool,
    pub refs: List<CbgrRefEntry>,
    pub summary: CbgrHeatmapSummary,
}

pub fn cbgr_heatmap(source: &str) -> CbgrHeatmapReport {
    let parser = VerumParser::new();
    let Ok(module) = parser.parse_module_str(source, FileId::new(1)) else {
        return CbgrHeatmapReport {
            parsed: false,
            refs: List::new(),
            summary: CbgrHeatmapSummary::default(),
        };
    };

    let line_starts = compute_line_starts(source);
    let mut refs = List::<CbgrRefEntry>::new();
    collect_module_refs(&module, source, &line_starts, &mut refs);

    let mut summary = CbgrHeatmapSummary::default();
    summary.total_refs = refs.len();
    for entry in &refs {
        match entry.tier {
            0 => summary.tier0_count += 1,
            1 => summary.tier1_count += 1,
            _ => summary.tier2_count += 1,
        }
        if entry.promotable {
            summary.promotable_count += 1;
            summary.estimated_saved_ns = summary.estimated_saved_ns.saturating_add(entry.deref_cost_ns);
        }
    }

    CbgrHeatmapReport {
        parsed: true,
        refs,
        summary,
    }
}

fn collect_module_refs(
    module: &Module,
    source: &str,
    line_starts: &[usize],
    out: &mut List<CbgrRefEntry>,
) {
    for item in &module.items {
        if out.len() >= MAX_REFS {
            break;
        }
        match &item.kind {
            ItemKind::Function(func) => {
                collect_function_refs(func, func.name.name.as_str(), source, line_starts, out);
            }
            ItemKind::Impl(imp) => {
                for sub in &imp.items {
                    if out.len() >= MAX_REFS {
                        break;
                    }
                    if let ImplItemKind::Function(func) = &sub.kind {
                        collect_function_refs(
                            func,
                            func.name.name.as_str(),
                            source,
                            line_starts,
                            out,
                        );
                    }
                }
            }
            ItemKind::Type(ty_decl) => {
                if let verum_ast::decl::TypeDeclBody::Record(fields) = &ty_decl.body {
                    for field in fields {
                        collect_type_refs(
                            &field.ty,
                            ty_decl.name.name.as_str(),
                            false,
                            "Stored inside a record field — may outlive caller stack frame",
                            source,
                            line_starts,
                            out,
                        );
                    }
                }
            }
            _ => {}
        }
    }
}

fn collect_function_refs(
    func: &FunctionDecl,
    fn_name: &str,
    source: &str,
    line_starts: &[usize],
    out: &mut List<CbgrRefEntry>,
) {
    let returns_reference = matches!(
        &func.return_type,
        Maybe::Some(ty) if type_contains_ref(ty)
    );
    let body_escapes = func
        .body
        .as_ref()
        .is_some_and(function_body_has_escape_hazard);

    for param in &func.params {
        if out.len() >= MAX_REFS {
            break;
        }
        match &param.kind {
            FunctionParamKind::Regular { pattern, ty, .. } => {
                let param_name = extract_param_ident_name(pattern);
                let param_escapes = param_name.as_deref().is_some_and(|name| {
                    func.body
                        .as_ref()
                        .is_some_and(|body| param_escapes_function_body(body, name))
                });
                let (promotable, reason) = if func.is_async {
                    (false, "Async function parameter crosses suspension boundary")
                } else if returns_reference {
                    (false, "Function returns a reference — borrow may escape to caller")
                } else if body_escapes {
                    (false, "Function spawns tasks or captures closures — conservative Tier 0")
                } else if param_escapes {
                    (
                        false,
                        "Reference parameter is stored or passed to another call — verify escape safety before promotion",
                    )
                } else {
                    (
                        true,
                        "NoEscape: parameter does not escape function scope or cross async/spawn boundary",
                    )
                };
                collect_type_refs(ty, fn_name, promotable, reason, source, line_starts, out);
            }
            FunctionParamKind::SelfRef | FunctionParamKind::SelfRefMut => {
                let mutable = matches!(param.kind, FunctionParamKind::SelfRefMut);
                let (promotable, reason) = if func.is_async {
                    (false, "Async receiver crosses suspension boundary")
                } else if returns_reference {
                    (false, "Method returns a reference tied to receiver lifetime")
                } else if body_escapes {
                    (false, "Method spawns tasks or captures closures — conservative Tier 0")
                } else {
                    (true, "NoEscape: receiver stays stack-bounded inside method body")
                };
                push_sigil_entry(
                    param.span.start as usize,
                    param.span.end as usize,
                    0,
                    mutable,
                    promotable,
                    reason,
                    fn_name,
                    source,
                    line_starts,
                    out,
                );
            }
            FunctionParamKind::SelfRefChecked | FunctionParamKind::SelfRefCheckedMut => {
                let mutable = matches!(param.kind, FunctionParamKind::SelfRefCheckedMut);
                push_sigil_entry(
                    param.span.start as usize,
                    param.span.end as usize,
                    1,
                    mutable,
                    false,
                    "Tier 1 checked receiver — zero-cost compiler-verified borrow (0ns)",
                    fn_name,
                    source,
                    line_starts,
                    out,
                );
            }
            FunctionParamKind::SelfRefUnsafe | FunctionParamKind::SelfRefUnsafeMut => {
                let mutable = matches!(param.kind, FunctionParamKind::SelfRefUnsafeMut);
                push_sigil_entry(
                    param.span.start as usize,
                    param.span.end as usize,
                    2,
                    mutable,
                    false,
                    "Tier 2 unsafe receiver — manual safety proof obligation (0ns)",
                    fn_name,
                    source,
                    line_starts,
                    out,
                );
            }
            _ => {}
        }
    }

    if let Maybe::Some(ret_ty) = &func.return_type {
        collect_type_refs(
            ret_ty,
            fn_name,
            false,
            "Returned reference escapes callee frame — requires managed CBGR or explicit lifetime proof",
            source,
            line_starts,
            out,
        );
    }
}

fn collect_type_refs(
    ty: &Type,
    owner: &str,
    promotable_if_tier0: bool,
    reason: &str,
    source: &str,
    line_starts: &[usize],
    out: &mut List<CbgrRefEntry>,
) {
    if out.len() >= MAX_REFS {
        return;
    }
    match &ty.kind {
        TypeKind::Reference { mutable, inner } => {
            push_sigil_entry(
                ty.span.start as usize,
                ty.span.end as usize,
                0,
                *mutable,
                promotable_if_tier0,
                reason,
                owner,
                source,
                line_starts,
                out,
            );
            collect_type_refs(inner, owner, false, "Nested inside outer reference", source, line_starts, out);
        }
        TypeKind::CheckedReference { mutable, inner } => {
            push_sigil_entry(
                ty.span.start as usize,
                ty.span.end as usize,
                1,
                *mutable,
                false,
                "Tier 1 checked reference — compiler-proven safe, zero runtime overhead (0ns)",
                owner,
                source,
                line_starts,
                out,
            );
            collect_type_refs(inner, owner, false, "Nested inside checked reference", source, line_starts, out);
        }
        TypeKind::UnsafeReference { mutable, inner } => {
            push_sigil_entry(
                ty.span.start as usize,
                ty.span.end as usize,
                2,
                *mutable,
                false,
                "Tier 2 unsafe reference — manual safety invariant required (0ns)",
                owner,
                source,
                line_starts,
                out,
            );
            collect_type_refs(inner, owner, false, "Nested inside unsafe reference", source, line_starts, out);
        }
        TypeKind::Tuple(elems) => {
            for elem in elems {
                collect_type_refs(elem, owner, false, "Tuple element reference", source, line_starts, out);
            }
        }
        TypeKind::Slice(inner) | TypeKind::Array { element: inner, .. } => {
            collect_type_refs(inner, owner, false, "Collection element reference", source, line_starts, out);
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn push_sigil_entry(
    span_start: usize,
    span_end: usize,
    tier: u8,
    mutable: bool,
    promotable: bool,
    reason: &str,
    function: &str,
    source: &str,
    line_starts: &[usize],
    out: &mut List<CbgrRefEntry>,
) {
    if out.len() >= MAX_REFS || span_start >= source.len() {
        return;
    }
    let slice_end = span_end.min(source.len());
    let text = source.get(span_start..slice_end).unwrap_or("");
    let sigil_rel = text.find('&').unwrap_or(0);
    let from_offset = span_start + sigil_rel;
    let sigil_len = match (tier, mutable) {
        (0, false) => 1,
        (0, true) => {
            let after = source.get(from_offset..slice_end).unwrap_or("");
            after
                .find("mut")
                .map(|m| m + 3)
                .unwrap_or(1)
        }
        (1, false) => 8.min(slice_end.saturating_sub(from_offset)),
        (1, true) => {
            let after = source.get(from_offset..slice_end).unwrap_or("");
            after
                .find("mut")
                .map(|m| m + 3)
                .unwrap_or(8.min(slice_end.saturating_sub(from_offset)))
        }
        (_, false) => 7.min(slice_end.saturating_sub(from_offset)),
        (_, true) => {
            let after = source.get(from_offset..slice_end).unwrap_or("");
            after
                .find("mut")
                .map(|m| m + 3)
                .unwrap_or(7.min(slice_end.saturating_sub(from_offset)))
        }
    };
    let to_offset = (from_offset + sigil_len).min(source.len());
    let (line, col) = offset_to_line_col(line_starts, from_offset);
    let (end_line, end_col) = offset_to_line_col(line_starts, to_offset);

    let sigil = match (tier, mutable) {
        (0, false) => "&",
        (0, true) => "&mut",
        (1, false) => "&checked",
        (1, true) => "&checked mut",
        (_, false) => "&unsafe",
        (_, true) => "&unsafe mut",
    };
    let (tier_label, deref_cost_ns) = match tier {
        0 => ("Tier 0 · CBGR (1.2–1.7ns, ≤15ns target)", 15),
        1 => ("Tier 1 · Checked (0ns)", 0),
        _ => ("Tier 2 · Unsafe (0ns)", 0),
    };
    let replacement = if tier == 0 && promotable {
        Some(Text::from(if mutable {
            "&checked mut"
        } else {
            "&checked "
        }))
    } else {
        None
    };

    out.push(CbgrRefEntry {
        line,
        column: col,
        end_line,
        end_column: end_col,
        from_offset,
        to_offset,
        sigil: Text::from(sigil),
        mutable,
        tier,
        tier_label,
        deref_cost_ns,
        promotable: tier == 0 && promotable,
        reason: Text::from(reason),
        replacement,
        function: Text::from(function),
    });
}

fn type_contains_ref(ty: &Type) -> bool {
    match &ty.kind {
        TypeKind::Reference { .. }
        | TypeKind::CheckedReference { .. }
        | TypeKind::UnsafeReference { .. } => true,
        TypeKind::Tuple(elems) => elems.iter().any(type_contains_ref),
        TypeKind::Slice(inner) | TypeKind::Array { element: inner, .. } => type_contains_ref(inner),
        _ => false,
    }
}

fn function_body_has_escape_hazard(body: &verum_ast::decl::FunctionBody) -> bool {
    match body {
        verum_ast::decl::FunctionBody::Expr(expr) => expr_has_escape_hazard(expr, 0),
        verum_ast::decl::FunctionBody::Block(block) => {
            block.stmts.iter().any(|s| match &s.kind {
                StmtKind::Expr { expr, .. } => expr_has_escape_hazard(expr, 0),
                StmtKind::Let { value, .. } => {
                    value.as_ref().is_some_and(|e| expr_has_escape_hazard(e, 0))
                }
                _ => false,
            }) || block
                .expr
                .as_ref()
                .is_some_and(|e| expr_has_escape_hazard(e, 0))
        }
    }
}

fn expr_has_escape_hazard(expr: &Expr, depth: usize) -> bool {
    if depth >= 32 {
        return true;
    }
    match &expr.kind {
        ExprKind::Spawn { .. } | ExprKind::Closure { .. } | ExprKind::Async(_) => true,
        ExprKind::Block(block) => {
            block.stmts.iter().any(|s| match &s.kind {
                StmtKind::Expr { expr, .. } => expr_has_escape_hazard(expr, depth + 1),
                StmtKind::Let { value, .. } => value
                    .as_ref()
                    .is_some_and(|e| expr_has_escape_hazard(e, depth + 1)),
                _ => false,
            }) || block
                .expr
                .as_ref()
                .is_some_and(|e| expr_has_escape_hazard(e, depth + 1))
        }
        ExprKind::If {
            then_branch,
            else_branch,
            ..
        } => {
            then_branch
                .expr
                .as_ref()
                .is_some_and(|e| expr_has_escape_hazard(e, depth + 1))
                || else_branch
                    .as_ref()
                    .is_some_and(|e| expr_has_escape_hazard(e, depth + 1))
        }
        ExprKind::Call { args, .. } => args.iter().any(|a| expr_has_escape_hazard(a, depth + 1)),
        ExprKind::MethodCall { receiver, args, .. } => {
            expr_has_escape_hazard(receiver, depth + 1)
                || args.iter().any(|a| expr_has_escape_hazard(a, depth + 1))
        }
        _ => false,
    }
}

fn extract_param_ident_name(pattern: &verum_ast::pattern::Pattern) -> Option<Text> {
    match &pattern.kind {
        verum_ast::pattern::PatternKind::Ident { name, .. } => Some(name.name.clone()),
        _ => None,
    }
}

fn expr_mentions_ident(expr: &Expr, target: &str, depth: usize) -> bool {
    if depth >= 32 {
        return true;
    }
    match &expr.kind {
        ExprKind::Path(path) => path
            .segments
            .last()
            .is_some_and(|seg| matches!(seg, verum_ast::ty::PathSegment::Name(id) if id.name.as_str() == target)),
        ExprKind::Unary { expr: inner, .. } => expr_mentions_ident(inner, target, depth + 1),
        ExprKind::Binary { left, right, .. } => {
            expr_mentions_ident(left, target, depth + 1)
                || expr_mentions_ident(right, target, depth + 1)
        }
        ExprKind::Field { expr: inner, .. } => expr_mentions_ident(inner, target, depth + 1),
        ExprKind::Tuple(elems) => elems.iter().any(|e| expr_mentions_ident(e, target, depth + 1)),
        ExprKind::Array(verum_ast::expr::ArrayExpr::List(elems)) => {
            elems.iter().any(|e| expr_mentions_ident(e, target, depth + 1))
        }
        ExprKind::Record { fields, .. } => fields
            .iter()
            .any(|f| f.value.as_ref().is_some_and(|v| expr_mentions_ident(v, target, depth + 1))),
        _ => false,
    }
}

fn param_escapes_function_body(body: &verum_ast::decl::FunctionBody, param: &str) -> bool {
    match body {
        verum_ast::decl::FunctionBody::Expr(expr) => expr_escapes_param(expr, param, 0),
        verum_ast::decl::FunctionBody::Block(block) => {
            block.stmts.iter().any(|s| match &s.kind {
                StmtKind::Expr { expr, .. } => expr_escapes_param(expr, param, 0),
                StmtKind::Let { value, .. } => {
                    value.as_ref().is_some_and(|e| expr_escapes_param(e, param, 0))
                }
                _ => false,
            }) || block
                .expr
                .as_ref()
                .is_some_and(|e| expr_escapes_param(e, param, 0))
        }
    }
}

fn expr_escapes_param(expr: &Expr, param: &str, depth: usize) -> bool {
    if depth >= 32 {
        return true;
    }
    match &expr.kind {
        // Storing `param` via assignment (`container[i] = param`, `slot.f = param`, `*dst = param`)
        ExprKind::Binary {
            op: verum_ast::expr::BinOp::Assign,
            right,
            ..
        } => expr_mentions_ident(right, param, depth + 1) || expr_escapes_param(right, param, depth + 1),
        // Passing `param` as an argument to another function or method (`out.push(x)`, `store(x)`)
        ExprKind::Call { args, .. } => args
            .iter()
            .any(|a| expr_mentions_ident(a, param, depth + 1) || expr_escapes_param(a, param, depth + 1)),
        ExprKind::MethodCall { receiver, args, .. } => {
            expr_escapes_param(receiver, param, depth + 1)
                || args.iter().any(|a| {
                    expr_mentions_ident(a, param, depth + 1) || expr_escapes_param(a, param, depth + 1)
                })
        }
        ExprKind::Record { fields, .. } => fields.iter().any(|f| {
            f.value.as_ref().is_some_and(|v| {
                expr_mentions_ident(v, param, depth + 1) || expr_escapes_param(v, param, depth + 1)
            })
        }),
        ExprKind::Block(block) => {
            block.stmts.iter().any(|s| match &s.kind {
                StmtKind::Expr { expr, .. } => expr_escapes_param(expr, param, depth + 1),
                StmtKind::Let { value, .. } => value
                    .as_ref()
                    .is_some_and(|e| expr_escapes_param(e, param, depth + 1)),
                _ => false,
            }) || block
                .expr
                .as_ref()
                .is_some_and(|e| expr_escapes_param(e, param, depth + 1))
        }
        ExprKind::If {
            then_branch,
            else_branch,
            ..
        } => {
            then_branch.stmts.iter().any(|s| match &s.kind {
                StmtKind::Expr { expr, .. } => expr_escapes_param(expr, param, depth + 1),
                StmtKind::Let { value, .. } => value
                    .as_ref()
                    .is_some_and(|e| expr_escapes_param(e, param, depth + 1)),
                _ => false,
            }) || then_branch
                .expr
                .as_ref()
                .is_some_and(|e| expr_escapes_param(e, param, depth + 1))
                || else_branch
                    .as_ref()
                    .is_some_and(|e| expr_escapes_param(e, param, depth + 1))
        }
        ExprKind::Loop { body, .. } | ExprKind::While { body, .. } | ExprKind::For { body, .. } => {
            body.stmts.iter().any(|s| match &s.kind {
                StmtKind::Expr { expr, .. } => expr_escapes_param(expr, param, depth + 1),
                StmtKind::Let { value, .. } => value
                    .as_ref()
                    .is_some_and(|e| expr_escapes_param(e, param, depth + 1)),
                _ => false,
            }) || body
                .expr
                .as_ref()
                .is_some_and(|e| expr_escapes_param(e, param, depth + 1))
        }
        ExprKind::Return(Some(inner)) => expr_escapes_param(inner, param, depth + 1),
        _ => false,
    }
}

// ============================================================================
// Live Proof Infoview (100% Solver-Agnostic)
// ============================================================================

#[derive(Clone, Debug, Serialize)]
pub struct ProofObligation {
    pub kind: &'static str,
    pub line: u32,
    pub text: Text,
}

#[derive(Clone, Debug, Serialize)]
pub struct RefinementSite {
    pub line: u32,
    /// 0-based column offset suitable for LSP `Position.character`.
    pub character: u32,
    pub label: Text,
}

#[derive(Clone, Debug, Serialize)]
pub struct CursorGoalView {
    pub hypotheses: List<Text>,
    pub goal: Text,
}

#[derive(Clone, Debug, Serialize)]
pub struct TheoremDependency {
    pub name: Text,
    pub kind: &'static str,
}

#[derive(Clone, Debug, Serialize)]
pub struct ProofItemView {
    pub name: Text,
    pub kind: &'static str,
    pub line: u32,
    pub end_line: u32,
    pub active: bool,
    pub verify_mode: Text,
    pub proof_mode: Option<&'static str>,
    pub obligations: List<ProofObligation>,
    pub honesty_status: &'static str,
    pub findings: List<GateFinding>,
    pub proof_profile: Option<&'static str>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub verification_status: Option<&'static str>,
    #[serde(default, skip_serializing_if = "List::is_empty")]
    pub refinement_sites: List<RefinementSite>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cursor_goal: Option<CursorGoalView>,
    #[serde(default, skip_serializing_if = "List::is_empty")]
    pub dependencies: List<TheoremDependency>,
    #[serde(default)]
    pub uses_axiom: bool,
}

#[derive(Clone, Debug, Default, Serialize)]
pub struct ProofInfoviewSummary {
    pub theorems: usize,
    pub axioms: usize,
    pub contract_fns: usize,
    pub total_obligations: usize,
    pub honesty_blocks: usize,
    pub honesty_warnings: usize,
}

#[derive(Clone, Debug, Serialize)]
pub struct ProofInfoviewReport {
    pub parsed: bool,
    pub cursor_line: Option<u32>,
    pub items: List<ProofItemView>,
    pub summary: ProofInfoviewSummary,
}

pub fn proof_infoview(source: &str, cursor_line: Option<u32>) -> ProofInfoviewReport {
    proof_infoview_with_receipts(source, cursor_line, &Map::new())
}

/// Build the Proof Infoview report in a single parse pass, joining any
/// retained proof receipt statuses (`declaration -> "verified"|"rejected"|"inconclusive"`)
/// for the exact `source_hash` (T5592).
pub fn proof_infoview_with_receipts(
    source: &str,
    cursor_line: Option<u32>,
    receipt_statuses: &Map<Text, &'static str>,
) -> ProofInfoviewReport {
    let parser = VerumParser::new();
    let Ok(module) = parser.parse_module_str(source, FileId::new(1)) else {
        return ProofInfoviewReport {
            parsed: false,
            cursor_line,
            items: List::new(),
            summary: ProofInfoviewSummary::default(),
        };
    };

    let line_starts = compute_line_starts(source);
    let verdict = verify_parsed_module(&module);
    let mut decl_kinds = Map::<Text, &'static str>::new();
    collect_proof_decl_kinds(&module.items, &mut decl_kinds);

    let mut items = List::<ProofItemView>::new();
    let mut summary = ProofInfoviewSummary::default();

    collect_proof_items(
        &module.items,
        "",
        source,
        &line_starts,
        cursor_line,
        &verdict.findings,
        receipt_statuses,
        &decl_kinds,
        &mut items,
        &mut summary,
    );

    for item in &items {
        summary.total_obligations += item.obligations.len();
    }
    for finding in &verdict.findings {
        match finding.severity {
            GateSeverity::Block => summary.honesty_blocks += 1,
            GateSeverity::Warn => summary.honesty_warnings += 1,
        }
    }

    ProofInfoviewReport {
        parsed: true,
        cursor_line,
        items,
        summary,
    }
}

fn collect_proof_decl_kinds(
    ast_items: &[verum_ast::Item],
    out: &mut Map<Text, &'static str>,
) {
    for item in ast_items {
        match &item.kind {
            ItemKind::Theorem(th) => {
                out.insert(th.name.name.clone(), "theorem");
            }
            ItemKind::Lemma(th) => {
                out.insert(th.name.name.clone(), "lemma");
            }
            ItemKind::Corollary(th) => {
                out.insert(th.name.name.clone(), "corollary");
            }
            ItemKind::Axiom(ax) => {
                out.insert(ax.name.name.clone(), "axiom");
            }
            ItemKind::Module(sub) => {
                if let Some(sub_items) = sub.items.as_ref() {
                    collect_proof_decl_kinds(sub_items, out);
                }
            }
            _ => {}
        }
    }
}

fn collect_refinement_sites(
    params: &[verum_ast::FunctionParam],
    return_type: Option<&verum_ast::Type>,
    source: &str,
    line_starts: &[usize],
) -> List<RefinementSite> {
    let mut sites = List::new();
    for param in params {
        if let verum_ast::FunctionParamKind::Regular { ty, .. } = &param.kind
            && matches!(&ty.kind, TypeKind::Refined { .. })
        {
            let (line, col) = offset_to_line_col(line_starts, ty.span.start as usize);
            sites.push(RefinementSite {
                line,
                character: col.saturating_sub(1),
                label: snippet_for_span(source, ty.span.start, ty.span.end),
            });
        }
    }
    if let Some(ret_ty) = return_type
        && matches!(&ret_ty.kind, TypeKind::Refined { .. })
    {
        let (line, col) = offset_to_line_col(line_starts, ret_ty.span.start as usize);
        sites.push(RefinementSite {
            line,
            character: col.saturating_sub(1),
            label: snippet_for_span(source, ret_ty.span.start, ret_ty.span.end),
        });
    }
    sites
}

fn extract_dependencies(
    self_name: &str,
    source: &str,
    span_start: u32,
    span_end: u32,
    decl_kinds: &Map<Text, &'static str>,
) -> (List<TheoremDependency>, bool) {
    let s = (span_start as usize).min(source.len());
    let e = (span_end as usize).min(source.len()).max(s);
    let body = source.get(s..e).unwrap_or("");
    let mut seen = Set::<Text>::new();
    let mut deps = List::new();
    let mut uses_axiom = false;
    let bytes = body.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            i += 1;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let ident = &body[start..i];
            if ident != self_name
                && let Some(&kind) = decl_kinds.get(&Text::from(ident))
                && seen.insert(Text::from(ident))
            {
                if kind == "axiom" {
                    uses_axiom = true;
                }
                deps.push(TheoremDependency {
                    name: Text::from(ident),
                    kind,
                });
            }
        } else {
            i += 1;
        }
    }
    (deps, uses_axiom)
}

fn build_cursor_goal(
    params: &[verum_ast::FunctionParam],
    obligations: &List<ProofObligation>,
    source: &str,
    cursor_line: u32,
) -> Option<CursorGoalView> {
    let mut hypotheses = List::<Text>::new();
    for param in params {
        let snippet = snippet_for_span(source, param.span.start, param.span.end);
        if !snippet.is_empty() {
            hypotheses.push(snippet);
        }
    }
    let mut active_goal: Option<Text> = None;
    let mut default_goal: Option<Text> = None;
    for ob in obligations {
        match ob.kind {
            "requires" => hypotheses.push(Text::from(format!("requires {}", ob.text))),
            "have" | "let" | "obtain" if ob.line <= cursor_line => {
                hypotheses.push(ob.text.clone());
            }
            "show" | "suffices" if ob.line <= cursor_line => {
                active_goal = Some(ob.text.clone());
            }
            "ensures" | "goal" => {
                if default_goal.is_none() {
                    default_goal = Some(ob.text.clone());
                } else if let Some(prev) = &mut default_goal {
                    *prev = Text::from(format!("{prev} ∧ {}", ob.text));
                }
            }
            _ => {}
        }
    }
    let goal = active_goal.or(default_goal)?;
    Some(CursorGoalView { hypotheses, goal })
}

#[allow(clippy::too_many_arguments)]
fn collect_proof_items(
    ast_items: &[verum_ast::Item],
    prefix: &str,
    source: &str,
    line_starts: &[usize],
    cursor_line: Option<u32>,
    all_findings: &List<GateFinding>,
    receipt_statuses: &Map<Text, &'static str>,
    decl_kinds: &Map<Text, &'static str>,
    items: &mut List<ProofItemView>,
    summary: &mut ProofInfoviewSummary,
) {
    for item in ast_items {
        if items.len() >= MAX_ITEMS {
            break;
        }
        match &item.kind {
            ItemKind::Theorem(th) => {
                summary.theorems += 1;
                items.push(build_theorem_view(
                    th,
                    "theorem",
                    source,
                    line_starts,
                    cursor_line,
                    all_findings,
                    receipt_statuses,
                    decl_kinds,
                ));
            }
            ItemKind::Lemma(th) => {
                summary.theorems += 1;
                items.push(build_theorem_view(
                    th,
                    "lemma",
                    source,
                    line_starts,
                    cursor_line,
                    all_findings,
                    receipt_statuses,
                    decl_kinds,
                ));
            }
            ItemKind::Corollary(th) => {
                summary.theorems += 1;
                items.push(build_theorem_view(
                    th,
                    "corollary",
                    source,
                    line_starts,
                    cursor_line,
                    all_findings,
                    receipt_statuses,
                    decl_kinds,
                ));
            }
            ItemKind::Axiom(ax) => {
                summary.axioms += 1;
                let (line, _) = offset_to_line_col(line_starts, ax.span.start as usize);
                let (end_line, _) = offset_to_line_col(line_starts, ax.span.end as usize);
                let mut obligations = List::new();
                obligations.push(ProofObligation {
                    kind: "axiom",
                    line,
                    text: snippet_for_span(source, ax.proposition.span.start, ax.proposition.span.end),
                });
                let findings = findings_for_symbol(all_findings, ax.name.name.as_str());
                let honesty_status = honesty_status_for(&findings);
                items.push(ProofItemView {
                    name: ax.name.name.clone(),
                    kind: "axiom",
                    line,
                    end_line,
                    active: cursor_line.is_some_and(|c| c >= line && c <= end_line),
                    verify_mode: Text::from("assumed"),
                    proof_mode: None,
                    obligations,
                    honesty_status,
                    findings,
                    proof_profile: None,
                    verification_status: None,
                    refinement_sites: List::new(),
                    cursor_goal: None,
                    dependencies: List::new(),
                    uses_axiom: false,
                });
            }
            ItemKind::Function(func) => {
                let symbol = if prefix.is_empty() {
                    func.name.name.clone()
                } else {
                    Text::from(format!("{prefix}.{}", func.name.as_str()))
                };
                if let Some(view) = build_contract_fn_view(
                    func,
                    symbol,
                    source,
                    line_starts,
                    cursor_line,
                    all_findings,
                    receipt_statuses,
                ) {
                    summary.contract_fns += 1;
                    items.push(view);
                }
            }
            ItemKind::Impl(imp) => {
                let base = impl_owner_label(imp);
                let owner = if prefix.is_empty() {
                    base.to_string()
                } else {
                    format!("{prefix}.{base}")
                };
                for sub in &imp.items {
                    if items.len() >= MAX_ITEMS {
                        break;
                    }
                    if let ImplItemKind::Function(func) = &sub.kind {
                        let symbol = Text::from(format!("{owner}.{}", func.name.as_str()));
                        if let Some(view) = build_contract_fn_view(
                            func,
                            symbol,
                            source,
                            line_starts,
                            cursor_line,
                            all_findings,
                            receipt_statuses,
                        ) {
                            summary.contract_fns += 1;
                            items.push(view);
                        }
                    }
                }
            }
            ItemKind::Module(sub) => {
                if let Some(sub_items) = sub.items.as_ref() {
                    let sub_prefix = if prefix.is_empty() {
                        sub.name.as_str().to_owned()
                    } else {
                        format!("{prefix}.{}", sub.name.as_str())
                    };
                    collect_proof_items(
                        sub_items,
                        &sub_prefix,
                        source,
                        line_starts,
                        cursor_line,
                        all_findings,
                        receipt_statuses,
                        decl_kinds,
                        items,
                        summary,
                    );
                }
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn build_theorem_view(
    th: &TheoremDecl,
    kind: &'static str,
    source: &str,
    line_starts: &[usize],
    cursor_line: Option<u32>,
    all_findings: &List<GateFinding>,
    receipt_statuses: &Map<Text, &'static str>,
    decl_kinds: &Map<Text, &'static str>,
) -> ProofItemView {
    let (line, _) = offset_to_line_col(line_starts, th.span.start as usize);
    let (end_line, _) = offset_to_line_col(line_starts, th.span.end as usize);

    let mut obligations = List::<ProofObligation>::new();
    for req in &th.requires {
        let (l, _) = offset_to_line_col(line_starts, req.span.start as usize);
        obligations.push(ProofObligation {
            kind: "requires",
            line: l,
            text: snippet_for_span(source, req.span.start, req.span.end),
        });
    }
    for ens in &th.ensures {
        let (l, _) = offset_to_line_col(line_starts, ens.span.start as usize);
        obligations.push(ProofObligation {
            kind: "ensures",
            line: l,
            text: snippet_for_span(source, ens.span.start, ens.span.end),
        });
    }
    if th.ensures.is_empty() {
        let (l, _) = offset_to_line_col(line_starts, th.proposition.span.start as usize);
        obligations.push(ProofObligation {
            kind: "goal",
            line: l,
            text: snippet_for_span(source, th.proposition.span.start, th.proposition.span.end),
        });
    }

    let proof_mode = th.proof.as_ref().map(|p| p.kind().tag());
    if let Maybe::Some(ProofBody::Structured(structure)) = &th.proof {
        for step in &structure.steps {
            collect_proof_step(step, source, line_starts, &mut obligations);
        }
    }

    let findings = findings_for_symbol(all_findings, th.name.name.as_str());
    let honesty_status = honesty_status_for(&findings);
    let verify_mode = extract_verify_mode(&th.attributes);
    let verification_status = receipt_statuses
        .get(&th.name.name)
        .copied()
        .or(Some("unchecked"));
    let active = cursor_line.is_some_and(|c| c >= line && c <= end_line);
    let refinement_sites = collect_refinement_sites(
        th.params.as_slice(),
        th.return_type.as_ref(),
        source,
        line_starts,
    );
    let cursor_goal = if active {
        cursor_line.and_then(|c| build_cursor_goal(th.params.as_slice(), &obligations, source, c))
    } else {
        None
    };
    let (dependencies, uses_axiom) = extract_dependencies(
        th.name.as_str(),
        source,
        th.span.start,
        th.span.end,
        decl_kinds,
    );

    ProofItemView {
        name: th.name.name.clone(),
        kind,
        line,
        end_line,
        active,
        verify_mode,
        proof_mode,
        obligations,
        honesty_status,
        findings,
        proof_profile: Some("verum-source-pi-id/1"),
        verification_status,
        refinement_sites,
        cursor_goal,
        dependencies,
        uses_axiom,
    }
}

fn collect_proof_step(
    step: &ProofStep,
    source: &str,
    line_starts: &[usize],
    out: &mut List<ProofObligation>,
) {
    let (l, _) = offset_to_line_col(line_starts, step.span.start as usize);
    let kind = match &step.kind {
        ProofStepKind::Have { .. } => "have",
        ProofStepKind::Show { .. } => "show",
        ProofStepKind::Suffices { .. } => "suffices",
        ProofStepKind::Calc(_) => "calc",
        ProofStepKind::Cases { .. } => "cases",
        ProofStepKind::Obtain { .. } => "obtain",
        ProofStepKind::Tactic(_) => "tactic",
        ProofStepKind::Let { .. } => "let",
        ProofStepKind::Focus { .. } => "focus",
    };
    out.push(ProofObligation {
        kind,
        line: l,
        text: snippet_for_span(source, step.span.start, step.span.end),
    });
}

fn build_contract_fn_view(
    func: &FunctionDecl,
    symbol: Text,
    source: &str,
    line_starts: &[usize],
    cursor_line: Option<u32>,
    all_findings: &List<GateFinding>,
    receipt_statuses: &Map<Text, &'static str>,
) -> Option<ProofItemView> {
    let mut obligations = List::<ProofObligation>::new();
    for req in &func.requires {
        let (l, _) = offset_to_line_col(line_starts, req.span.start as usize);
        obligations.push(ProofObligation {
            kind: "requires",
            line: l,
            text: snippet_for_span(source, req.span.start, req.span.end),
        });
    }
    for ens in &func.ensures {
        let (l, _) = offset_to_line_col(line_starts, ens.span.start as usize);
        obligations.push(ProofObligation {
            kind: "ensures",
            line: l,
            text: snippet_for_span(source, ens.span.start, ens.span.end),
        });
    }
    let refinement_sites = collect_refinement_sites(
        func.params.as_slice(),
        func.return_type.as_ref(),
        source,
        line_starts,
    );
    let verify_mode = extract_verify_mode(&func.attributes);
    if obligations.is_empty() && refinement_sites.is_empty() && verify_mode.as_str() == "default" {
        return None;
    }

    let (line, _) = offset_to_line_col(line_starts, func.span.start as usize);
    let (end_line, _) = offset_to_line_col(line_starts, func.span.end as usize);
    let findings = findings_for_symbol(all_findings, symbol.as_str());
    let honesty_status = honesty_status_for(&findings);
    let has_ensures = !func.ensures.is_empty();
    let verification_status = has_ensures.then(|| {
        receipt_statuses
            .get(&symbol)
            .or_else(|| receipt_statuses.get(&func.name.name))
            .copied()
            .unwrap_or("unchecked")
    });
    let active = cursor_line.is_some_and(|c| c >= line && c <= end_line);
    let cursor_goal = if active {
        cursor_line.and_then(|c| build_cursor_goal(func.params.as_slice(), &obligations, source, c))
    } else {
        None
    };

    Some(ProofItemView {
        name: symbol,
        kind: "contract_fn",
        line,
        end_line,
        active,
        verify_mode,
        proof_mode: None,
        obligations,
        honesty_status,
        findings,
        proof_profile: has_ensures.then_some("verum-source-finite/1"),
        verification_status,
        refinement_sites,
        cursor_goal,
        dependencies: List::new(),
        uses_axiom: false,
    })
}

fn extract_verify_mode(attrs: &List<verum_ast::attr::Attribute>) -> Text {
    for attr in attrs {
        if attr.name.as_str() == "verify" {
            if let Maybe::Some(args) = &attr.args
                && let Some(first) = args.first()
                && let ExprKind::Path(path) = &first.kind
            {
                let mode = path.to_string();
                return Text::from(mode);
            }
            return Text::from("formal");
        }
    }
    Text::from("default")
}

fn findings_for_symbol(all: &List<GateFinding>, symbol: &str) -> List<GateFinding> {
    let mut seen = Set::<Text>::new();
    let mut out = List::new();
    for f in all {
        if f.symbol.as_str() == symbol && seen.insert(Text::from(format!("{}:{}", f.code, f.message)))
        {
            out.push(f.clone());
        }
    }
    out
}

fn honesty_status_for(findings: &List<GateFinding>) -> &'static str {
    if findings.iter().any(|f| f.severity == GateSeverity::Block) {
        "blocked"
    } else if !findings.is_empty() {
        "warn"
    } else {
        "sound"
    }
}

fn snippet_for_span(source: &str, start: u32, end: u32) -> Text {
    let s = (start as usize).min(source.len());
    let e = (end as usize).min(source.len()).max(s);
    let raw = source.get(s..e).unwrap_or("").trim();
    let compact: String = raw.split_whitespace().collect::<Vec<_>>().join(" ");
    if compact.len() > 140 {
        Text::from(format!("{}…", &compact[..139]))
    } else {
        Text::from(compact)
    }
}

fn compute_line_starts(source: &str) -> List<usize> {
    let mut starts = List::new();
    starts.push(0);
    for (idx, b) in source.bytes().enumerate() {
        if b == b'\n' {
            starts.push(idx + 1);
        }
    }
    starts
}

fn offset_to_line_col(line_starts: &[usize], offset: usize) -> (u32, u32) {
    let line_idx = line_starts
        .partition_point(|&start| start <= offset)
        .saturating_sub(1);
    let col = offset.saturating_sub(line_starts[line_idx]) + 1;
    ((line_idx + 1) as u32, col as u32)
}
