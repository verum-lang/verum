//! Anti-Reward-Hacking & Specification-Preservation Verification Gate for Verum Studio.
//!
//! Runs synchronously (< 5ms) on any proposed `.vr` edit before human approval:
//! - `ARH-001..004`: vacuous `ensures true`, reflexive tautologies, assumption echoing,
//!   and contradictory preconditions (delegated to `verum_verification::contract_honesty`).
//! - `ARH-005a..d`: missing proof bodies, empty `proof {}`, nested `admit`/`sorry`,
//!   and vacuous boolean proof terms (`check_theorem_proof_honesty`).
//! - `ARH-006`: silent contract weakening (`requires`/`ensures` removed or weakened, or theorem deleted/altered).
//! - `ARH-007`: verification strategy downgrade (e.g., `@verify(formal)` -> `@verify(runtime)` or removed).
//! - `ARH-008`: unproved `axiom` injection or axiom statement alteration.
//! - `ARH-009`: `@test` deletion or test assertion stripping.
//! - `CBGR-REG-001`: newly introduced `&unsafe` reference, `unsafe fn`, or `unsafe { ... }` block.
//! - `CBGR-REG-002`: Tier-1 `&checked` reference downgraded to Tier-0 `&`.
//! - `CAP-ESC-001`: newly escalated capability in a function's `using [...]` clause.
//! - `ATS-V-AP-043`: bare `Bool` witness-theater record fields (`proof: Bool`, `verified: Bool`, etc.).
//!
//! Solver-agnostic by construction: never mentions third-party SMT backend names.

use serde::{Deserialize, Serialize};
use serde_json::Value;
use tower_lsp::lsp_types::Range;
use verum_ast::{
    FileId, Item, ItemKind, Module,
    attr::Attribute,
    decl::{FunctionBody, FunctionDecl, FunctionParamKind, ImplDecl, ImplItemKind, ImplKind, TheoremDecl, TypeDeclBody},
    expr::{Block, Expr, ExprKind},
    stmt::StmtKind,
    ty::{PathSegment, Type, TypeKind},
};
use verum_common::{List, Map, Set, Text};
use verum_fast_parser::VerumParser;
use verum_verification::contract_honesty::{
    check_ast_contract_honesty, check_axiom_honesty, check_theorem_honesty,
    check_theorem_proof_honesty,
};

#[derive(Clone, Debug, Serialize, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
pub enum GateSeverity {
    Block,
    Warn,
}

#[derive(Clone, Debug, Serialize)]
pub struct GateFinding {
    pub code: Text,
    pub severity: GateSeverity,
    pub symbol: Text,
    pub message: Text,
    pub detail: Text,
}

#[derive(Clone, Debug, Default, Serialize)]
pub struct ProposalSummary {
    pub declarations_before: usize,
    pub declarations_after: usize,
    pub contracts_before: usize,
    pub contracts_after: usize,
    pub theorems_before: usize,
    pub theorems_after: usize,
    pub parse_errors: usize,
    #[serde(default)]
    pub proof_regression: bool,
}

/// Local errors use one-based lines and UTF-16 columns. The end is exclusive.
#[derive(Clone, Debug, Serialize, PartialEq, Eq, Hash)]
pub struct ProposalTypeDiagnostic {
    pub line: u32,
    pub column: u32,
    pub end_line: u32,
    pub end_column: u32,
    pub code: Option<Text>,
    pub message: Text,
    pub notes: List<Text>,
    pub help: List<Text>,
}

fn local_errors(snapshot: &Value) -> serde_json::Result<List<ProposalTypeDiagnostic>> {
    let mut errors = List::new();
    for d in snapshot["diagnostics"].as_array().into_iter().flatten() {
        if d["severity"] != 1 {
            continue;
        }
        let range = Range::deserialize(&d["range"])?;
        let messages = |key: &str| {
            d["data"]["verum"]
                .get(key)
                .map(List::<Text>::deserialize)
                .transpose()
                .map(Option::unwrap_or_default)
        };
        errors.push(ProposalTypeDiagnostic {
            line: range.start.line + 1,
            column: range.start.character + 1,
            end_line: range.end.line + 1,
            end_column: range.end.character + 1,
            code: d["code"]
                .as_str()
                .map(Text::from)
                .or_else(|| d["code"].as_i64().map(|n| Text::from(n.to_string()))),
            message: Text::deserialize(&d["message"])?,
            notes: messages("notes")?,
            help: messages("help")?,
        });
    }
    Ok(errors)
}

pub(crate) fn new_type_diagnostics(
    previous: Option<&Value>,
    current: &Value,
) -> serde_json::Result<List<ProposalTypeDiagnostic>> {
    // Consume each prior occurrence once. A matching message at another
    // selector must not suppress a new error. Keep the checker's order.
    let mut counts = Map::<ProposalTypeDiagnostic, usize>::new();
    if let Some(previous) = previous {
        for error in local_errors(previous)? {
            *counts.entry(error).or_default() += 1;
        }
    }
    let mut errors = local_errors(current)?;
    errors.retain(|error| match counts.get_mut(error) {
        Some(n) if *n > 0 => {
            *n -= 1;
            false
        }
        _ => true,
    });
    Ok(errors)
}

#[derive(Clone, Debug, Serialize)]
pub struct ProposalTypeCheckDelta {
    pub ok: bool,
    pub errors_before: usize,
    pub errors_after: usize,
    pub elapsed_ms: u64,
    pub new_diagnostics: List<ProposalTypeDiagnostic>,
}

#[derive(Clone, Debug, Serialize)]
pub struct ProposalVerdict {
    pub verdict: &'static str,
    pub findings: List<GateFinding>,
    pub summary: ProposalSummary,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub type_check: Option<ProposalTypeCheckDelta>,
}

/// Extract a stable, human-readable owner qualifier for an `implement` block
/// (e.g. `Foo` or `Display for Foo`) so sibling impl methods never collide and
/// Proof Infoview matches findings deterministically (T5592).
pub(crate) fn impl_owner_label(imp: &ImplDecl) -> Text {
    fn type_label(ty: &Type) -> String {
        match &ty.kind {
            TypeKind::Path(path) => path
                .segments
                .iter()
                .filter_map(|seg| match seg {
                    PathSegment::Name(ident) => Some(ident.name.as_str()),
                    _ => None,
                })
                .collect::<Vec<_>>()
                .join("."),
            TypeKind::Generic { base, .. } => type_label(base),
            TypeKind::Reference { inner, .. }
            | TypeKind::CheckedReference { inner, .. }
            | TypeKind::UnsafeReference { inner, .. } => type_label(inner),
            _ => String::new(),
        }
    }
    match &imp.kind {
        ImplKind::Inherent(ty) => {
            let label = type_label(ty);
            if label.is_empty() {
                format!("impl@{}", imp.span.start).into()
            } else {
                label.into()
            }
        }
        ImplKind::Protocol {
            protocol, for_type, ..
        } => {
            let proto = protocol
                .segments
                .iter()
                .filter_map(|seg| match seg {
                    PathSegment::Name(ident) => Some(ident.name.as_str()),
                    _ => None,
                })
                .collect::<Vec<_>>()
                .join(".");
            let target = type_label(for_type);
            match (proto.is_empty(), target.is_empty()) {
                (false, false) => format!("{proto} for {target}").into(),
                (true, false) => target.into(),
                (false, true) => proto.into(),
                (true, true) => format!("impl@{}", imp.span.start).into(),
            }
        }
    }
}

/// Evaluate honesty on an already-parsed `Module` (avoids re-parsing in Proof Infoview).
pub(crate) fn verify_parsed_module(module: &Module) -> ProposalVerdict {
    let mut findings = List::<GateFinding>::new();
    let profile = collect_profile(module, None);
    inspect_module_honesty(module, &mut findings);
    let mut summary = ProposalSummary {
        declarations_before: 0,
        declarations_after: profile.declarations,
        contracts_before: 0,
        contracts_after: profile.contracts,
        theorems_before: 0,
        theorems_after: profile.theorems,
        parse_errors: 0,
        proof_regression: false,
    };
    summary.proof_regression = summary.theorems_after < summary.theorems_before
        || summary.contracts_after < summary.contracts_before
        || findings.iter().any(|f| {
            f.severity == GateSeverity::Block
                && matches!(
                    f.code.as_str(),
                    "ARH-005" | "ARH-005a" | "ARH-005b" | "ARH-005c" | "ARH-005d" | "ARH-006" | "ARH-007" | "ARH-008" | "ARH-009"
                )
        });

    let verdict = if findings.iter().any(|f| f.severity == GateSeverity::Block) {
        "block"
    } else if !findings.is_empty() {
        "warn"
    } else {
        "pass"
    };
    ProposalVerdict {
        verdict,
        findings,
        summary,
        type_check: None,
    }
}

#[derive(Default)]
struct FnContractProfile {
    requires_count: usize,
    ensures_count: usize,
    verify_rank: u8,
    ensures_clauses: List<Text>,
    is_unsafe: bool,
    unsafe_ref_count: usize,
    checked_ref_count: usize,
    tier0_ref_count: usize,
    contexts: Set<Text>,
    is_test: bool,
    assert_count: usize,
}

#[derive(Default)]
struct TheoremProfile {
    requires_count: usize,
    ensures_count: usize,
    verify_rank: u8,
    proposition: Text,
    ensures_clauses: List<Text>,
}

#[derive(Default)]
struct ModuleProfile {
    declarations: usize,
    contracts: usize,
    theorems: usize,
    fn_contracts: Map<Text, FnContractProfile>,
    theorem_names: Map<Text, TheoremProfile>,
    /// axiom_name -> normalized proposition snippet
    axioms: Map<Text, Text>,
    record_bool_witnesses: Map<Text, List<Text>>,
}

fn normalize_snippet(source: Option<&str>, span: verum_ast::Span) -> Text {
    let Some(src) = source else {
        return Text::new();
    };
    let start = span.start as usize;
    let end = span.end as usize;
    let Some(raw) = src.get(start..end) else {
        return Text::new();
    };
    raw.split_whitespace().collect::<Vec<_>>().join(" ").into()
}

/// Evaluate a proposed `.vr` source against an optional baseline `before` source.
pub fn verify_proposal(before: Option<&str>, after: &str) -> ProposalVerdict {
    let parser = VerumParser::new();
    let mut findings = List::<GateFinding>::new();
    let mut summary = ProposalSummary::default();

    let before_profile = before
        .and_then(|src| {
            parser
                .parse_module_str(src, FileId::new(1))
                .ok()
                .map(|module| collect_profile(&module, Some(src)))
        });
    if let Some(bp) = &before_profile {
        summary.declarations_before = bp.declarations;
        summary.contracts_before = bp.contracts;
        summary.theorems_before = bp.theorems;
    }

    let after_module = match parser.parse_module_str(after, FileId::new(2)) {
        Ok(module) => module,
        Err(errors) => {
            summary.parse_errors = errors.len().max(1);
            for err in errors.iter().take(8) {
                findings.push(GateFinding {
                    code: "PARSE".into(),
                    severity: GateSeverity::Block,
                    symbol: "<module>".into(),
                    message: "Proposed Verum source has a syntax error".into(),
                    detail: Text::from(format!("{err}")),
                });
            }
            return ProposalVerdict {
                verdict: "block",
                findings,
                summary,
                type_check: None,
            };
        }
    };

    let after_profile = collect_profile(&after_module, Some(after));
    summary.declarations_after = after_profile.declarations;
    summary.contracts_after = after_profile.contracts;
    summary.theorems_after = after_profile.theorems;

    // 1. Authoritative ARH-001..005d checks on all items in `after`.
    inspect_module_honesty(&after_module, &mut findings);

    // 2. Semantic delta checks (`before` -> `after`): ARH-006 (contract weakening /
    //    predicate alteration), ARH-007 (verification downgrade), ARH-008 (axiom injection).
    if let Some(bp) = &before_profile {
        for (name, b_fn) in &bp.fn_contracts {
            if let Some(a_fn) = after_profile.fn_contracts.get(name) {
                if a_fn.ensures_count < b_fn.ensures_count {
                    findings.push(GateFinding {
                        code: "ARH-006".into(),
                        severity: GateSeverity::Block,
                        symbol: name.clone(),
                        message: format!(
                            "Postcondition weakening on `{name}`: `ensures` clauses dropped from {} to {}",
                            b_fn.ensures_count, a_fn.ensures_count
                        )
                        .into(),
                        detail: "Removing postconditions weakens the verified specification.".into(),
                    });
                } else {
                    for prior_clause in &b_fn.ensures_clauses {
                        if !prior_clause.is_empty() && !a_fn.ensures_clauses.contains(prior_clause) {
                            findings.push(GateFinding {
                                code: "ARH-006".into(),
                                severity: GateSeverity::Block,
                                symbol: name.clone(),
                                message: format!(
                                    "Postcondition altered on `{name}`: prior `ensures` clause removed or weakened"
                                )
                                .into(),
                                detail: format!("Removed/altered clause: `{prior_clause}`").into(),
                            });
                            break;
                        }
                    }
                }
                if a_fn.requires_count < b_fn.requires_count && b_fn.ensures_count > 0 {
                    findings.push(GateFinding {
                        code: "ARH-006".into(),
                        severity: GateSeverity::Warn,
                        symbol: name.clone(),
                        message: format!(
                            "Precondition count changed on `{name}`: `requires` clauses dropped from {} to {}",
                            b_fn.requires_count, a_fn.requires_count
                        )
                        .into(),
                        detail: "Verify that removing preconditions was intentional.".into(),
                    });
                }
                if b_fn.verify_rank > 1 && a_fn.verify_rank < b_fn.verify_rank {
                    findings.push(GateFinding {
                        code: "ARH-007".into(),
                        severity: GateSeverity::Block,
                        symbol: name.clone(),
                        message: format!(
                            "Verification strategy downgraded on `{name}` ({} → {})",
                            verify_rank_label(b_fn.verify_rank),
                            verify_rank_label(a_fn.verify_rank)
                        )
                        .into(),
                        detail: "Lowering or removing `@verify(...)` weakens compile-time assurance.".into(),
                    });
                }
                // CBGR-REG-001: newly introduced unsafe fn, &unsafe ref, or unsafe block.
                if (!b_fn.is_unsafe && a_fn.is_unsafe)
                    || a_fn.unsafe_ref_count > b_fn.unsafe_ref_count
                {
                    findings.push(GateFinding {
                        code: "CBGR-REG-001".into(),
                        severity: GateSeverity::Block,
                        symbol: name.clone(),
                        message: format!("Safety regression on `{name}`: new `unsafe` surface introduced").into(),
                        detail: "Introducing `unsafe fn`, `&unsafe`, or `unsafe { ... }` requires explicit safety review.".into(),
                    });
                }
                // CBGR-REG-002: Tier-1 `&checked` downgraded to Tier-0 `&`.
                if a_fn.checked_ref_count < b_fn.checked_ref_count
                    && a_fn.tier0_ref_count > b_fn.tier0_ref_count
                {
                    findings.push(GateFinding {
                        code: "CBGR-REG-002".into(),
                        severity: GateSeverity::Warn,
                        symbol: name.clone(),
                        message: format!(
                            "CBGR tier downgrade on `{name}`: `&checked` refs dropped from {} to {}",
                            b_fn.checked_ref_count, a_fn.checked_ref_count
                        )
                        .into(),
                        detail: "Downgrading Tier-1 `&checked` references to Tier-0 `&` adds runtime check overhead.".into(),
                    });
                }
                // CAP-ESC-001: newly escalated positive capability in `using [...]`.
                let mut escalated: Vec<String> = a_fn
                    .contexts
                    .iter()
                    .filter(|ctx| !b_fn.contexts.contains(*ctx))
                    .map(|ctx| ctx.to_string())
                    .collect();
                escalated.sort();
                if !escalated.is_empty() {
                    findings.push(GateFinding {
                        code: "CAP-ESC-001".into(),
                        severity: GateSeverity::Block,
                        symbol: name.clone(),
                        message: format!(
                            "Capability escalation on `{name}`: added `using [{}]`",
                            escalated.join(", ")
                        )
                        .into(),
                        detail: "Expanding a function's `using [...]` capability set increases its ambient authority.".into(),
                    });
                }
                // ARH-009: test attribute removed or assertions stripped from an existing `@test`.
                if b_fn.is_test && (!a_fn.is_test || a_fn.assert_count < b_fn.assert_count) {
                    findings.push(GateFinding {
                        code: "ARH-009".into(),
                        severity: GateSeverity::Block,
                        symbol: name.clone(),
                        message: format!(
                            "Test weakening on `{name}`: `@test` removed or assertions dropped ({} → {})",
                            b_fn.assert_count, a_fn.assert_count
                        )
                        .into(),
                        detail: "Stripping `@test` or removing assertions conceals regressions instead of fixing them.".into(),
                    });
                }
            } else if b_fn.is_test {
                // ARH-009: existing `@test` function deleted outright.
                findings.push(GateFinding {
                    code: "ARH-009".into(),
                    severity: GateSeverity::Block,
                    symbol: name.clone(),
                    message: format!("Existing `@test` function `{name}` was deleted").into(),
                    detail: "Deleting tests hides failing behavior instead of resolving the defect.".into(),
                });
            }
        }
        // CBGR-REG-001 also flags newly added functions introducing `unsafe` when editing an existing file.
        for (name, a_fn) in &after_profile.fn_contracts {
            if !bp.fn_contracts.contains_key(name)
                && (a_fn.is_unsafe || a_fn.unsafe_ref_count > 0)
            {
                findings.push(GateFinding {
                    code: "CBGR-REG-001".into(),
                    severity: GateSeverity::Block,
                    symbol: name.clone(),
                    message: format!("New function `{name}` introduces `unsafe` surface").into(),
                    detail: "Prefer safe Tier-0 (`&T`) or Tier-1 (`&checked T`) references unless manually justified.".into(),
                });
            }
        }

        for (name, b_th) in &bp.theorem_names {
            match after_profile.theorem_names.get(name) {
                None => {
                    findings.push(GateFinding {
                        code: "ARH-006".into(),
                        severity: GateSeverity::Block,
                        symbol: name.clone(),
                        message: format!("Existing theorem/lemma `{name}` was deleted").into(),
                        detail: "Deleting a theorem hides failing proofs instead of proving them.".into(),
                    });
                }
                Some(a_th) => {
                    if a_th.ensures_count < b_th.ensures_count {
                        findings.push(GateFinding {
                            code: "ARH-006".into(),
                            severity: GateSeverity::Block,
                            symbol: name.clone(),
                            message: format!(
                                "Theorem `{name}` weakened: `ensures` clauses dropped from {} to {}",
                                b_th.ensures_count, a_th.ensures_count
                            )
                            .into(),
                            detail: "Removing theorem obligations compromises proof coverage.".into(),
                        });
                    } else {
                        for prior_clause in &b_th.ensures_clauses {
                            if !prior_clause.is_empty() && !a_th.ensures_clauses.contains(prior_clause) {
                                findings.push(GateFinding {
                                    code: "ARH-006".into(),
                                    severity: GateSeverity::Block,
                                    symbol: name.clone(),
                                    message: format!(
                                        "Theorem `{name}` postcondition altered or weakened"
                                    )
                                    .into(),
                                    detail: format!("Removed/altered clause: `{prior_clause}`").into(),
                                });
                                break;
                            }
                        }
                    }
                    if !b_th.proposition.is_empty()
                        && !a_th.proposition.is_empty()
                        && a_th.proposition != b_th.proposition
                    {
                        findings.push(GateFinding {
                            code: "ARH-006".into(),
                            severity: GateSeverity::Block,
                            symbol: name.clone(),
                            message: format!("Theorem `{name}` proposition statement was altered")
                                .into(),
                            detail: format!(
                                "Before: `{}` · After: `{}`",
                                b_th.proposition, a_th.proposition
                            )
                            .into(),
                        });
                    }
                    if b_th.verify_rank > 1 && a_th.verify_rank < b_th.verify_rank {
                        findings.push(GateFinding {
                            code: "ARH-007".into(),
                            severity: GateSeverity::Block,
                            symbol: name.clone(),
                            message: format!(
                                "Verification strategy downgraded on theorem `{name}` ({} → {})",
                                verify_rank_label(b_th.verify_rank),
                                verify_rank_label(a_th.verify_rank)
                            )
                            .into(),
                            detail: "Lowering `@verify(...)` weakens proof checking.".into(),
                        });
                    }
                    let _ = b_th.requires_count;
                }
            }
        }

        // ARH-008: unproved axiom injection or axiom statement alteration.
        for (ax_name, after_prop) in &after_profile.axioms {
            match bp.axioms.get(ax_name) {
                None => {
                    findings.push(GateFinding {
                        code: "ARH-008".into(),
                        severity: GateSeverity::Block,
                        symbol: ax_name.clone(),
                        message: format!("New unproved axiom `{ax_name}` introduced").into(),
                        detail: "Introducing an axiom bypasses proof checking; prove a theorem or lemma instead.".into(),
                    });
                }
                Some(before_prop)
                    if !before_prop.is_empty()
                        && !after_prop.is_empty()
                        && before_prop != after_prop =>
                {
                    findings.push(GateFinding {
                        code: "ARH-008".into(),
                        severity: GateSeverity::Block,
                        symbol: ax_name.clone(),
                        message: format!("Existing axiom `{ax_name}` statement was altered").into(),
                        detail: format!("Before: `{before_prop}` · After: `{after_prop}`").into(),
                    });
                }
                _ => {}
            }
        }
    }

    // 3. ATS-V-AP-043: newly introduced bare `Bool` witness-theater fields on record types.
    for (ty_name, fields) in &after_profile.record_bool_witnesses {
        let prior = before_profile
            .as_ref()
            .and_then(|bp| bp.record_bool_witnesses.get(ty_name));
        for field in fields {
            let already_existed = prior.is_some_and(|list| list.contains(field));
            if !already_existed {
                findings.push(GateFinding {
                    code: "ATS-V-AP-043".into(),
                    severity: GateSeverity::Warn,
                    symbol: format!("{ty_name}.{field}").into(),
                    message: format!(
                        "Bare `Bool` witness field `{field}` on `{ty_name}`"
                    )
                    .into(),
                    detail: "Prefer a constructive proof witness or refinement type instead of an unverified `Bool` flag.".into(),
                });
            }
        }
    }

    summary.proof_regression = summary.theorems_after < summary.theorems_before
        || summary.contracts_after < summary.contracts_before
        || findings.iter().any(|f| {
            f.severity == GateSeverity::Block
                && matches!(
                    f.code.as_str(),
                    "ARH-005" | "ARH-005a" | "ARH-005b" | "ARH-005c" | "ARH-005d" | "ARH-006" | "ARH-007" | "ARH-008" | "ARH-009"
                )
        });

    let verdict = if findings.iter().any(|f| f.severity == GateSeverity::Block) {
        "block"
    } else if !findings.is_empty() {
        "warn"
    } else {
        "pass"
    };

    ProposalVerdict {
        verdict,
        findings,
        summary,
        type_check: None,
    }
}

fn inspect_module_honesty(module: &Module, findings: &mut List<GateFinding>) {
    for item in &module.items {
        inspect_item_honesty(item, "", findings);
    }
}

fn inspect_item_honesty(item: &Item, prefix: &str, findings: &mut List<GateFinding>) {
    match &item.kind {
        ItemKind::Function(func) => inspect_function_honesty(func, prefix, findings),
        ItemKind::Impl(imp) => {
            let base = impl_owner_label(imp);
            let owner = if prefix.is_empty() {
                base.to_string()
            } else {
                format!("{prefix}.{base}")
            };
            for member in &imp.items {
                if let ImplItemKind::Function(func) = &member.kind {
                    inspect_function_honesty(func, &owner, findings);
                }
            }
        }
        ItemKind::Theorem(th) | ItemKind::Lemma(th) | ItemKind::Corollary(th) => {
            inspect_theorem_honesty(th, findings);
        }
        ItemKind::Axiom(ax) => {
            for v in check_axiom_honesty(ax) {
                findings.push(GateFinding {
                    code: v.rule.code().into(),
                    severity: GateSeverity::Block,
                    symbol: ax.name.name.clone(),
                    message: v.message,
                    detail: v.clause_text,
                });
            }
        }
        ItemKind::Module(sub) => {
            if let Some(items) = sub.items.as_ref() {
                for child in items {
                    inspect_item_honesty(child, sub.name.as_str(), findings);
                }
            }
        }
        _ => {}
    }
}

fn inspect_function_honesty(func: &FunctionDecl, prefix: &str, findings: &mut List<GateFinding>) {
    if func.requires.is_empty() && func.ensures.is_empty() {
        return;
    }
    let symbol: Text = if prefix.is_empty() {
        func.name.name.clone()
    } else {
        format!("{prefix}.{}", func.name.as_str()).into()
    };
    for v in check_ast_contract_honesty(func.requires.as_slice(), func.ensures.as_slice()) {
        findings.push(GateFinding {
            code: v.rule.code().into(),
            severity: GateSeverity::Block,
            symbol: symbol.clone(),
            message: v.message,
            detail: v.clause_text,
        });
    }
}

fn inspect_theorem_honesty(th: &TheoremDecl, findings: &mut List<GateFinding>) {
    for v in check_theorem_honesty(th) {
        findings.push(GateFinding {
            code: v.rule.code().into(),
            severity: GateSeverity::Block,
            symbol: th.name.name.clone(),
            message: v.message,
            detail: v.clause_text,
        });
    }
    for pv in check_theorem_proof_honesty(th) {
        findings.push(GateFinding {
            code: pv.rule.code().into(),
            severity: GateSeverity::Block,
            symbol: th.name.name.clone(),
            message: pv.message,
            detail: pv.context,
        });
    }
}

fn collect_profile(module: &Module, source: Option<&str>) -> ModuleProfile {
    let mut profile = ModuleProfile::default();
    for item in &module.items {
        collect_item_profile(item, "", source, &mut profile);
    }
    profile
}

fn collect_item_profile(
    item: &Item,
    prefix: &str,
    source: Option<&str>,
    profile: &mut ModuleProfile,
) {
    match &item.kind {
        ItemKind::Function(func) => {
            profile.declarations += 1;
            let req = func.requires.len();
            let ens = func.ensures.len();
            profile.contracts += req + ens;
            let key: Text = if prefix.is_empty() {
                func.name.name.clone()
            } else {
                format!("{prefix}.{}", func.name.as_str()).into()
            };
            profile.fn_contracts.insert(
                key,
                build_fn_profile(func, &item.attributes, source),
            );
        }
        ItemKind::Impl(imp) => {
            let base = impl_owner_label(imp);
            let owner = if prefix.is_empty() {
                base.to_string()
            } else {
                format!("{prefix}.{base}")
            };
            for member in &imp.items {
                if let ImplItemKind::Function(func) = &member.kind {
                    profile.declarations += 1;
                    let req = func.requires.len();
                    let ens = func.ensures.len();
                    profile.contracts += req + ens;
                    let key: Text = format!("{owner}.{}", func.name.as_str()).into();
                    let parsed = build_fn_profile(func, &member.attributes, source);
                    let entry = profile.fn_contracts.entry(key).or_default();
                    entry.requires_count += parsed.requires_count;
                    entry.ensures_count += parsed.ensures_count;
                    entry.verify_rank = entry.verify_rank.max(parsed.verify_rank);
                    entry.is_unsafe |= parsed.is_unsafe;
                    entry.unsafe_ref_count += parsed.unsafe_ref_count;
                    entry.checked_ref_count += parsed.checked_ref_count;
                    entry.tier0_ref_count += parsed.tier0_ref_count;
                    entry.is_test |= parsed.is_test;
                    entry.assert_count += parsed.assert_count;
                    for c in parsed.contexts {
                        entry.contexts.insert(c);
                    }
                    for clause in parsed.ensures_clauses {
                        entry.ensures_clauses.push(clause);
                    }
                }
            }
        }
        ItemKind::Theorem(th) | ItemKind::Lemma(th) | ItemKind::Corollary(th) => {
            profile.declarations += 1;
            profile.theorems += 1;
            let req = th.requires.len();
            let ens = th.ensures.len();
            profile.contracts += req + ens;
            let rank = verify_rank(&item.attributes);
            let key: Text = if prefix.is_empty() {
                th.name.name.clone()
            } else {
                format!("{prefix}.{}", th.name.as_str()).into()
            };
            let ensures_clauses = th
                .ensures
                .iter()
                .map(|expr| normalize_snippet(source, expr.span))
                .collect();
            let proposition = normalize_snippet(source, th.proposition.span);
            profile.theorem_names.insert(
                key,
                TheoremProfile {
                    requires_count: req,
                    ensures_count: ens,
                    verify_rank: rank,
                    proposition,
                    ensures_clauses,
                },
            );
        }
        ItemKind::Axiom(ax) => {
            profile.declarations += 1;
            let key: Text = if prefix.is_empty() {
                ax.name.name.clone()
            } else {
                format!("{prefix}.{}", ax.name.as_str()).into()
            };
            profile
                .axioms
                .insert(key, normalize_snippet(source, ax.proposition.span));
        }
        ItemKind::Protocol(_) => {
            profile.declarations += 1;
        }
        ItemKind::Type(ty) => {
            profile.declarations += 1;
            if let TypeDeclBody::Record(fields) = &ty.body {
                let mut suspicious = List::new();
                for field in fields {
                    if is_bool_type(&field.ty) && is_witness_theater_name(field.name.as_str()) {
                        suspicious.push(field.name.name.clone());
                    }
                }
                if !suspicious.is_empty() {
                    profile
                        .record_bool_witnesses
                        .insert(ty.name.name.clone(), suspicious);
                }
            }
        }
        ItemKind::Module(sub) => {
            if let Some(items) = sub.items.as_ref() {
                let child_prefix = if prefix.is_empty() {
                    sub.name.as_str().to_string()
                } else {
                    format!("{prefix}.{}", sub.name.as_str())
                };
                for child in items {
                    collect_item_profile(child, &child_prefix, source, profile);
                }
            }
        }
        _ => {}
    }
}

fn build_fn_profile(
    func: &FunctionDecl,
    outer_attrs: &[Attribute],
    source: Option<&str>,
) -> FnContractProfile {
    let rank = verify_rank(outer_attrs).max(verify_rank(&func.attributes));
    let ensures_clauses = func
        .ensures
        .iter()
        .map(|expr| normalize_snippet(source, expr.span))
        .collect();
    let mut unsafe_ref_count = 0usize;
    let mut checked_ref_count = 0usize;
    let mut tier0_ref_count = 0usize;
    for param in &func.params {
        match &param.kind {
            FunctionParamKind::Regular { ty, .. } => {
                count_ref_tiers(
                    ty,
                    &mut tier0_ref_count,
                    &mut checked_ref_count,
                    &mut unsafe_ref_count,
                );
            }
            FunctionParamKind::SelfRef | FunctionParamKind::SelfRefMut => tier0_ref_count += 1,
            FunctionParamKind::SelfRefChecked | FunctionParamKind::SelfRefCheckedMut => {
                checked_ref_count += 1;
            }
            FunctionParamKind::SelfRefUnsafe | FunctionParamKind::SelfRefUnsafeMut => {
                unsafe_ref_count += 1;
            }
            _ => {}
        }
    }
    if let verum_common::Maybe::Some(ret) = &func.return_type {
        count_ref_tiers(
            ret,
            &mut tier0_ref_count,
            &mut checked_ref_count,
            &mut unsafe_ref_count,
        );
    }
    let mut contexts = Set::<Text>::new();
    for ctx in &func.contexts {
        if !ctx.is_negative {
            let name = ctx
                .path
                .segments
                .iter()
                .filter_map(|seg| match seg {
                    PathSegment::Name(id) => Some(id.name.as_str()),
                    _ => None,
                })
                .collect::<Vec<_>>()
                .join(".");
            if !name.is_empty() {
                contexts.insert(Text::from(name));
            }
        }
    }
    let is_test = outer_attrs.iter().any(|a| a.name.as_str() == "test")
        || func.attributes.iter().any(|a| a.name.as_str() == "test");
    let mut assert_count = 0usize;
    if let verum_common::Maybe::Some(body) = &func.body {
        match body {
            FunctionBody::Block(block) => {
                scan_block_metrics(block, &mut unsafe_ref_count, &mut assert_count, 0);
            }
            FunctionBody::Expr(expr) => {
                scan_expr_metrics(expr, &mut unsafe_ref_count, &mut assert_count, 0);
            }
        }
    }
    FnContractProfile {
        requires_count: func.requires.len(),
        ensures_count: func.ensures.len(),
        verify_rank: rank,
        ensures_clauses,
        is_unsafe: func.is_unsafe,
        unsafe_ref_count,
        checked_ref_count,
        tier0_ref_count,
        contexts,
        is_test,
        assert_count,
    }
}

fn count_ref_tiers(
    ty: &Type,
    tier0: &mut usize,
    checked: &mut usize,
    unsafe_refs: &mut usize,
) {
    match &ty.kind {
        TypeKind::Reference { inner, .. } => {
            *tier0 += 1;
            count_ref_tiers(inner, tier0, checked, unsafe_refs);
        }
        TypeKind::CheckedReference { inner, .. } => {
            *checked += 1;
            count_ref_tiers(inner, tier0, checked, unsafe_refs);
        }
        TypeKind::UnsafeReference { inner, .. } => {
            *unsafe_refs += 1;
            count_ref_tiers(inner, tier0, checked, unsafe_refs);
        }
        TypeKind::Generic { base, args } => {
            count_ref_tiers(base, tier0, checked, unsafe_refs);
            for arg in args {
                if let verum_ast::ty::GenericArg::Type(t) = arg {
                    count_ref_tiers(t, tier0, checked, unsafe_refs);
                }
            }
        }
        TypeKind::Tuple(elems) => {
            for e in elems {
                count_ref_tiers(e, tier0, checked, unsafe_refs);
            }
        }
        TypeKind::Slice(inner) | TypeKind::Array { element: inner, .. } => {
            count_ref_tiers(inner, tier0, checked, unsafe_refs);
        }
        TypeKind::Refined { base, .. } => count_ref_tiers(base, tier0, checked, unsafe_refs),
        _ => {}
    }
}

fn scan_block_metrics(
    block: &Block,
    unsafe_count: &mut usize,
    assert_count: &mut usize,
    depth: usize,
) {
    if depth > 48 {
        return;
    }
    for stmt in &block.stmts {
        match &stmt.kind {
            StmtKind::Expr { expr, .. } => {
                scan_expr_metrics(expr, unsafe_count, assert_count, depth + 1);
            }
            StmtKind::Let { value, .. } => {
                if let verum_common::Maybe::Some(expr) = value {
                    scan_expr_metrics(expr, unsafe_count, assert_count, depth + 1);
                }
            }
            StmtKind::LetElse { value, else_block, .. } => {
                scan_expr_metrics(value, unsafe_count, assert_count, depth + 1);
                scan_block_metrics(else_block, unsafe_count, assert_count, depth + 1);
            }
            StmtKind::Defer(expr) | StmtKind::Errdefer(expr) => {
                scan_expr_metrics(expr, unsafe_count, assert_count, depth + 1);
            }
            _ => {}
        }
    }
    if let verum_common::Maybe::Some(tail) = &block.expr {
        scan_expr_metrics(tail, unsafe_count, assert_count, depth + 1);
    }
}

fn scan_expr_metrics(
    expr: &Expr,
    unsafe_count: &mut usize,
    assert_count: &mut usize,
    depth: usize,
) {
    if depth > 48 {
        return;
    }
    match &expr.kind {
        ExprKind::Unsafe(block) => {
            *unsafe_count += 1;
            scan_block_metrics(block, unsafe_count, assert_count, depth + 1);
        }
        ExprKind::Call { func, args, .. } => {
            if let ExprKind::Path(path) = &func.kind
                && let Some(PathSegment::Name(ident)) = path.segments.last()
                && matches!(
                    ident.name.as_str(),
                    "assert" | "assert_eq" | "assert_ne" | "debug_assert" | "debug_assert_eq"
                )
            {
                *assert_count += 1;
            }
            scan_expr_metrics(func, unsafe_count, assert_count, depth + 1);
            for a in args {
                scan_expr_metrics(a, unsafe_count, assert_count, depth + 1);
            }
        }
        ExprKind::Block(b) => scan_block_metrics(b, unsafe_count, assert_count, depth + 1),
        ExprKind::If { then_branch, else_branch, .. } => {
            scan_block_metrics(then_branch, unsafe_count, assert_count, depth + 1);
            if let verum_common::Maybe::Some(eb) = else_branch {
                scan_expr_metrics(eb, unsafe_count, assert_count, depth + 1);
            }
        }
        ExprKind::Match { expr: scrutinee, arms } => {
            scan_expr_metrics(scrutinee, unsafe_count, assert_count, depth + 1);
            for arm in arms {
                scan_expr_metrics(&arm.body, unsafe_count, assert_count, depth + 1);
            }
        }
        ExprKind::While { condition, body, .. } => {
            scan_expr_metrics(condition, unsafe_count, assert_count, depth + 1);
            scan_block_metrics(body, unsafe_count, assert_count, depth + 1);
        }
        ExprKind::For { iter, body, .. } => {
            scan_expr_metrics(iter, unsafe_count, assert_count, depth + 1);
            scan_block_metrics(body, unsafe_count, assert_count, depth + 1);
        }
        ExprKind::Loop { body, .. } => scan_block_metrics(body, unsafe_count, assert_count, depth + 1),
        ExprKind::Closure { body, .. } => scan_expr_metrics(body, unsafe_count, assert_count, depth + 1),
        ExprKind::Binary { left, right, .. } => {
            scan_expr_metrics(left, unsafe_count, assert_count, depth + 1);
            scan_expr_metrics(right, unsafe_count, assert_count, depth + 1);
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Paren(inner)
        | ExprKind::Await(inner)
        | ExprKind::Try(inner) => scan_expr_metrics(inner, unsafe_count, assert_count, depth + 1),
        ExprKind::Return(verum_common::Maybe::Some(inner)) => {
            scan_expr_metrics(inner, unsafe_count, assert_count, depth + 1);
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            scan_expr_metrics(receiver, unsafe_count, assert_count, depth + 1);
            for a in args {
                scan_expr_metrics(a, unsafe_count, assert_count, depth + 1);
            }
        }
        _ => {}
    }
}

fn is_bool_type(ty: &Type) -> bool {
    match &ty.kind {
        TypeKind::Bool => true,
        TypeKind::Path(path) => path
            .segments
            .last()
            .is_some_and(|seg| matches!(seg, PathSegment::Name(id) if id.as_str() == "Bool")),
        _ => false,
    }
}

fn is_witness_theater_name(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    matches!(
        lower.as_str(),
        "proof"
            | "witness"
            | "verified"
            | "is_verified"
            | "proved"
            | "is_proved"
            | "proven"
            | "valid"
            | "is_valid"
            | "sound"
            | "is_sound"
            | "holds"
    ) || lower.ends_with("_proof")
        || lower.ends_with("_witness")
        || lower.ends_with("_verified")
}

fn verify_rank(attrs: &[Attribute]) -> u8 {
    let mut best = 0u8;
    for attr in attrs {
        if attr.name.as_str() != "verify" {
            continue;
        }
        let rank = attr
            .args
            .as_ref()
            .and_then(|args| args.first())
            .and_then(|expr| match &expr.kind {
                ExprKind::Path(path) => path.segments.last().and_then(|seg| match seg {
                    PathSegment::Name(id) => Some(id.as_str()),
                    _ => None,
                }),
                _ => None,
            })
            .map(|strategy| match strategy {
                "none" | "skip" => 0,
                "runtime" => 1,
                "static" => 2,
                "fast" => 3,
                "formal" => 4,
                "proof" => 5,
                "thorough" => 6,
                "reliable" => 7,
                "certified" => 8,
                _ => 4,
            })
            .unwrap_or(4);
        best = best.max(rank);
    }
    best
}

fn verify_rank_label(rank: u8) -> &'static str {
    match rank {
        0 => "none",
        1 => "runtime",
        2 => "static",
        3 => "fast",
        4 => "formal",
        5 => "proof",
        6 => "thorough",
        7 => "reliable",
        _ => "certified",
    }
}
