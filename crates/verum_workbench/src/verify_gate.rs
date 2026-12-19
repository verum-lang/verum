//! Anti-Reward-Hacking & Specification-Preservation Verification Gate for Verum Studio.
//!
//! Runs synchronously (< 5ms) on any proposed `.vr` edit before human approval:
//! - `ARH-001..004`: vacuous `ensures true`, reflexive tautologies, assumption echoing,
//!   and contradictory preconditions (delegated to `verum_verification::contract_honesty`).
//! - `ARH-005a..d`: missing proof bodies, empty `proof {}`, nested `admit`/`sorry`,
//!   and vacuous boolean proof terms (`check_theorem_proof_honesty`).
//! - `ARH-006`: silent contract weakening (`requires`/`ensures` removed or theorem/axiom deleted).
//! - `ARH-007`: verification strategy downgrade (e.g., `@verify(formal)` -> `@verify(runtime)` or removed).
//! - `ATS-V-AP-043`: bare `Bool` witness-theater record fields (`proof: Bool`, `verified: Bool`, etc.).
//!
//! Solver-agnostic by construction: never mentions third-party SMT backend names.

use serde::Serialize;
use verum_ast::{
    FileId, Item, ItemKind, Module,
    attr::Attribute,
    decl::{FunctionDecl, ImplDecl, ImplItemKind, ImplKind, TheoremDecl, TypeDeclBody},
    expr::ExprKind,
    ty::{PathSegment, Type, TypeKind},
};
use verum_common::{List, Map, Text};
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
}

#[derive(Clone, Debug, Serialize)]
pub struct ProposalTypeDiagnostic {
    pub line: u32,
    pub column: u32,
    pub code: Option<Text>,
    pub message: Text,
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
    let profile = collect_profile(module);
    inspect_module_honesty(module, &mut findings);
    let summary = ProposalSummary {
        declarations_before: 0,
        declarations_after: profile.declarations,
        contracts_before: 0,
        contracts_after: profile.contracts,
        theorems_before: 0,
        theorems_after: profile.theorems,
        parse_errors: 0,
    };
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
struct ModuleProfile {
    declarations: usize,
    contracts: usize,
    theorems: usize,
    /// symbol -> (requires_count, ensures_count, verify_rank)
    fn_contracts: Map<Text, (usize, usize, u8)>,
    theorem_names: Map<Text, (usize, usize, u8)>,
    record_bool_witnesses: Map<Text, List<Text>>,
}

/// Evaluate a proposed `.vr` source against an optional baseline `before` source.
pub fn verify_proposal(before: Option<&str>, after: &str) -> ProposalVerdict {
    let parser = VerumParser::new();
    let mut findings = List::<GateFinding>::new();
    let mut summary = ProposalSummary::default();

    let before_profile = before
        .and_then(|src| parser.parse_module_str(src, FileId::new(1)).ok())
        .map(|module| collect_profile(&module));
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

    let after_profile = collect_profile(&after_module);
    summary.declarations_after = after_profile.declarations;
    summary.contracts_after = after_profile.contracts;
    summary.theorems_after = after_profile.theorems;

    // 1. Authoritative ARH-001..005d checks on all items in `after`.
    inspect_module_honesty(&after_module, &mut findings);

    // 2. Semantic delta checks (`before` -> `after`): ARH-006 (contract weakening) &
    //    ARH-007 (verification level downgrade).
    if let Some(bp) = &before_profile {
        for (name, (b_req, b_ens, b_rank)) in &bp.fn_contracts {
            if let Some((a_req, a_ens, a_rank)) = after_profile.fn_contracts.get(name) {
                if *a_ens < *b_ens {
                    findings.push(GateFinding {
                        code: "ARH-006".into(),
                        severity: GateSeverity::Block,
                        symbol: name.clone(),
                        message: format!(
                            "Postcondition weakening on `{name}`: `ensures` clauses dropped from {b_ens} to {a_ens}"
                        )
                        .into(),
                        detail: "Removing postconditions weakens the verified specification.".into(),
                    });
                }
                if *a_req < *b_req && *b_ens > 0 {
                    findings.push(GateFinding {
                        code: "ARH-006".into(),
                        severity: GateSeverity::Warn,
                        symbol: name.clone(),
                        message: format!(
                            "Precondition count changed on `{name}`: `requires` clauses dropped from {b_req} to {a_req}"
                        )
                        .into(),
                        detail: "Verify that removing preconditions was intentional.".into(),
                    });
                }
                if *b_rank > 1 && *a_rank < *b_rank {
                    findings.push(GateFinding {
                        code: "ARH-007".into(),
                        severity: GateSeverity::Block,
                        symbol: name.clone(),
                        message: format!(
                            "Verification strategy downgraded on `{name}` ({} → {})",
                            verify_rank_label(*b_rank),
                            verify_rank_label(*a_rank)
                        )
                        .into(),
                        detail: "Lowering or removing `@verify(...)` weakens compile-time assurance.".into(),
                    });
                }
            }
        }

        for (name, (b_req, b_ens, b_rank)) in &bp.theorem_names {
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
                Some((_a_req, a_ens, a_rank)) => {
                    if *a_ens < *b_ens {
                        findings.push(GateFinding {
                            code: "ARH-006".into(),
                            severity: GateSeverity::Block,
                            symbol: name.clone(),
                            message: format!(
                                "Theorem `{name}` weakened: `ensures` clauses dropped from {b_ens} to {a_ens}"
                            )
                            .into(),
                            detail: "Removing theorem obligations compromises proof coverage.".into(),
                        });
                    }
                    if *b_rank > 1 && *a_rank < *b_rank {
                        findings.push(GateFinding {
                            code: "ARH-007".into(),
                            severity: GateSeverity::Block,
                            symbol: name.clone(),
                            message: format!(
                                "Verification strategy downgraded on theorem `{name}` ({} → {})",
                                verify_rank_label(*b_rank),
                                verify_rank_label(*a_rank)
                            )
                            .into(),
                            detail: "Lowering `@verify(...)` weakens proof checking.".into(),
                        });
                    }
                    let _ = b_req;
                }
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

fn collect_profile(module: &Module) -> ModuleProfile {
    let mut profile = ModuleProfile::default();
    for item in &module.items {
        collect_item_profile(item, "", &mut profile);
    }
    profile
}

fn collect_item_profile(item: &Item, prefix: &str, profile: &mut ModuleProfile) {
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
            let rank = verify_rank(&item.attributes).max(verify_rank(&func.attributes));
            profile.fn_contracts.insert(key, (req, ens, rank));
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
                    let rank = verify_rank(&member.attributes).max(verify_rank(&func.attributes));
                    let entry = profile.fn_contracts.entry(key).or_insert((0, 0, 0));
                    entry.0 += req;
                    entry.1 += ens;
                    entry.2 = entry.2.max(rank);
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
            profile
                .theorem_names
                .insert(th.name.name.clone(), (req, ens, rank));
        }
        ItemKind::Axiom(_) | ItemKind::Protocol(_) => {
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
                for child in items {
                    collect_item_profile(child, sub.name.as_str(), profile);
                }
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
