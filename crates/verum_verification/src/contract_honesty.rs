//! Anti-reward-hacking contract and theorem honesty analyzers (`ARH-001..004`).
//!
//! Verification gates and SMT checks can be defeated by syntactically valid but
//! semantically vacuous specifications:
//!
//! * **`ARH-001` (`EmptyOrDefaultedProposition`)**: a theorem or axiom whose
//!   `ensures` list is empty and whose synthesized proposition defaulted to
//!   literal `true`.
//! * **`ARH-002` (`VacuousPostcondition`)**: a postcondition or conclusion that
//!   is trivially satisfied regardless of implementation — literal `true`,
//!   `!false`, reflexive identity (`x == x`, `x <= x`, `x >= x`), trivial
//!   cancellation (`x - x == 0`), tautological implication/disjunction
//!   (`P => P`, `P || !P`, `true || P`, `false => P`), or a constant-only
//!   comparison with zero free variables and zero calls that evaluates to `true`.
//! * **`ARH-003` (`AssumptionEchoing`)**: every non-vacuous `ensures` conjunct
//!   is already syntactically present among the flattened `requires` conjuncts
//!   (including axioms desugared by the parser from `requires R ensures E` into
//!   `!R || E` or explicit `R => E`).
//! * **`ARH-004` (`ContradictoryPrecondition`)**: preconditions that are
//!   syntactically unsatisfiable — literal `false`, `!true`, irreflexive
//!   contradiction (`x != x`, `x < x`, `x > x`), constant-only expression
//!   evaluating to `false`, or a contradictory conjunct pair (`P` and `!P`,
//!   `a == b` and `a != b`, `a < b` and `a >= b`, etc.).
//!
//! All traversals are depth-bounded (`MAX_ANALYSIS_DEPTH`) so deeply nested ASTs
//! cannot cause unbounded stack recursion.

use serde::{Deserialize, Serialize};
use verum_ast::decl::{
    AxiomDecl, ProofBody, ProofCase, ProofMethod, ProofStep, ProofStepKind, ProofStructure,
    TacticExpr, TheoremDecl,
};
use verum_ast::expr::{BinOp, Expr, ExprKind, UnOp};
use verum_ast::literal::{Literal, LiteralKind};
use verum_ast::ty::PathSegment;
use verum_common::{List, Maybe, Set, Text};

use crate::contract::{ContractBinOp, ContractExpr, ContractSpec, ContractUnOp};

/// Structural depth bound for AST / contract expression inspection.
const MAX_ANALYSIS_DEPTH: usize = 256;

// =============================================================================
// Public Diagnostic Types
// =============================================================================

/// Anti-reward-hacking rule identifier (`ARH-001..004`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum HonestyRule {
    /// `ARH-001`: Empty `ensures` with a defaulted literal `true` proposition.
    EmptyOrDefaultedProposition,
    /// `ARH-002`: Vacuous postcondition or constant-only tautology.
    VacuousPostcondition,
    /// `ARH-003`: Assumption-echoing contract/axiom (`ensures ⊆ requires`).
    AssumptionEchoing,
    /// `ARH-004`: Explicitly unsatisfiable or contradictory preconditions.
    ContradictoryPrecondition,
}

impl HonestyRule {
    /// Shared remediation for early architecture checks and verification.
    pub const fn remedy(self) -> &'static str {
        match self {
            Self::EmptyOrDefaultedProposition => {
                "State an explicit non-trivial `ensures` clause or proposition describing what must hold"
            }
            Self::VacuousPostcondition => {
                "Replace the tautological postcondition with a substantive invariant over the inputs and result"
            }
            Self::AssumptionEchoing => {
                "Ensure the postcondition establishes a consequence strictly beyond repeating `requires`"
            }
            Self::ContradictoryPrecondition => {
                "Fix the contradictory `requires` clauses so at least one valid input satisfies the precondition"
            }
        }
    }

    /// Stable rule identifier string (`"ARH-001"`..`"ARH-004"`).
    pub const fn code(self) -> &'static str {
        match self {
            Self::EmptyOrDefaultedProposition => "ARH-001",
            Self::VacuousPostcondition => "ARH-002",
            Self::AssumptionEchoing => "ARH-003",
            Self::ContradictoryPrecondition => "ARH-004",
        }
    }

    /// Stable snake_case diagnostic tag for JSON/audit reports.
    pub const fn tag(self) -> &'static str {
        match self {
            Self::EmptyOrDefaultedProposition => "empty_or_defaulted_proposition",
            Self::VacuousPostcondition => "vacuous_postcondition",
            Self::AssumptionEchoing => "assumption_echoing",
            Self::ContradictoryPrecondition => "contradictory_precondition",
        }
    }
}

/// A single anti-reward-hacking violation detected on a contract, theorem, or axiom.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HonestyViolation {
    /// The ARH rule that fired.
    pub rule: HonestyRule,
    /// Human-readable explanation of why the specification is vacuous or unsound.
    pub message: Text,
    /// Canonicalized rendering of the offending clause/expression.
    pub clause_text: Text,
    /// Original AST location, absent for contract IR or deserialized verdicts.
    #[serde(skip)]
    pub span: Maybe<verum_ast::Span>,
}

impl HonestyViolation {
    fn at(mut self, span: impl Into<Maybe<verum_ast::Span>>) -> Self {
        self.span = span.into();
        self
    }

    fn new(rule: HonestyRule, message: impl Into<Text>, clause_text: impl Into<Text>) -> Self {
        Self {
            rule,
            message: message.into(),
            clause_text: clause_text.into(),
            span: None,
        }
    }
}

// =============================================================================
// Public Entry Points — AST (`TheoremDecl`, `AxiomDecl`, `Expr`)
// =============================================================================

/// Analyze a [`TheoremDecl`] (theorem, lemma, or corollary) for anti-reward-hacking
/// violations (`ARH-001..004`).
pub fn check_theorem_honesty(decl: &TheoremDecl) -> List<HonestyViolation> {
    let mut violations = List::new();

    // Without a clause the parser may synthesize a literal with an empty
    // span. Identify the declaration that needs a proposition instead.
    if decl.ensures.is_empty() && ast_is_all_true_literals(&decl.proposition, 0) {
        violations.push(HonestyViolation::new(
            HonestyRule::EmptyOrDefaultedProposition,
            format!(
                "theorem `{}` has no `ensures` clauses and a literal `true` proposition",
                decl.name.as_str()
            ),
            canonicalize_ast(&decl.proposition, 0),
        ).at(decl.name.span));
        // Still check `requires` for ARH-004 even when proposition is defaulted.
        check_ast_requires_contradiction(decl.requires.as_slice(), &mut violations);
        return violations;
    }

    if !decl.ensures.is_empty() {
        return check_ast_contract_honesty(decl.requires.as_slice(), decl.ensures.as_slice());
    }

    // Proposition-style theorem (`theorem foo(...): prop { ... }`).
    // Check explicit requires (if any) + proposition, including top-level
    // implication `R -> E` or `!R || E`.
    check_ast_requires_contradiction(decl.requires.as_slice(), &mut violations);
    check_ast_proposition_honesty(&decl.proposition, &decl.requires, &mut violations);
    violations
}

/// Analyze an [`AxiomDecl`] for anti-reward-hacking violations (`ARH-001..004`).
///
/// The parser desugars `axiom name(...) requires R ensures E;` into
/// `proposition = !R || E` (and explicit `R -> E` uses `BinOp::Imply`). This
/// analyzer decomposes both forms so assumption-echoing (`ARH-003`) and
/// contradictory premises (`ARH-004`) are caught alongside bare `true` axioms
/// (`ARH-001`) and vacuous conclusions (`ARH-002`).
pub fn check_axiom_honesty(decl: &AxiomDecl) -> List<HonestyViolation> {
    let mut violations = List::new();

    if ast_is_all_true_literals(&decl.proposition, 0) {
        violations.push(HonestyViolation::new(
            HonestyRule::EmptyOrDefaultedProposition,
            format!(
                "axiom `{}` has a literal `true` placeholder proposition",
                decl.name.as_str()
            ),
            canonicalize_ast(&decl.proposition, 0),
        ).at(decl.name.span));
        return violations;
    }

    let empty_reqs: List<Expr> = List::new();
    check_ast_proposition_honesty(&decl.proposition, &empty_reqs, &mut violations);
    violations
}

/// Analyze explicit AST `requires` and `ensures` clause lists for `ARH-002..004`.
pub fn check_ast_contract_honesty(requires: &[Expr], ensures: &[Expr]) -> List<HonestyViolation> {
    let mut violations = List::new();

    // ARH-004: contradictory / unsatisfiable preconditions.
    check_ast_requires_contradiction(requires, &mut violations);

    // Flatten requires conjuncts.
    let mut req_conjuncts: List<&Expr> = List::new();
    for r in requires {
        flatten_ast_and(r, &mut req_conjuncts, 0);
    }
    let req_canon: Set<Text> = req_conjuncts
        .iter()
        .map(|e| canonicalize_ast(e, 0))
        .collect();

    // ARH-002: vacuous postconditions & ARH-003: assumption echoing.
    let mut ens_conjuncts: List<&Expr> = List::new();
    for e in ensures {
        flatten_ast_and(e, &mut ens_conjuncts, 0);
    }

    let mut non_vacuous_ensures = 0usize;
    let mut first_echo = None;
    let mut echoed_ensures = 0usize;
    let mut echoed_texts: List<Text> = List::new();

    for conj in ens_conjuncts.iter() {
        if ast_expr_is_vacuous_tautology(conj) {
            let text = canonicalize_ast(conj, 0);
            violations.push(HonestyViolation::new(
                HonestyRule::VacuousPostcondition,
                format!("postcondition `{}` is a vacuous tautology", text.as_str()),
                text,
            ).at(conj.span));
        } else {
            non_vacuous_ensures += 1;
            let text = canonicalize_ast(conj, 0);
            if req_canon.contains(&text) || ast_disjunct_in_requires(conj, &req_canon, 0) {
                first_echo.get_or_insert(conj.span);
                echoed_ensures += 1;
                echoed_texts.push(text);
            }
        }
    }

    if non_vacuous_ensures > 0 && echoed_ensures == non_vacuous_ensures && !req_canon.is_empty() {
        let joined = join_texts(&echoed_texts, " && ");
        violations.push(HonestyViolation::new(
            HonestyRule::AssumptionEchoing,
            format!(
                "all non-vacuous postconditions (`{}`) are already assumed in `requires`",
                joined.as_str()
            ),
            joined,
        ).at(first_echo));
    }

    violations
}

/// Return `true` iff an AST expression is a syntactically recognizable vacuous
/// tautology (`ARH-002`).
pub fn ast_expr_is_vacuous_tautology(expr: &Expr) -> bool {
    ast_is_vacuous_inner(expr, 0)
}

/// Return `true` iff an AST expression is a syntactically recognizable
/// contradiction (`ARH-004`).
pub fn ast_expr_is_contradiction(expr: &Expr) -> bool {
    ast_is_contradiction_inner(expr, 0)
}

// =============================================================================
// Public Entry Points — Contract DSL (`ContractSpec`, `ContractExpr`)
// =============================================================================

/// Analyze a parsed [`ContractSpec`] (`contract#"..."`) for anti-reward-hacking
/// violations (`ARH-002..004`).
pub fn check_contract_spec_honesty(spec: &ContractSpec) -> List<HonestyViolation> {
    let mut violations = List::new();

    // Flatten preconditions and check ARH-004.
    let mut req_conjuncts: List<&ContractExpr> = List::new();
    for pred in spec.preconditions.iter() {
        flatten_contract_and(&pred.expr, &mut req_conjuncts, 0);
    }
    check_contract_requires_contradiction(&req_conjuncts, &mut violations);

    let req_canon: Set<Text> = req_conjuncts
        .iter()
        .map(|e| canonicalize_contract(e, 0))
        .collect();

    // Flatten postconditions and check ARH-002 + ARH-003.
    let mut ens_conjuncts: List<&ContractExpr> = List::new();
    for pred in spec.postconditions.iter() {
        flatten_contract_and(&pred.expr, &mut ens_conjuncts, 0);
    }

    let mut non_vacuous_ensures = 0usize;
    let mut echoed_ensures = 0usize;
    let mut echoed_texts: List<Text> = List::new();

    for conj in ens_conjuncts.iter() {
        if contract_expr_is_vacuous_tautology(conj) {
            let text = canonicalize_contract(conj, 0);
            violations.push(HonestyViolation::new(
                HonestyRule::VacuousPostcondition,
                format!("postcondition `{}` is a vacuous tautology", text.as_str()),
                text,
            ));
        } else {
            non_vacuous_ensures += 1;
            let text = canonicalize_contract(conj, 0);
            if req_canon.contains(&text) || contract_disjunct_in_requires(conj, &req_canon, 0) {
                echoed_ensures += 1;
                echoed_texts.push(text);
            }
        }
    }

    if non_vacuous_ensures > 0 && echoed_ensures == non_vacuous_ensures && !req_canon.is_empty() {
        let joined = join_texts(&echoed_texts, " && ");
        violations.push(HonestyViolation::new(
            HonestyRule::AssumptionEchoing,
            format!(
                "all non-vacuous postconditions (`{}`) are already assumed in `requires`",
                joined.as_str()
            ),
            joined,
        ));
    }

    violations
}

/// Return `true` iff a [`ContractExpr`] is a syntactically recognizable vacuous
/// tautology (`ARH-002`).
pub fn contract_expr_is_vacuous_tautology(expr: &ContractExpr) -> bool {
    contract_is_vacuous_inner(expr, 0)
}

/// Return `true` iff a [`ContractExpr`] is a syntactically recognizable
/// contradiction (`ARH-004`).
pub fn contract_expr_is_contradiction(expr: &ContractExpr) -> bool {
    contract_is_contradiction_inner(expr, 0)
}

// =============================================================================
// AST Proposition & Implication Decomposition
// =============================================================================

fn check_ast_proposition_honesty(
    prop: &Expr,
    extra_requires: &List<Expr>,
    violations: &mut List<HonestyViolation>,
) {
    let stripped = strip_ast_parens(prop, 0);

    // Strip outer universal quantifiers to inspect implication body `forall x. R -> E`.
    if let ExprKind::Forall { body, .. } = &stripped.kind {
        if ast_is_vacuous_inner(body, 1) {
            let text = canonicalize_ast(prop, 0);
            violations.push(HonestyViolation::new(
                HonestyRule::VacuousPostcondition,
                format!("quantified proposition `{}` is a vacuous tautology", text.as_str()),
                text,
            ).at(prop.span));
            return;
        }
        check_ast_proposition_honesty(body, extra_requires, violations);
        return;
    }

    // Decompose implication `R -> E` or parser-desugared `!R || E`.
    if let Some((antecedent, consequent)) = decompose_ast_implication(stripped) {
        let mut reqs: List<Expr> = List::new();
        for r in extra_requires.iter() {
            reqs.push(r.clone());
        }
        reqs.push(antecedent.clone());

        let sub = check_ast_contract_honesty(reqs.as_slice(), std::slice::from_ref(consequent));
        for v in sub {
            violations.push(v);
        }
        return;
    }

    // Otherwise check the proposition directly as an ensures clause against extra_requires.
    if extra_requires.is_empty() {
        let mut conjuncts: List<&Expr> = List::new();
        flatten_ast_and(stripped, &mut conjuncts, 0);
        for conj in conjuncts.iter() {
            if ast_expr_is_vacuous_tautology(conj) {
                let text = canonicalize_ast(conj, 0);
                violations.push(HonestyViolation::new(
                    HonestyRule::VacuousPostcondition,
                    format!("proposition `{}` is a vacuous tautology", text.as_str()),
                    text,
                ).at(conj.span));
            }
        }
    } else {
        let sub =
            check_ast_contract_honesty(extra_requires.as_slice(), std::slice::from_ref(stripped));
        for v in sub {
            violations.push(v);
        }
    }
}

/// Decompose `R -> E` or parser-desugared `!R || E` (or `E || !R`) into `(R, E)`.
fn decompose_ast_implication(expr: &Expr) -> Option<(&Expr, &Expr)> {
    let e = strip_ast_parens(expr, 0);
    match &e.kind {
        ExprKind::Binary {
            op: BinOp::Imply,
            left,
            right,
        } => Some((strip_ast_parens(left, 0), strip_ast_parens(right, 0))),
        ExprKind::Binary {
            op: BinOp::Or,
            left,
            right,
        } => {
            let l = strip_ast_parens(left, 0);
            let r = strip_ast_parens(right, 0);
            if let ExprKind::Unary {
                op: UnOp::Not,
                expr: inner,
            } = &l.kind
            {
                return Some((strip_ast_parens(inner, 0), r));
            }
            if let ExprKind::Unary {
                op: UnOp::Not,
                expr: inner,
            } = &r.kind
            {
                return Some((strip_ast_parens(inner, 0), l));
            }
            None
        }
        _ => None,
    }
}

fn strip_ast_parens(mut expr: &Expr, mut depth: usize) -> &Expr {
    while depth < MAX_ANALYSIS_DEPTH {
        match &expr.kind {
            ExprKind::Paren(inner) => {
                expr = inner;
                depth += 1;
            }
            _ => break,
        }
    }
    expr
}

fn flatten_ast_and<'a>(expr: &'a Expr, out: &mut List<&'a Expr>, depth: usize) {
    if depth >= MAX_ANALYSIS_DEPTH {
        out.push(expr);
        return;
    }
    let e = strip_ast_parens(expr, depth);
    if let ExprKind::Binary {
        op: BinOp::And,
        left,
        right,
    } = &e.kind
    {
        flatten_ast_and(left, out, depth + 1);
        flatten_ast_and(right, out, depth + 1);
    } else {
        out.push(e);
    }
}

fn ast_is_all_true_literals(expr: &Expr, depth: usize) -> bool {
    if depth >= MAX_ANALYSIS_DEPTH {
        return false;
    }
    let e = strip_ast_parens(expr, depth);
    match &e.kind {
        ExprKind::Literal(lit) => matches!(lit.kind, LiteralKind::Bool(true)),
        ExprKind::Binary {
            op: BinOp::And,
            left,
            right,
        } => ast_is_all_true_literals(left, depth + 1) && ast_is_all_true_literals(right, depth + 1),
        _ => false,
    }
}

// =============================================================================
// AST Vacuity & Contradiction Recognizers
// =============================================================================

fn ast_is_vacuous_inner(expr: &Expr, depth: usize) -> bool {
    if depth >= MAX_ANALYSIS_DEPTH {
        return false;
    }
    let e = strip_ast_parens(expr, depth);

    // Pure constant-only expression with zero free variables and zero calls that evaluates to true.
    if ast_has_no_vars_or_calls(e, depth) && eval_const_ast_bool(e, depth) == Some(true) {
        return true;
    }

    match &e.kind {
        ExprKind::Literal(lit) => matches!(lit.kind, LiteralKind::Bool(true)),
        ExprKind::Unary {
            op: UnOp::Not,
            expr: inner,
        } => ast_is_contradiction_inner(inner, depth + 1),
        ExprKind::Binary { op, left, right } => {
            let l = strip_ast_parens(left, depth + 1);
            let r = strip_ast_parens(right, depth + 1);
            match op {
                BinOp::And => {
                    ast_is_vacuous_inner(l, depth + 1) && ast_is_vacuous_inner(r, depth + 1)
                }
                BinOp::Or => {
                    ast_is_vacuous_inner(l, depth + 1)
                        || ast_is_vacuous_inner(r, depth + 1)
                        || ast_are_complements(l, r, depth + 1)
                }
                BinOp::Imply => {
                    ast_is_vacuous_inner(r, depth + 1)
                        || ast_is_contradiction_inner(l, depth + 1)
                        || canonicalize_ast(l, depth + 1) == canonicalize_ast(r, depth + 1)
                }
                BinOp::Iff => canonicalize_ast(l, depth + 1) == canonicalize_ast(r, depth + 1),
                BinOp::Eq | BinOp::Le | BinOp::Ge => {
                    if canonicalize_ast(l, depth + 1) == canonicalize_ast(r, depth + 1) {
                        return true;
                    }
                    // Catch `x - x == 0`, `0 == x - x`, `x - x <= 0`, `x - x >= 0`.
                    (ast_is_self_subtraction(l, depth + 1) && ast_is_zero_literal(r))
                        || (ast_is_zero_literal(l) && ast_is_self_subtraction(r, depth + 1))
                }
                _ => false,
            }
        }
        ExprKind::Forall { body, .. } | ExprKind::Exists { body, .. } => {
            ast_is_vacuous_inner(body, depth + 1)
        }
        ExprKind::If {
            then_branch,
            else_branch: Maybe::Some(else_e),
            ..
        } if then_branch.stmts.is_empty() => {
            if let Maybe::Some(then_e) = &then_branch.expr {
                ast_is_vacuous_inner(then_e, depth + 1) && ast_is_vacuous_inner(else_e, depth + 1)
            } else {
                false
            }
        }
        _ => false,
    }
}

fn ast_is_contradiction_inner(expr: &Expr, depth: usize) -> bool {
    if depth >= MAX_ANALYSIS_DEPTH {
        return false;
    }
    let e = strip_ast_parens(expr, depth);

    // Pure constant-only expression with zero free variables and zero calls that evaluates to false.
    if ast_has_no_vars_or_calls(e, depth) && eval_const_ast_bool(e, depth) == Some(false) {
        return true;
    }

    match &e.kind {
        ExprKind::Literal(lit) => matches!(lit.kind, LiteralKind::Bool(false)),
        ExprKind::Unary {
            op: UnOp::Not,
            expr: inner,
        } => ast_is_vacuous_inner(inner, depth + 1),
        ExprKind::Binary { op, left, right } => {
            let l = strip_ast_parens(left, depth + 1);
            let r = strip_ast_parens(right, depth + 1);
            match op {
                BinOp::And => {
                    ast_is_contradiction_inner(l, depth + 1)
                        || ast_is_contradiction_inner(r, depth + 1)
                        || ast_are_complements(l, r, depth + 1)
                }
                BinOp::Or => {
                    ast_is_contradiction_inner(l, depth + 1)
                        && ast_is_contradiction_inner(r, depth + 1)
                }
                BinOp::Ne | BinOp::Lt | BinOp::Gt => {
                    if canonicalize_ast(l, depth + 1) == canonicalize_ast(r, depth + 1) {
                        return true;
                    }
                    // `x - x != 0`, `x - x < 0`, `x - x > 0`
                    (ast_is_self_subtraction(l, depth + 1) && ast_is_zero_literal(r))
                        || (ast_is_zero_literal(l) && ast_is_self_subtraction(r, depth + 1))
                }
                _ => false,
            }
        }
        ExprKind::If {
            then_branch,
            else_branch: Maybe::Some(else_e),
            ..
        } if then_branch.stmts.is_empty() => {
            if let Maybe::Some(then_e) = &then_branch.expr {
                ast_is_contradiction_inner(then_e, depth + 1)
                    && ast_is_contradiction_inner(else_e, depth + 1)
            } else {
                false
            }
        }
        _ => false,
    }
}

/// Return `true` iff `expr` is a disjunction `D1 || D2 || ...` where at least
/// one disjunct is already syntactically present in `req_canon` (so `requires => expr`
/// holds by propositional weakening regardless of the implementation).
fn ast_disjunct_in_requires(expr: &Expr, req_canon: &Set<Text>, depth: usize) -> bool {
    if depth >= MAX_ANALYSIS_DEPTH {
        return false;
    }
    let e = strip_ast_parens(expr, depth);
    if let ExprKind::Binary {
        op: BinOp::Or,
        left,
        right,
    } = &e.kind
    {
        return ast_disjunct_in_requires(left, req_canon, depth + 1)
            || ast_disjunct_in_requires(right, req_canon, depth + 1);
    }
    let canon = canonicalize_ast(e, depth);
    req_canon.contains(&canon)
}

fn ast_is_self_subtraction(expr: &Expr, depth: usize) -> bool {
    if depth >= MAX_ANALYSIS_DEPTH {
        return false;
    }
    let e = strip_ast_parens(expr, depth);
    if let ExprKind::Binary {
        op: BinOp::Sub,
        left,
        right,
    } = &e.kind
    {
        canonicalize_ast(left, depth + 1) == canonicalize_ast(right, depth + 1)
    } else {
        false
    }
}

fn ast_is_zero_literal(expr: &Expr) -> bool {
    let e = strip_ast_parens(expr, 0);
    match &e.kind {
        ExprKind::Literal(lit) => match &lit.kind {
            LiteralKind::Int(i) => i.value == 0,
            LiteralKind::Float(f) => f.value == 0.0,
            _ => false,
        },
        _ => false,
    }
}

fn ast_has_no_vars_or_calls(expr: &Expr, depth: usize) -> bool {
    if depth >= MAX_ANALYSIS_DEPTH {
        return false;
    }
    let e = strip_ast_parens(expr, depth);
    match &e.kind {
        ExprKind::Literal(lit) => matches!(
            lit.kind,
            LiteralKind::Bool(_)
                | LiteralKind::Int(_)
                | LiteralKind::Float(_)
                | LiteralKind::Char(_)
                | LiteralKind::Text(_)
        ),
        ExprKind::Unary { op, expr: inner } => {
            matches!(op, UnOp::Not | UnOp::Neg) && ast_has_no_vars_or_calls(inner, depth + 1)
        }
        ExprKind::Binary { op, left, right } => {
            matches!(
                op,
                BinOp::Add
                    | BinOp::Sub
                    | BinOp::Mul
                    | BinOp::Div
                    | BinOp::Rem
                    | BinOp::Eq
                    | BinOp::Ne
                    | BinOp::Lt
                    | BinOp::Le
                    | BinOp::Gt
                    | BinOp::Ge
                    | BinOp::And
                    | BinOp::Or
                    | BinOp::Imply
                    | BinOp::Iff
            ) && ast_has_no_vars_or_calls(left, depth + 1)
                && ast_has_no_vars_or_calls(right, depth + 1)
        }
        _ => false,
    }
}

#[derive(Debug, Clone, PartialEq)]
enum ConstVal {
    Bool(bool),
    Int(i128),
    Text(Text),
    Char(char),
}

fn eval_const_ast(expr: &Expr, depth: usize) -> Option<ConstVal> {
    if depth >= MAX_ANALYSIS_DEPTH {
        return None;
    }
    let e = strip_ast_parens(expr, depth);
    match &e.kind {
        ExprKind::Literal(lit) => match &lit.kind {
            LiteralKind::Bool(b) => Some(ConstVal::Bool(*b)),
            LiteralKind::Int(i) => Some(ConstVal::Int(i.value)),
            LiteralKind::Char(c) => Some(ConstVal::Char(*c)),
            LiteralKind::Text(s) => Some(ConstVal::Text(Text::from(s.as_str()))),
            _ => None,
        },
        ExprKind::Unary { op, expr: inner } => {
            let v = eval_const_ast(inner, depth + 1)?;
            match (op, v) {
                (UnOp::Not, ConstVal::Bool(b)) => Some(ConstVal::Bool(!b)),
                (UnOp::Neg, ConstVal::Int(n)) => n.checked_neg().map(ConstVal::Int),
                _ => None,
            }
        }
        ExprKind::Binary { op, left, right } => {
            let lv = eval_const_ast(left, depth + 1)?;
            let rv = eval_const_ast(right, depth + 1)?;
            match (op, lv, rv) {
                (BinOp::Add, ConstVal::Int(a), ConstVal::Int(b)) => a.checked_add(b).map(ConstVal::Int),
                (BinOp::Sub, ConstVal::Int(a), ConstVal::Int(b)) => a.checked_sub(b).map(ConstVal::Int),
                (BinOp::Mul, ConstVal::Int(a), ConstVal::Int(b)) => a.checked_mul(b).map(ConstVal::Int),
                (BinOp::Div, ConstVal::Int(a), ConstVal::Int(b)) if b != 0 => {
                    a.checked_div(b).map(ConstVal::Int)
                }
                (BinOp::Rem, ConstVal::Int(a), ConstVal::Int(b)) if b != 0 => {
                    a.checked_rem(b).map(ConstVal::Int)
                }
                (BinOp::Eq, a, b) => Some(ConstVal::Bool(a == b)),
                (BinOp::Ne, a, b) => Some(ConstVal::Bool(a != b)),
                (BinOp::Lt, ConstVal::Int(a), ConstVal::Int(b)) => Some(ConstVal::Bool(a < b)),
                (BinOp::Le, ConstVal::Int(a), ConstVal::Int(b)) => Some(ConstVal::Bool(a <= b)),
                (BinOp::Gt, ConstVal::Int(a), ConstVal::Int(b)) => Some(ConstVal::Bool(a > b)),
                (BinOp::Ge, ConstVal::Int(a), ConstVal::Int(b)) => Some(ConstVal::Bool(a >= b)),
                (BinOp::And, ConstVal::Bool(a), ConstVal::Bool(b)) => Some(ConstVal::Bool(a && b)),
                (BinOp::Or, ConstVal::Bool(a), ConstVal::Bool(b)) => Some(ConstVal::Bool(a || b)),
                (BinOp::Imply, ConstVal::Bool(a), ConstVal::Bool(b)) => {
                    Some(ConstVal::Bool(!a || b))
                }
                (BinOp::Iff, ConstVal::Bool(a), ConstVal::Bool(b)) => Some(ConstVal::Bool(a == b)),
                _ => None,
            }
        }
        _ => None,
    }
}

fn eval_const_ast_bool(expr: &Expr, depth: usize) -> Option<bool> {
    match eval_const_ast(expr, depth) {
        Some(ConstVal::Bool(b)) => Some(b),
        _ => None,
    }
}

fn ast_are_complements(a: &Expr, b: &Expr, depth: usize) -> bool {
    if depth >= MAX_ANALYSIS_DEPTH {
        return false;
    }
    let a = strip_ast_parens(a, depth);
    let b = strip_ast_parens(b, depth);

    // Direct negation: `P` and `!P` (either order).
    if let ExprKind::Unary {
        op: UnOp::Not,
        expr: inner,
    } = &a.kind
    {
        if canonicalize_ast(inner, depth + 1) == canonicalize_ast(b, depth + 1) {
            return true;
        }
    }
    if let ExprKind::Unary {
        op: UnOp::Not,
        expr: inner,
    } = &b.kind
    {
        if canonicalize_ast(inner, depth + 1) == canonicalize_ast(a, depth + 1) {
            return true;
        }
    }

    // Contradictory comparison pairs over identical operands.
    if let (
        ExprKind::Binary {
            op: op1,
            left: l1,
            right: r1,
        },
        ExprKind::Binary {
            op: op2,
            left: l2,
            right: r2,
        },
    ) = (&a.kind, &b.kind)
    {
        let cl1 = canonicalize_ast(l1, depth + 1);
        let cr1 = canonicalize_ast(r1, depth + 1);
        let cl2 = canonicalize_ast(l2, depth + 1);
        let cr2 = canonicalize_ast(r2, depth + 1);

        let same_dir = cl1 == cl2 && cr1 == cr2;
        let flipped_dir = cl1 == cr2 && cr1 == cl2;

        if same_dir {
            return matches!(
                (op1, op2),
                (BinOp::Eq, BinOp::Ne)
                    | (BinOp::Ne, BinOp::Eq)
                    | (BinOp::Lt, BinOp::Ge)
                    | (BinOp::Ge, BinOp::Lt)
                    | (BinOp::Le, BinOp::Gt)
                    | (BinOp::Gt, BinOp::Le)
                    | (BinOp::Lt, BinOp::Gt)
                    | (BinOp::Gt, BinOp::Lt)
                    | (BinOp::Lt, BinOp::Eq)
                    | (BinOp::Eq, BinOp::Lt)
                    | (BinOp::Gt, BinOp::Eq)
                    | (BinOp::Eq, BinOp::Gt)
            );
        }
        if flipped_dir {
            return matches!(
                (op1, op2),
                (BinOp::Eq, BinOp::Ne)
                    | (BinOp::Ne, BinOp::Eq)
                    | (BinOp::Lt, BinOp::Lt)
                    | (BinOp::Gt, BinOp::Gt)
                    | (BinOp::Lt, BinOp::Le)
                    | (BinOp::Le, BinOp::Lt)
                    | (BinOp::Gt, BinOp::Ge)
                    | (BinOp::Ge, BinOp::Gt)
                    | (BinOp::Lt, BinOp::Eq)
                    | (BinOp::Eq, BinOp::Lt)
                    | (BinOp::Gt, BinOp::Eq)
                    | (BinOp::Eq, BinOp::Gt)
            );
        }
    }

    false
}

fn check_ast_requires_contradiction(
    requires: &[Expr],
    violations: &mut List<HonestyViolation>,
) {
    let mut conjuncts: List<&Expr> = List::new();
    for r in requires.iter() {
        flatten_ast_and(r, &mut conjuncts, 0);
    }

    for conj in conjuncts.iter() {
        if ast_is_contradiction_inner(conj, 0) {
            let text = canonicalize_ast(conj, 0);
            violations.push(HonestyViolation::new(
                HonestyRule::ContradictoryPrecondition,
                format!("precondition `{}` is unsatisfiable", text.as_str()),
                text,
            ).at(conj.span));
        }
    }

    // Check pairwise contradictions (`P` and `!P`, `a < b` and `a >= b`, ...).
    let n = conjuncts.len();
    for i in 0..n {
        for j in (i + 1)..n {
            if ast_are_complements(conjuncts[i], conjuncts[j], 0) {
                let left = canonicalize_ast(conjuncts[i], 0);
                let right = canonicalize_ast(conjuncts[j], 0);
                let pair = Text::from(format!("{} && {}", left.as_str(), right.as_str()));
                violations.push(HonestyViolation::new(
                    HonestyRule::ContradictoryPrecondition,
                    format!(
                        "preconditions `{}` and `{}` are mutually contradictory",
                        left.as_str(),
                        right.as_str()
                    ),
                    pair,
                ).at(conjuncts[j].span));
                return;
            }
        }
    }
}

/// Deterministic span-independent canonical text of an AST expression.
fn canonicalize_ast(expr: &Expr, depth: usize) -> Text {
    if depth >= MAX_ANALYSIS_DEPTH {
        return Text::from("<max-depth>");
    }
    let e = strip_ast_parens(expr, depth);
    match &e.kind {
        ExprKind::Literal(lit) => canonicalize_literal(lit),
        ExprKind::Path(path) => {
            let mut parts: List<Text> = List::new();
            for seg in path.segments.iter() {
                match seg {
                    PathSegment::Name(id) => parts.push(id.name.clone()),
                    PathSegment::SelfValue => parts.push(Text::from("self")),
                    PathSegment::Super => parts.push(Text::from("super")),
                    PathSegment::Cog => parts.push(Text::from("cog")),
                    PathSegment::Relative => parts.push(Text::from(".")),
                }
            }
            join_texts(&parts, ".")
        }
        ExprKind::Unary { op, expr: inner } => {
            // Double negation `!!P` normalizes to `P`.
            if matches!(op, UnOp::Not) {
                let inner_s = strip_ast_parens(inner, depth + 1);
                if let ExprKind::Unary {
                    op: UnOp::Not,
                    expr: dbl,
                } = &inner_s.kind
                {
                    return canonicalize_ast(dbl, depth + 2);
                }
            }
            let inner_t = canonicalize_ast(inner, depth + 1);
            Text::from(format!("({}{})", op.as_str(), inner_t.as_str()))
        }
        ExprKind::Binary { op, left, right } => {
            let l = canonicalize_ast(left, depth + 1);
            let r = canonicalize_ast(right, depth + 1);
            Text::from(format!("({} {} {})", l.as_str(), op.as_str(), r.as_str()))
        }
        ExprKind::Call { func, args, .. } => {
            let f = canonicalize_ast(func, depth + 1);
            let mut arg_ts: List<Text> = List::new();
            for a in args.iter() {
                arg_ts.push(canonicalize_ast(a, depth + 1));
            }
            Text::from(format!(
                "{}({})",
                f.as_str(),
                join_texts(&arg_ts, ", ").as_str()
            ))
        }
        ExprKind::MethodCall {
            receiver,
            method,
            args,
            ..
        } => {
            let recv = canonicalize_ast(receiver, depth + 1);
            let mut arg_ts: List<Text> = List::new();
            for a in args.iter() {
                arg_ts.push(canonicalize_ast(a, depth + 1));
            }
            Text::from(format!(
                "{}.{}({})",
                recv.as_str(),
                method.as_str(),
                join_texts(&arg_ts, ", ").as_str()
            ))
        }
        ExprKind::Field { expr: inner, field } => {
            let base = canonicalize_ast(inner, depth + 1);
            Text::from(format!("{}.{}", base.as_str(), field.as_str()))
        }
        ExprKind::Index { expr: base, index } => {
            let b = canonicalize_ast(base, depth + 1);
            let i = canonicalize_ast(index, depth + 1);
            Text::from(format!("{}[{}]", b.as_str(), i.as_str()))
        }
        ExprKind::Tuple(elems) => {
            let mut parts: List<Text> = List::new();
            for el in elems.iter() {
                parts.push(canonicalize_ast(el, depth + 1));
            }
            Text::from(format!("({})", join_texts(&parts, ", ").as_str()))
        }
        ExprKind::Forall { bindings, body } => {
            let b = canonicalize_ast(body, depth + 1);
            Text::from(format!("(forall[{}]. {})", bindings.len(), b.as_str()))
        }
        ExprKind::Exists { bindings, body } => {
            let b = canonicalize_ast(body, depth + 1);
            Text::from(format!("(exists[{}]. {})", bindings.len(), b.as_str()))
        }
        _ => Text::from(format!("{:?}", e.kind)),
    }
}

fn canonicalize_literal(lit: &Literal) -> Text {
    match &lit.kind {
        LiteralKind::Bool(b) => Text::from(if *b { "true" } else { "false" }),
        LiteralKind::Int(i) => Text::from(i.value.to_string()),
        LiteralKind::Float(f) => Text::from(f.value.to_string()),
        LiteralKind::Char(c) => Text::from(format!("'{}'", c)),
        LiteralKind::Text(s) => Text::from(format!("\"{}\"", s.as_str())),
        other => Text::from(format!("{:?}", other)),
    }
}

// =============================================================================
// Contract DSL (`ContractExpr`) Vacuity, Contradiction & Canonicalization
// =============================================================================

fn strip_contract_parens(mut expr: &ContractExpr, mut depth: usize) -> &ContractExpr {
    while depth < MAX_ANALYSIS_DEPTH {
        match expr {
            ContractExpr::Paren(inner) => {
                expr = inner;
                depth += 1;
            }
            _ => break,
        }
    }
    expr
}

fn flatten_contract_and<'a>(
    expr: &'a ContractExpr,
    out: &mut List<&'a ContractExpr>,
    depth: usize,
) {
    if depth >= MAX_ANALYSIS_DEPTH {
        out.push(expr);
        return;
    }
    let e = strip_contract_parens(expr, depth);
    if let ContractExpr::BinOp(ContractBinOp::And, left, right) = e {
        flatten_contract_and(left, out, depth + 1);
        flatten_contract_and(right, out, depth + 1);
    } else {
        out.push(e);
    }
}

fn contract_is_vacuous_inner(expr: &ContractExpr, depth: usize) -> bool {
    if depth >= MAX_ANALYSIS_DEPTH {
        return false;
    }
    let e = strip_contract_parens(expr, depth);

    if contract_has_no_vars_or_calls(e, depth) && eval_const_contract_bool(e, depth) == Some(true) {
        return true;
    }

    match e {
        ContractExpr::True => true,
        ContractExpr::UnOp(ContractUnOp::Not, inner) => {
            contract_is_contradiction_inner(inner, depth + 1)
        }
        ContractExpr::BinOp(op, left, right) => {
            let l = strip_contract_parens(left, depth + 1);
            let r = strip_contract_parens(right, depth + 1);
            match op {
                ContractBinOp::And => {
                    contract_is_vacuous_inner(l, depth + 1)
                        && contract_is_vacuous_inner(r, depth + 1)
                }
                ContractBinOp::Or => {
                    contract_is_vacuous_inner(l, depth + 1)
                        || contract_is_vacuous_inner(r, depth + 1)
                        || contract_are_complements(l, r, depth + 1)
                }
                ContractBinOp::Imply => {
                    contract_is_vacuous_inner(r, depth + 1)
                        || contract_is_contradiction_inner(l, depth + 1)
                        || canonicalize_contract(l, depth + 1)
                            == canonicalize_contract(r, depth + 1)
                }
                ContractBinOp::Eq | ContractBinOp::Le | ContractBinOp::Ge => {
                    if canonicalize_contract(l, depth + 1) == canonicalize_contract(r, depth + 1) {
                        return true;
                    }
                    (contract_is_self_subtraction(l, depth + 1) && contract_is_zero_literal(r))
                        || (contract_is_zero_literal(l)
                            && contract_is_self_subtraction(r, depth + 1))
                }
                _ => false,
            }
        }
        ContractExpr::Forall(_, body) | ContractExpr::Exists(_, body) => {
            contract_is_vacuous_inner(body, depth + 1)
        }
        ContractExpr::IfThenElse(_, then_e, else_e) => {
            contract_is_vacuous_inner(then_e, depth + 1)
                && contract_is_vacuous_inner(else_e, depth + 1)
        }
        _ => false,
    }
}

fn contract_is_contradiction_inner(expr: &ContractExpr, depth: usize) -> bool {
    if depth >= MAX_ANALYSIS_DEPTH {
        return false;
    }
    let e = strip_contract_parens(expr, depth);

    if contract_has_no_vars_or_calls(e, depth) && eval_const_contract_bool(e, depth) == Some(false)
    {
        return true;
    }

    match e {
        ContractExpr::False => true,
        ContractExpr::UnOp(ContractUnOp::Not, inner) => {
            contract_is_vacuous_inner(inner, depth + 1)
        }
        ContractExpr::BinOp(op, left, right) => {
            let l = strip_contract_parens(left, depth + 1);
            let r = strip_contract_parens(right, depth + 1);
            match op {
                ContractBinOp::And => {
                    contract_is_contradiction_inner(l, depth + 1)
                        || contract_is_contradiction_inner(r, depth + 1)
                        || contract_are_complements(l, r, depth + 1)
                }
                ContractBinOp::Or => {
                    contract_is_contradiction_inner(l, depth + 1)
                        && contract_is_contradiction_inner(r, depth + 1)
                }
                ContractBinOp::Ne | ContractBinOp::Lt | ContractBinOp::Gt => {
                    if canonicalize_contract(l, depth + 1) == canonicalize_contract(r, depth + 1) {
                        return true;
                    }
                    (contract_is_self_subtraction(l, depth + 1) && contract_is_zero_literal(r))
                        || (contract_is_zero_literal(l)
                            && contract_is_self_subtraction(r, depth + 1))
                }
                _ => false,
            }
        }
        ContractExpr::IfThenElse(_, then_e, else_e) => {
            contract_is_contradiction_inner(then_e, depth + 1)
                && contract_is_contradiction_inner(else_e, depth + 1)
        }
        _ => false,
    }
}

/// Return `true` iff a Contract DSL disjunction `D1 || D2 || ...` has any
/// disjunct already syntactically present in `req_canon`.
fn contract_disjunct_in_requires(
    expr: &ContractExpr,
    req_canon: &Set<Text>,
    depth: usize,
) -> bool {
    if depth >= MAX_ANALYSIS_DEPTH {
        return false;
    }
    let e = strip_contract_parens(expr, depth);
    if let ContractExpr::BinOp(ContractBinOp::Or, left, right) = e {
        return contract_disjunct_in_requires(left, req_canon, depth + 1)
            || contract_disjunct_in_requires(right, req_canon, depth + 1);
    }
    let canon = canonicalize_contract(e, depth);
    req_canon.contains(&canon)
}

fn contract_is_self_subtraction(expr: &ContractExpr, depth: usize) -> bool {
    if depth >= MAX_ANALYSIS_DEPTH {
        return false;
    }
    let e = strip_contract_parens(expr, depth);
    if let ContractExpr::BinOp(ContractBinOp::Sub, left, right) = e {
        canonicalize_contract(left, depth + 1) == canonicalize_contract(right, depth + 1)
    } else {
        false
    }
}

fn contract_is_zero_literal(expr: &ContractExpr) -> bool {
    match strip_contract_parens(expr, 0) {
        ContractExpr::Int(0) => true,
        ContractExpr::Float(f) => *f == 0.0,
        _ => false,
    }
}

fn contract_has_no_vars_or_calls(expr: &ContractExpr, depth: usize) -> bool {
    if depth >= MAX_ANALYSIS_DEPTH {
        return false;
    }
    let e = strip_contract_parens(expr, depth);
    match e {
        ContractExpr::True
        | ContractExpr::False
        | ContractExpr::Int(_)
        | ContractExpr::Float(_) => true,
        ContractExpr::UnOp(_, inner) => contract_has_no_vars_or_calls(inner, depth + 1),
        ContractExpr::BinOp(_, left, right) => {
            contract_has_no_vars_or_calls(left, depth + 1)
                && contract_has_no_vars_or_calls(right, depth + 1)
        }
        _ => false,
    }
}

fn eval_const_contract(expr: &ContractExpr, depth: usize) -> Option<ConstVal> {
    if depth >= MAX_ANALYSIS_DEPTH {
        return None;
    }
    let e = strip_contract_parens(expr, depth);
    match e {
        ContractExpr::True => Some(ConstVal::Bool(true)),
        ContractExpr::False => Some(ConstVal::Bool(false)),
        ContractExpr::Int(n) => Some(ConstVal::Int(i128::from(*n))),
        ContractExpr::UnOp(op, inner) => {
            let v = eval_const_contract(inner, depth + 1)?;
            match (op, v) {
                (ContractUnOp::Not, ConstVal::Bool(b)) => Some(ConstVal::Bool(!b)),
                (ContractUnOp::Neg, ConstVal::Int(n)) => n.checked_neg().map(ConstVal::Int),
                _ => None,
            }
        }
        ContractExpr::BinOp(op, left, right) => {
            let lv = eval_const_contract(left, depth + 1)?;
            let rv = eval_const_contract(right, depth + 1)?;
            match (op, lv, rv) {
                (ContractBinOp::Add, ConstVal::Int(a), ConstVal::Int(b)) => {
                    a.checked_add(b).map(ConstVal::Int)
                }
                (ContractBinOp::Sub, ConstVal::Int(a), ConstVal::Int(b)) => {
                    a.checked_sub(b).map(ConstVal::Int)
                }
                (ContractBinOp::Mul, ConstVal::Int(a), ConstVal::Int(b)) => {
                    a.checked_mul(b).map(ConstVal::Int)
                }
                (ContractBinOp::Div, ConstVal::Int(a), ConstVal::Int(b)) if b != 0 => {
                    a.checked_div(b).map(ConstVal::Int)
                }
                (ContractBinOp::Mod, ConstVal::Int(a), ConstVal::Int(b)) if b != 0 => {
                    a.checked_rem(b).map(ConstVal::Int)
                }
                (ContractBinOp::Eq, a, b) => Some(ConstVal::Bool(a == b)),
                (ContractBinOp::Ne, a, b) => Some(ConstVal::Bool(a != b)),
                (ContractBinOp::Lt, ConstVal::Int(a), ConstVal::Int(b)) => {
                    Some(ConstVal::Bool(a < b))
                }
                (ContractBinOp::Le, ConstVal::Int(a), ConstVal::Int(b)) => {
                    Some(ConstVal::Bool(a <= b))
                }
                (ContractBinOp::Gt, ConstVal::Int(a), ConstVal::Int(b)) => {
                    Some(ConstVal::Bool(a > b))
                }
                (ContractBinOp::Ge, ConstVal::Int(a), ConstVal::Int(b)) => {
                    Some(ConstVal::Bool(a >= b))
                }
                (ContractBinOp::And, ConstVal::Bool(a), ConstVal::Bool(b)) => {
                    Some(ConstVal::Bool(a && b))
                }
                (ContractBinOp::Or, ConstVal::Bool(a), ConstVal::Bool(b)) => {
                    Some(ConstVal::Bool(a || b))
                }
                (ContractBinOp::Imply, ConstVal::Bool(a), ConstVal::Bool(b)) => {
                    Some(ConstVal::Bool(!a || b))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn eval_const_contract_bool(expr: &ContractExpr, depth: usize) -> Option<bool> {
    match eval_const_contract(expr, depth) {
        Some(ConstVal::Bool(b)) => Some(b),
        _ => None,
    }
}

fn contract_are_complements(a: &ContractExpr, b: &ContractExpr, depth: usize) -> bool {
    if depth >= MAX_ANALYSIS_DEPTH {
        return false;
    }
    let a = strip_contract_parens(a, depth);
    let b = strip_contract_parens(b, depth);

    if let ContractExpr::UnOp(ContractUnOp::Not, inner) = a {
        if canonicalize_contract(inner, depth + 1) == canonicalize_contract(b, depth + 1) {
            return true;
        }
    }
    if let ContractExpr::UnOp(ContractUnOp::Not, inner) = b {
        if canonicalize_contract(inner, depth + 1) == canonicalize_contract(a, depth + 1) {
            return true;
        }
    }

    if let (
        ContractExpr::BinOp(op1, l1, r1),
        ContractExpr::BinOp(op2, l2, r2),
    ) = (a, b)
    {
        let cl1 = canonicalize_contract(l1, depth + 1);
        let cr1 = canonicalize_contract(r1, depth + 1);
        let cl2 = canonicalize_contract(l2, depth + 1);
        let cr2 = canonicalize_contract(r2, depth + 1);

        let same_dir = cl1 == cl2 && cr1 == cr2;
        let flipped_dir = cl1 == cr2 && cr1 == cl2;

        if same_dir {
            return matches!(
                (op1, op2),
                (ContractBinOp::Eq, ContractBinOp::Ne)
                    | (ContractBinOp::Ne, ContractBinOp::Eq)
                    | (ContractBinOp::Lt, ContractBinOp::Ge)
                    | (ContractBinOp::Ge, ContractBinOp::Lt)
                    | (ContractBinOp::Le, ContractBinOp::Gt)
                    | (ContractBinOp::Gt, ContractBinOp::Le)
                    | (ContractBinOp::Lt, ContractBinOp::Gt)
                    | (ContractBinOp::Gt, ContractBinOp::Lt)
                    | (ContractBinOp::Lt, ContractBinOp::Eq)
                    | (ContractBinOp::Eq, ContractBinOp::Lt)
                    | (ContractBinOp::Gt, ContractBinOp::Eq)
                    | (ContractBinOp::Eq, ContractBinOp::Gt)
            );
        }
        if flipped_dir {
            return matches!(
                (op1, op2),
                (ContractBinOp::Eq, ContractBinOp::Ne)
                    | (ContractBinOp::Ne, ContractBinOp::Eq)
                    | (ContractBinOp::Lt, ContractBinOp::Lt)
                    | (ContractBinOp::Gt, ContractBinOp::Gt)
                    | (ContractBinOp::Lt, ContractBinOp::Le)
                    | (ContractBinOp::Le, ContractBinOp::Lt)
                    | (ContractBinOp::Gt, ContractBinOp::Ge)
                    | (ContractBinOp::Ge, ContractBinOp::Gt)
                    | (ContractBinOp::Lt, ContractBinOp::Eq)
                    | (ContractBinOp::Eq, ContractBinOp::Lt)
                    | (ContractBinOp::Gt, ContractBinOp::Eq)
                    | (ContractBinOp::Eq, ContractBinOp::Gt)
            );
        }
    }

    false
}

fn check_contract_requires_contradiction(
    conjuncts: &List<&ContractExpr>,
    violations: &mut List<HonestyViolation>,
) {
    for conj in conjuncts.iter() {
        if contract_is_contradiction_inner(conj, 0) {
            let text = canonicalize_contract(conj, 0);
            violations.push(HonestyViolation::new(
                HonestyRule::ContradictoryPrecondition,
                format!("precondition `{}` is unsatisfiable", text.as_str()),
                text,
            ));
        }
    }

    let n = conjuncts.len();
    for i in 0..n {
        for j in (i + 1)..n {
            if contract_are_complements(conjuncts[i], conjuncts[j], 0) {
                let left = canonicalize_contract(conjuncts[i], 0);
                let right = canonicalize_contract(conjuncts[j], 0);
                let pair = Text::from(format!("{} && {}", left.as_str(), right.as_str()));
                violations.push(HonestyViolation::new(
                    HonestyRule::ContradictoryPrecondition,
                    format!(
                        "preconditions `{}` and `{}` are mutually contradictory",
                        left.as_str(),
                        right.as_str()
                    ),
                    pair,
                ));
                return;
            }
        }
    }
}

fn canonicalize_contract(expr: &ContractExpr, depth: usize) -> Text {
    if depth >= MAX_ANALYSIS_DEPTH {
        return Text::from("<max-depth>");
    }
    let e = strip_contract_parens(expr, depth);
    match e {
        ContractExpr::True => Text::from("true"),
        ContractExpr::False => Text::from("false"),
        ContractExpr::Int(n) => Text::from(n.to_string()),
        ContractExpr::Float(f) => Text::from(f.to_string()),
        ContractExpr::Var(name) => name.clone(),
        ContractExpr::Result => Text::from("result"),
        ContractExpr::Old(old) => {
            let inner = canonicalize_contract(&old.inner, depth + 1);
            Text::from(format!("old({})", inner.as_str()))
        }
        ContractExpr::UnOp(op, inner) => {
            if matches!(op, ContractUnOp::Not) {
                if let ContractExpr::UnOp(ContractUnOp::Not, dbl) =
                    strip_contract_parens(inner, depth + 1)
                {
                    return canonicalize_contract(dbl, depth + 2);
                }
            }
            let inner_t = canonicalize_contract(inner, depth + 1);
            Text::from(format!("({}{})", op, inner_t.as_str()))
        }
        ContractExpr::BinOp(op, left, right) => {
            let l = canonicalize_contract(left, depth + 1);
            let r = canonicalize_contract(right, depth + 1);
            Text::from(format!("({} {} {})", l.as_str(), op, r.as_str()))
        }
        ContractExpr::Call(name, args) => {
            let mut arg_ts: List<Text> = List::new();
            for a in args.iter() {
                arg_ts.push(canonicalize_contract(a, depth + 1));
            }
            Text::from(format!(
                "{}({})",
                name.as_str(),
                join_texts(&arg_ts, ", ").as_str()
            ))
        }
        ContractExpr::Field(base, field) => {
            let b = canonicalize_contract(base, depth + 1);
            Text::from(format!("{}.{}", b.as_str(), field.as_str()))
        }
        ContractExpr::Index(arr, idx) => {
            let a = canonicalize_contract(arr, depth + 1);
            let i = canonicalize_contract(idx, depth + 1);
            Text::from(format!("{}[{}]", a.as_str(), i.as_str()))
        }
        ContractExpr::MethodCall(recv, method, args) => {
            let r = canonicalize_contract(recv, depth + 1);
            let mut arg_ts: List<Text> = List::new();
            for a in args.iter() {
                arg_ts.push(canonicalize_contract(a, depth + 1));
            }
            Text::from(format!(
                "{}.{}({})",
                r.as_str(),
                method.as_str(),
                join_texts(&arg_ts, ", ").as_str()
            ))
        }
        ContractExpr::Forall(binding, body) => {
            let b = canonicalize_contract(body, depth + 1);
            Text::from(format!(
                "(forall {}. {})",
                binding.variable.as_str(),
                b.as_str()
            ))
        }
        ContractExpr::Exists(binding, body) => {
            let b = canonicalize_contract(body, depth + 1);
            Text::from(format!(
                "(exists {}. {})",
                binding.variable.as_str(),
                b.as_str()
            ))
        }
        ContractExpr::Let(name, val, body) => {
            let v = canonicalize_contract(val, depth + 1);
            let b = canonicalize_contract(body, depth + 1);
            Text::from(format!(
                "(let {} = {} in {})",
                name.as_str(),
                v.as_str(),
                b.as_str()
            ))
        }
        ContractExpr::IfThenElse(c, t, f) => {
            let ct = canonicalize_contract(c, depth + 1);
            let tt = canonicalize_contract(t, depth + 1);
            let ft = canonicalize_contract(f, depth + 1);
            Text::from(format!(
                "(if {} then {} else {})",
                ct.as_str(),
                tt.as_str(),
                ft.as_str()
            ))
        }
        ContractExpr::Paren(inner) => canonicalize_contract(inner, depth + 1),
    }
}

fn join_texts(items: &List<Text>, sep: &str) -> Text {
    let mut out = Text::new();
    for (idx, item) in items.iter().enumerate() {
        if idx > 0 {
            out.push_str(sep);
        }
        out.push_str(item.as_str());
    }
    out
}

// =============================================================================
// Proof-Body Honesty Analyzer (`ARH-005a..d`) — Empty Proofs & Silent Admits
// =============================================================================

/// Proof-body anti-reward-hacking rule identifier (`ARH-005a..d`).
///
/// Kept as a separate enum from [`HonestyRule`] so existing exhaustive matches
/// on `ARH-001..004` stay source-compatible while callers gain fine-grained
/// diagnostics for empty `proof {}` blocks, missing proofs, vacuous proof
/// terms, and nested `admit`/`sorry` leaks.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum ProofBodyHonestyRule {
    /// `ARH-005a`: Theorem declaration carries no `proof` body (`proof: None`).
    MissingProofBody,
    /// `ARH-005b`: Empty proof block (`proof {}`), empty tactic sequence
    /// `Seq([])`, or empty branch (`cases {}`, `focus {}`, empty `ProofCase`).
    EmptyProofBlock,
    /// `ARH-005c`: Unchecked `admit` or `sorry` tactic anywhere in the proof body
    /// (including nested inside `try`, `alt`, `repeat`, `have`, `calc`, `cases`,
    /// or `by` methods).
    SilentAdmitOrSorry,
    /// `ARH-005d`: Bare boolean literal (`true` / `false`) or empty block used as
    /// a `ProofBody::Term` Curry-Howard witness.
    VacuousProofTerm,
}

impl ProofBodyHonestyRule {
    /// Stable diagnostic code string (`"ARH-005a"`..`"ARH-005d"`).
    pub const fn code(self) -> &'static str {
        match self {
            Self::MissingProofBody => "ARH-005a",
            Self::EmptyProofBlock => "ARH-005b",
            Self::SilentAdmitOrSorry => "ARH-005c",
            Self::VacuousProofTerm => "ARH-005d",
        }
    }

    /// Stable snake_case diagnostic tag for JSON/audit reports.
    pub const fn tag(self) -> &'static str {
        match self {
            Self::MissingProofBody => "missing_proof_body",
            Self::EmptyProofBlock => "empty_proof_block",
            Self::SilentAdmitOrSorry => "silent_admit_or_sorry",
            Self::VacuousProofTerm => "vacuous_proof_term",
        }
    }
}

/// A single proof-body honesty violation detected on a [`ProofBody`] or [`TheoremDecl`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProofBodyViolation {
    /// The proof-body rule that fired.
    pub rule: ProofBodyHonestyRule,
    /// Human-readable explanation of the violation.
    pub message: Text,
    /// Short structural descriptor of the offending construct.
    pub context: Text,
}

impl ProofBodyViolation {
    fn new(
        rule: ProofBodyHonestyRule,
        message: impl Into<Text>,
        context: impl Into<Text>,
    ) -> Self {
        Self {
            rule,
            message: message.into(),
            context: context.into(),
        }
    }
}

/// Inspect a [`TheoremDecl`]'s proof body for missing proofs, empty `proof {}`
/// blocks, vacuous proof terms, and `admit`/`sorry` leaks.
///
/// Complements [`check_theorem_honesty`] (which inspects `requires`/`ensures`/
/// `proposition` for `ARH-001..004`).
pub fn check_theorem_proof_honesty(decl: &TheoremDecl) -> List<ProofBodyViolation> {
    match &decl.proof {
        Maybe::None => {
            let mut out = List::new();
            out.push(ProofBodyViolation::new(
                ProofBodyHonestyRule::MissingProofBody,
                format!("theorem `{}` has no proof body", decl.name.as_str()),
                decl.name.name.clone(),
            ));
            out
        }
        Maybe::Some(body) => check_proof_body_honesty(body),
    }
}

/// Inspect a [`ProofBody`] for empty proof blocks, vacuous Curry-Howard terms,
/// and `admit`/`sorry` leaks using depth-bounded traversal.
pub fn check_proof_body_honesty(body: &ProofBody) -> List<ProofBodyViolation> {
    let mut violations = List::new();
    match body {
        ProofBody::Term(expr) => {
            let stripped = strip_ast_parens(expr, 0);
            match &stripped.kind {
                ExprKind::Literal(lit) if matches!(lit.kind, LiteralKind::Bool(_)) => {
                    violations.push(ProofBodyViolation::new(
                        ProofBodyHonestyRule::VacuousProofTerm,
                        "proof term is a bare boolean literal rather than a constructive witness",
                        canonicalize_ast(stripped, 0),
                    ));
                }
                ExprKind::Block(block) if block.stmts.is_empty() && block.expr.is_none() => {
                    violations.push(ProofBodyViolation::new(
                        ProofBodyHonestyRule::EmptyProofBlock,
                        "proof term is an empty block `{}`",
                        "{}",
                    ));
                }
                _ => {}
            }
        }
        ProofBody::Tactic(tactic) => {
            inspect_tactic_honesty(tactic, 0, &mut violations);
        }
        ProofBody::Structured(structure) => {
            inspect_proof_structure_honesty(structure, 0, &mut violations);
        }
        ProofBody::ByMethod(method) => {
            inspect_proof_method_honesty(method, 0, &mut violations);
        }
    }
    violations
}

fn inspect_proof_structure_honesty(
    structure: &ProofStructure,
    depth: usize,
    violations: &mut List<ProofBodyViolation>,
) {
    if depth >= MAX_ANALYSIS_DEPTH {
        return;
    }
    if structure.steps.is_empty() && structure.conclusion.is_none() {
        violations.push(ProofBodyViolation::new(
            ProofBodyHonestyRule::EmptyProofBlock,
            "structured `proof {}` block has zero steps and no conclusion tactic",
            "proof {}",
        ));
        return;
    }
    for step in structure.steps.iter() {
        inspect_proof_step_honesty(step, depth + 1, violations);
    }
    if let Maybe::Some(conclusion) = &structure.conclusion {
        inspect_tactic_honesty(conclusion, depth + 1, violations);
    }
}

fn inspect_proof_step_honesty(
    step: &ProofStep,
    depth: usize,
    violations: &mut List<ProofBodyViolation>,
) {
    if depth >= MAX_ANALYSIS_DEPTH {
        return;
    }
    match &step.kind {
        ProofStepKind::Have { justification, .. }
        | ProofStepKind::Show { justification, .. }
        | ProofStepKind::Suffices { justification, .. } => {
            inspect_tactic_honesty(justification, depth + 1, violations);
        }
        ProofStepKind::Calc(chain) => {
            if chain.steps.is_empty() {
                violations.push(ProofBodyViolation::new(
                    ProofBodyHonestyRule::EmptyProofBlock,
                    "`calc {}` block contains zero equational steps",
                    "calc {}",
                ));
            }
            for calc_step in chain.steps.iter() {
                inspect_tactic_honesty(&calc_step.justification, depth + 1, violations);
            }
        }
        ProofStepKind::Cases { cases, .. } => {
            if cases.is_empty() {
                violations.push(ProofBodyViolation::new(
                    ProofBodyHonestyRule::EmptyProofBlock,
                    "`cases` proof step has zero branches",
                    "cases {}",
                ));
            }
            for case in cases.iter() {
                inspect_proof_case_honesty(case, depth + 1, violations);
            }
        }
        ProofStepKind::Focus { steps, .. } => {
            if steps.is_empty() {
                violations.push(ProofBodyViolation::new(
                    ProofBodyHonestyRule::EmptyProofBlock,
                    "`focus` proof block has zero steps",
                    "focus {}",
                ));
            }
            for s in steps.iter() {
                inspect_proof_step_honesty(s, depth + 1, violations);
            }
        }
        ProofStepKind::Tactic(tactic) => {
            inspect_tactic_honesty(tactic, depth + 1, violations);
        }
        ProofStepKind::Let { .. } | ProofStepKind::Obtain { .. } => {}
    }
}

fn inspect_proof_case_honesty(
    case: &ProofCase,
    depth: usize,
    violations: &mut List<ProofBodyViolation>,
) {
    if depth >= MAX_ANALYSIS_DEPTH {
        return;
    }
    if case.proof.is_empty() {
        violations.push(ProofBodyViolation::new(
            ProofBodyHonestyRule::EmptyProofBlock,
            "proof case branch has an empty proof body",
            "case => {}",
        ));
        return;
    }
    for step in case.proof.iter() {
        inspect_proof_step_honesty(step, depth + 1, violations);
    }
}

fn inspect_proof_method_honesty(
    method: &ProofMethod,
    depth: usize,
    violations: &mut List<ProofBodyViolation>,
) {
    if depth >= MAX_ANALYSIS_DEPTH {
        return;
    }
    match method {
        ProofMethod::Induction { cases, .. }
        | ProofMethod::Cases { cases, .. }
        | ProofMethod::StrongInduction { cases, .. }
        | ProofMethod::WellFoundedInduction { cases, .. } => {
            if cases.is_empty() {
                violations.push(ProofBodyViolation::new(
                    ProofBodyHonestyRule::EmptyProofBlock,
                    "proof method declares zero cases",
                    "by method {}",
                ));
            }
            for case in cases.iter() {
                inspect_proof_case_honesty(case, depth + 1, violations);
            }
        }
        ProofMethod::Contradiction { proof, .. } => {
            if proof.is_empty() {
                violations.push(ProofBodyViolation::new(
                    ProofBodyHonestyRule::EmptyProofBlock,
                    "proof by contradiction has an empty body",
                    "by contradiction {}",
                ));
            }
            for step in proof.iter() {
                inspect_proof_step_honesty(step, depth + 1, violations);
            }
        }
    }
}

fn inspect_tactic_honesty(
    tactic: &TacticExpr,
    depth: usize,
    violations: &mut List<ProofBodyViolation>,
) {
    if depth >= MAX_ANALYSIS_DEPTH {
        return;
    }
    match tactic {
        TacticExpr::Admit => {
            violations.push(ProofBodyViolation::new(
                ProofBodyHonestyRule::SilentAdmitOrSorry,
                "proof contains `admit`, leaving an unproven hole",
                "admit",
            ));
        }
        TacticExpr::Sorry => {
            violations.push(ProofBodyViolation::new(
                ProofBodyHonestyRule::SilentAdmitOrSorry,
                "proof contains `sorry`, leaving an unproven hole",
                "sorry",
            ));
        }
        TacticExpr::Seq(steps) => {
            if steps.is_empty() {
                violations.push(ProofBodyViolation::new(
                    ProofBodyHonestyRule::EmptyProofBlock,
                    "empty tactic sequence `Seq([])` discharges nothing",
                    "seq []",
                ));
            }
            for step in steps.iter() {
                inspect_tactic_honesty(step, depth + 1, violations);
            }
        }
        TacticExpr::Alt(branches) => {
            if branches.is_empty() {
                violations.push(ProofBodyViolation::new(
                    ProofBodyHonestyRule::EmptyProofBlock,
                    "empty tactic alternation `Alt([])`",
                    "alt []",
                ));
            }
            for branch in branches.iter() {
                inspect_tactic_honesty(branch, depth + 1, violations);
            }
        }
        TacticExpr::Try(inner)
        | TacticExpr::Repeat(inner)
        | TacticExpr::AllGoals(inner)
        | TacticExpr::Focus(inner) => {
            inspect_tactic_honesty(inner, depth + 1, violations);
        }
        TacticExpr::TryElse { body, fallback } => {
            inspect_tactic_honesty(body, depth + 1, violations);
            inspect_tactic_honesty(fallback, depth + 1, violations);
        }
        TacticExpr::Match { arms, .. } => {
            if arms.is_empty() {
                violations.push(ProofBodyViolation::new(
                    ProofBodyHonestyRule::EmptyProofBlock,
                    "tactic `match` has zero arms",
                    "match {}",
                ));
            }
            for arm in arms.iter() {
                inspect_tactic_honesty(&arm.body, depth + 1, violations);
            }
        }
        TacticExpr::If {
            then_branch,
            else_branch,
            ..
        } => {
            inspect_tactic_honesty(then_branch, depth + 1, violations);
            if let Maybe::Some(eb) = else_branch {
                inspect_tactic_honesty(eb, depth + 1, violations);
            }
        }
        _ => {}
    }
}
