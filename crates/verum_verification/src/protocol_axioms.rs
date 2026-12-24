//! Protocol Axiom Obligation Verification (`T0989` / T1-R Model-Theoretic Discharge).
//!
//! When an `implement P for T { ... }` block claims that concrete type `T`
//! models protocol `P`, every `axiom` declared inside `P` becomes a concrete
//! proof obligation for `T` — never a passive comment:
//!
//! 1. **Name resolution**: every explicit `proof <name> by <tactic>;` clause in
//!    the `implement` block MUST match a declared `axiom` of `P`. A misspelled
//!    or non-existent axiom name surfaces as [`ProtocolAxiomStatus::UnknownProofClause`].
//! 2. **Concrete instantiation**: `Self`, `Self.<op>`, unqualified protocol
//!    method/const references, and method-call receivers are substituted and
//!    inlined against the `implement` block's concrete definitions (with
//!    bounded depth and record field beta-reduction / structural equality
//!    expansion) so algebraic laws become concrete SMT/tactic goals.
//! 3. **Fail-closed discharge**:
//!    - Explicit `proof <name> by <tactic>;` clauses run through
//!      [`TacticEvaluator`] with `allow_admits` fail-closed (`false` by default)
//!      and MUST close every subgoal (`state.is_complete()`).
//!    - Axioms without an explicit `proof` clause are discharged automatically
//!      via Z3 (`auto`). A false axiom (`ensures false`) or a law-violating
//!      implementation (e.g., `Monoid` with `empty() -> Sum { v: 1 }`) is
//!      **refuted** with a counterexample rather than silently accepted.

use std::time::Duration;

use serde::{Deserialize, Serialize};
use verum_ast::decl::{
    FunctionBody, FunctionDecl, FunctionParamKind, ImplDecl, ImplItemKind, ImplKind, ItemKind,
    ProtocolItemKind, TacticExpr, TypeDecl, TypeDeclBody,
};
use verum_ast::expr::{BinOp, Expr, ExprKind, FieldInit, UnOp};
use verum_ast::pattern::PatternKind;
use verum_ast::span::Span;
use verum_ast::stmt::StmtKind;
use verum_ast::ty::{Path, PathSegment, Type, TypeKind};
use verum_ast::Module;
use verum_common::{Heap, List, Map, Maybe, Set, Text};

use crate::tactic_evaluation::{TacticConfig, TacticEvaluator};

/// Depth bound for expression substitution, inlining, and record reduction.
const MAX_EXPAND_DEPTH: usize = 64;

/// Verification outcome for a single protocol axiom obligation or proof clause.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ProtocolAxiomStatus {
    /// Obligation was proved by the named tactic (`"auto"`, `"ring"`, etc.).
    Discharged {
        /// Tactic summary that discharged the obligation.
        tactic: Text,
    },
    /// Obligation could not be discharged or was refuted by SMT counterexample.
    Refuted {
        /// Human-readable reason / counterexample summary.
        reason: Text,
    },
    /// Explicit `proof` clause used `admit` or `sorry` while `allow_admits = false`.
    DisallowedAdmit {
        /// Offending tactic description.
        tactic: Text,
    },
    /// `proof <name> by ...;` inside `implement P for T` names no axiom of `P`.
    UnknownProofClause,
}

impl ProtocolAxiomStatus {
    /// True iff this status represents a successfully discharged obligation.
    pub fn is_discharged(&self) -> bool {
        matches!(self, Self::Discharged { .. })
    }
}

/// Outcome record for one protocol axiom or proof clause on an `implement` block.
#[derive(Debug, Clone)]
pub struct ProtocolAxiomOutcome {
    /// Location of the supplied proof, otherwise of the declared axiom.
    pub origin_span: Span,
    /// Name of the protocol whose law is checked.
    pub protocol_name: Text,
    /// Short name of the implementing concrete type.
    pub for_type_name: Text,
    /// Name of the axiom (or the unknown name in a dangling `proof` clause).
    pub axiom_name: Text,
    /// Discharge/refutation status.
    pub status: ProtocolAxiomStatus,
    /// Concrete instantiated proposition handed to the prover (when applicable).
    pub instantiated_proposition: Maybe<Expr>,
}

/// Aggregate report across all `implement P for T` blocks in a module.
#[derive(Debug, Clone, Default)]
pub struct ProtocolAxiomReport {
    /// Per-obligation / per-dangling-clause outcomes in source order.
    pub outcomes: List<ProtocolAxiomOutcome>,
}

impl ProtocolAxiomReport {
    /// True iff every protocol axiom obligation was discharged and zero unknown
    /// proof clauses were found.
    pub fn is_fully_verified(&self) -> bool {
        self.outcomes.iter().all(|o| o.status.is_discharged())
    }

    /// Number of discharged obligations.
    pub fn discharged_count(&self) -> usize {
        self.outcomes
            .iter()
            .filter(|o| o.status.is_discharged())
            .count()
    }

    /// Number of failed obligations (refuted, disallowed admits, unknown proof clauses).
    pub fn failed_count(&self) -> usize {
        self.outcomes
            .iter()
            .filter(|o| !o.status.is_discharged())
            .count()
    }
}

/// Concrete inlineable method definition extracted from an `implement` block.
#[derive(Debug, Clone)]
struct ConcreteMethod {
    params: List<Text>,
    body: Expr,
}

/// Concrete items collected from an `implement P for T` block.
#[derive(Debug, Clone, Default)]
struct ConcreteImplEnv {
    for_type_name: Text,
    methods: Map<Text, ConcreteMethod>,
    consts: Map<Text, Expr>,
}

/// Verify all protocol axiom obligations across every `implement P for T`
/// block in `module` whose protocol `P` is declared in `module`.
///
/// Uses fail-closed `allow_admits` policy (callers should pass `false` in
/// production verification).
pub fn verify_module_protocol_axioms(
    module: &Module,
    timeout_ms: u32,
    allow_admits: bool,
) -> ProtocolAxiomReport {
    let mut protocols: Map<Text, &TypeDecl> = Map::new();
    let mut records: Map<Text, List<Text>> = Map::new();

    collect_module_type_decls(module, &mut protocols, &mut records);

    let mut report = ProtocolAxiomReport::default();
    collect_and_verify_impls(
        &module.items,
        &protocols,
        &records,
        timeout_ms,
        allow_admits,
        &mut report,
        0,
    );
    report
}

/// Verify all protocol axiom obligations for a single `(impl_decl, protocol_decl)` pair.
pub fn verify_impl_protocol_axioms(
    impl_decl: &ImplDecl,
    protocol_decl: &TypeDecl,
    records: &Map<Text, List<Text>>,
    timeout_ms: u32,
    allow_admits: bool,
) -> ProtocolAxiomReport {
    let mut report = ProtocolAxiomReport::default();
    verify_single_impl(
        impl_decl,
        protocol_decl,
        records,
        timeout_ms,
        allow_admits,
        &mut report,
    );
    report
}

/// Provide identical record layouts to standalone and pipeline proof checks.
/// Collect once per module, even when many implementations share a protocol.
pub fn protocol_record_fields(module: &Module) -> Map<Text, List<Text>> {
    let mut records = Map::new();
    collect_module_type_decls(module, &mut Map::new(), &mut records);
    records
}

fn collect_module_type_decls<'a>(
    module: &'a Module,
    protocols: &mut Map<Text, &'a TypeDecl>,
    records: &mut Map<Text, List<Text>>,
) {
    collect_items_type_decls(&module.items, protocols, records, 0);
}

fn collect_items_type_decls<'a>(
    items: &'a List<verum_ast::Item>,
    protocols: &mut Map<Text, &'a TypeDecl>,
    records: &mut Map<Text, List<Text>>,
    depth: usize,
) {
    if depth >= MAX_EXPAND_DEPTH {
        return;
    }
    for item in items.iter() {
        match &item.kind {
            ItemKind::Type(td) => match &td.body {
                TypeDeclBody::Protocol(_) => {
                    protocols.insert(td.name.name.clone(), td);
                }
                TypeDeclBody::Record(fields) => {
                    let mut names = List::new();
                    for f in fields.iter() {
                        names.push(f.name.name.clone());
                    }
                    records.insert(td.name.name.clone(), names);
                }
                _ => {}
            },
            ItemKind::Module(m) => {
                if let Maybe::Some(nested) = &m.items {
                    collect_items_type_decls(nested, protocols, records, depth + 1);
                }
            }
            _ => {}
        }
    }
}

fn collect_and_verify_impls(
    items: &List<verum_ast::Item>,
    protocols: &Map<Text, &TypeDecl>,
    records: &Map<Text, List<Text>>,
    timeout_ms: u32,
    allow_admits: bool,
    report: &mut ProtocolAxiomReport,
    depth: usize,
) {
    if depth >= MAX_EXPAND_DEPTH {
        return;
    }
    for item in items.iter() {
        match &item.kind {
            ItemKind::Impl(impl_decl) => {
                let ImplKind::Protocol { protocol, .. } = &impl_decl.kind else {
                    continue;
                };
                let Some(protocol_name) = last_path_segment_name(protocol) else {
                    continue;
                };
                let Some(protocol_decl) = protocols.get(&protocol_name) else {
                    continue;
                };
                verify_single_impl(
                    impl_decl,
                    protocol_decl,
                    records,
                    timeout_ms,
                    allow_admits,
                    report,
                );
            }
            ItemKind::Module(m) => {
                if let Maybe::Some(nested) = &m.items {
                    collect_and_verify_impls(
                        nested,
                        protocols,
                        records,
                        timeout_ms,
                        allow_admits,
                        report,
                        depth + 1,
                    );
                }
            }
            _ => {}
        }
    }
}

fn verify_single_impl(
    impl_decl: &ImplDecl,
    protocol_decl: &TypeDecl,
    records: &Map<Text, List<Text>>,
    timeout_ms: u32,
    allow_admits: bool,
    report: &mut ProtocolAxiomReport,
) {
    let ImplKind::Protocol { for_type, .. } = &impl_decl.kind else {
        return;
    };
    let TypeDeclBody::Protocol(protocol_body) = &protocol_decl.body else {
        return;
    };

    let protocol_name = protocol_decl.name.name.clone();
    let for_type_name = extract_type_name(for_type);
    let env = build_impl_env(&for_type_name, impl_decl);

    // Collect explicit `proof <name> by <tactic>;` clauses from the impl block.
    let mut proof_clauses: Map<Text, (&TacticExpr, Span)> = Map::new();
    let mut duplicates = Set::new();
    for item in impl_decl.items.iter() {
        if let ImplItemKind::Proof { axiom_name, tactic } = &item.kind {
            if proof_clauses.insert(axiom_name.name.clone(), (tactic, axiom_name.span)).is_some() {
                duplicates.insert(axiom_name.name.clone());
            }
        }
    }

    // Collect declared axioms of the protocol.
    let mut declared_axioms: Set<Text> = Set::new();
    for proto_item in protocol_body.items.iter() {
        let ProtocolItemKind::Axiom(axiom_decl) = &proto_item.kind else {
            continue;
        };
        let axiom_name = axiom_decl.name.name.clone();
        declared_axioms.insert(axiom_name.clone());

        let instantiated = instantiate_and_reduce(
            axiom_decl.proposition.as_ref(),
            &env,
            records,
            0,
        );

        let supplied = proof_clauses.get(&axiom_name);
        let status = match supplied {
            Some(_) if duplicates.contains(&axiom_name) => ProtocolAxiomStatus::Refuted {
                reason: "multiple proof clauses for the same axiom".into(),
            },
            Some((explicit_tactic, _)) => discharge_with_tactic(
                &instantiated,
                explicit_tactic,
                timeout_ms,
                allow_admits,
            ),
            None => discharge_with_auto(&instantiated, timeout_ms, allow_admits),
        };

        report.outcomes.push(ProtocolAxiomOutcome {
            origin_span: supplied.map_or(axiom_decl.span, |(_, span)| *span),
            protocol_name: protocol_name.clone(),
            for_type_name: for_type_name.clone(),
            axiom_name,
            status,
            instantiated_proposition: Maybe::Some(instantiated),
        });
    }

    // T0989: any `proof <name> by ...;` naming an axiom NOT declared by `protocol`
    // discharges nothing and must be reported as an explicit failure.
    for item in &impl_decl.items {
        if let ImplItemKind::Proof { axiom_name, .. } = &item.kind
            && !declared_axioms.contains(&axiom_name.name)
        {
            report.outcomes.push(ProtocolAxiomOutcome {
                origin_span: axiom_name.span,
                protocol_name: protocol_name.clone(),
                for_type_name: for_type_name.clone(),
                axiom_name: axiom_name.name.clone(),
                status: ProtocolAxiomStatus::UnknownProofClause,
                instantiated_proposition: Maybe::None,
            });
        }
    }
}

fn discharge_with_tactic(
    proposition: &Expr,
    tactic: &TacticExpr,
    timeout_ms: u32,
    allow_admits: bool,
) -> ProtocolAxiomStatus {
    if !allow_admits && tactic.contains_unsafe() {
        return ProtocolAxiomStatus::DisallowedAdmit {
            tactic: tactic_label(tactic),
        };
    }

    let mut cfg = TacticConfig::default();
    cfg.allow_admits = allow_admits;
    cfg.smt_timeout = Duration::from_millis(u64::from(timeout_ms));

    let mut evaluator = TacticEvaluator::with_goal(proposition.clone());
    evaluator.set_config(cfg);

    match evaluator.apply_tactic(tactic) {
        Ok(()) => {
            if evaluator.state().is_complete() {
                ProtocolAxiomStatus::Discharged {
                    tactic: tactic_label(tactic),
                }
            } else {
                ProtocolAxiomStatus::Refuted {
                    reason: Text::from(format!(
                        "explicit tactic `{}` left {} open goal(s)",
                        tactic_label(tactic).as_str(),
                        evaluator.state().num_goals()
                    )),
                }
            }
        }
        Err(err) => ProtocolAxiomStatus::Refuted {
            reason: Text::from(format!("{}", err)),
        },
    }
}

fn discharge_with_auto(
    proposition: &Expr,
    timeout_ms: u32,
    allow_admits: bool,
) -> ProtocolAxiomStatus {
    let auto = TacticExpr::Auto {
        with_hints: List::new(),
    };
    discharge_with_tactic(proposition, &auto, timeout_ms, allow_admits)
}

fn tactic_label(tactic: &TacticExpr) -> Text {
    match tactic {
        TacticExpr::Trivial => Text::from("trivial"),
        TacticExpr::Assumption => Text::from("assumption"),
        TacticExpr::Reflexivity => Text::from("refl"),
        TacticExpr::Ring => Text::from("ring"),
        TacticExpr::Field => Text::from("field"),
        TacticExpr::Omega => Text::from("omega"),
        TacticExpr::Simp { .. } => Text::from("simp"),
        TacticExpr::Auto { .. } => Text::from("auto"),
        TacticExpr::Blast => Text::from("blast"),
        TacticExpr::Smt { .. } => Text::from("smt"),
        TacticExpr::Admit => Text::from("admit"),
        TacticExpr::Sorry => Text::from("sorry"),
        TacticExpr::Named { name, .. } => name.name.clone(),
        _ => Text::from("tactic"),
    }
}

fn build_impl_env(for_type_name: &Text, impl_decl: &ImplDecl) -> ConcreteImplEnv {
    let mut env = ConcreteImplEnv {
        for_type_name: for_type_name.clone(),
        methods: Map::new(),
        consts: Map::new(),
    };

    for item in impl_decl.items.iter() {
        match &item.kind {
            ImplItemKind::Function(fd) => {
                if let Some(method) = extract_concrete_method(fd) {
                    env.methods.insert(fd.name.name.clone(), method);
                }
            }
            ImplItemKind::Const { name, value, .. } => {
                env.consts.insert(name.name.clone(), value.clone());
            }
            ImplItemKind::Type { .. } | ImplItemKind::Proof { .. } => {}
        }
    }

    env
}

fn extract_concrete_method(fd: &FunctionDecl) -> Option<ConcreteMethod> {
    let mut params = List::new();
    for p in fd.params.iter() {
        match &p.kind {
            FunctionParamKind::Regular { pattern, .. } => {
                if let PatternKind::Ident { name, .. } = &pattern.kind {
                    params.push(name.name.clone());
                } else {
                    return None;
                }
            }
            FunctionParamKind::SelfValue
            | FunctionParamKind::SelfValueMut
            | FunctionParamKind::SelfRef
            | FunctionParamKind::SelfRefMut
            | FunctionParamKind::SelfRefChecked
            | FunctionParamKind::SelfRefCheckedMut
            | FunctionParamKind::SelfRefUnsafe
            | FunctionParamKind::SelfRefUnsafeMut
            | FunctionParamKind::SelfOwn
            | FunctionParamKind::SelfOwnMut => {
                params.push(Text::from("self"));
            }
        }
    }

    let body_ref = match &fd.body {
        Maybe::Some(b) => b,
        Maybe::None => return None,
    };
    let expr = extract_pure_body_expr(body_ref)?;
    Some(ConcreteMethod { params, body: expr })
}

fn extract_pure_body_expr(body: &FunctionBody) -> Option<Expr> {
    match body {
        FunctionBody::Expr(e) => Some(e.clone()),
        FunctionBody::Block(block) => {
            let mut bindings: Map<Text, Expr> = Map::new();
            let mut explicit_return: Option<Expr> = None;

            for (idx, stmt) in block.stmts.iter().enumerate() {
                match &stmt.kind {
                    StmtKind::Let {
                        pattern,
                        value: Maybe::Some(val),
                        ..
                    } => {
                        let PatternKind::Ident { name, .. } = &pattern.kind else {
                            return None;
                        };
                        let resolved = substitute_vars(val, &bindings, 0);
                        bindings.insert(name.name.clone(), resolved);
                    }
                    StmtKind::Expr { expr, has_semi } => {
                        if let ExprKind::Return(Maybe::Some(ret_e)) = &expr.kind {
                            if idx + 1 == block.stmts.len() && block.expr.is_none() {
                                explicit_return = Some(substitute_vars(ret_e, &bindings, 0));
                            } else {
                                return None;
                            }
                        } else if !has_semi && idx + 1 == block.stmts.len() && block.expr.is_none()
                        {
                            explicit_return = Some(substitute_vars(expr, &bindings, 0));
                        } else {
                            return None;
                        }
                    }
                    _ => return None,
                }
            }

            if let Some(ret) = explicit_return {
                return Some(ret);
            }
            match &block.expr {
                Maybe::Some(tail) => Some(substitute_vars(tail, &bindings, 0)),
                Maybe::None => None,
            }
        }
    }
}

/// Instantiate protocol references against `env`, inline concrete impl methods,
/// beta-reduce record projections, and expand structural record equalities.
fn instantiate_and_reduce(
    expr: &Expr,
    env: &ConcreteImplEnv,
    records: &Map<Text, List<Text>>,
    depth: usize,
) -> Expr {
    if depth >= MAX_EXPAND_DEPTH {
        return expr.clone();
    }

    match &expr.kind {
        ExprKind::Paren(inner) => instantiate_and_reduce(inner, env, records, depth + 1),

        ExprKind::Path(path) => {
            if let Some(const_val) = lookup_const_path(path, env) {
                return instantiate_and_reduce(const_val, env, records, depth + 1);
            }
            expr.clone()
        }

        ExprKind::Field { expr: base, field } => {
            // Handle `Self.CONST` / `ForType.CONST`.
            if let ExprKind::Path(p) = &base.kind
                && is_self_or_type_path(p, &env.for_type_name)
                && let Some(const_val) = env.consts.get(&field.name)
            {
                return instantiate_and_reduce(const_val, env, records, depth + 1);
            }

            let reduced_base = instantiate_and_reduce(base, env, records, depth + 1);
            // Beta-reduce record field projection: `(Type { f: val, ... }).f -> val`.
            if let ExprKind::Record {
                fields,
                base: Maybe::None,
                ..
            } = &reduced_base.kind
            {
                if let Some(val) = lookup_record_field(fields, field.as_str()) {
                    return instantiate_and_reduce(&val, env, records, depth + 1);
                }
            }
            Expr::new(
                ExprKind::Field {
                    expr: Heap::new(reduced_base),
                    field: field.clone(),
                },
                expr.span,
            )
        }

        ExprKind::Call {
            func,
            type_args,
            args,
        } => {
            let mut reduced_args = List::new();
            for a in args.iter() {
                reduced_args.push(instantiate_and_reduce(a, env, records, depth + 1));
            }
            if let Some(method_name) = resolve_call_target_method(func, env)
                && let Some(method) = env.methods.get(&method_name)
                && method.params.len() == reduced_args.len()
            {
                let mut subst = Map::new();
                for (p, a) in method.params.iter().zip(reduced_args.iter()) {
                    subst.insert(p.clone(), a.clone());
                }
                let inlined = substitute_vars(&method.body, &subst, 0);
                return instantiate_and_reduce(&inlined, env, records, depth + 1);
            }
            let reduced_func = instantiate_and_reduce(func, env, records, depth + 1);
            Expr::new(
                ExprKind::Call {
                    func: Heap::new(reduced_func),
                    type_args: type_args.clone(),
                    args: reduced_args,
                },
                expr.span,
            )
        }

        ExprKind::MethodCall {
            receiver,
            method,
            type_args,
            args,
        } => {
            // Check associated function syntax `Self.op(...)` / `ForType.op(...)`
            // parsed as MethodCall on `Path(Self)` / `Path(ForType)`.
            let mut reduced_args = List::new();
            for a in args.iter() {
                reduced_args.push(instantiate_and_reduce(a, env, records, depth + 1));
            }

            if let ExprKind::Path(p) = &receiver.kind
                && is_self_or_type_path(p, &env.for_type_name)
                && let Some(m) = env.methods.get(&method.name)
                && m.params.len() == reduced_args.len()
            {
                let mut subst = Map::new();
                for (param, arg) in m.params.iter().zip(reduced_args.iter()) {
                    subst.insert(param.clone(), arg.clone());
                }
                let inlined = substitute_vars(&m.body, &subst, 0);
                return instantiate_and_reduce(&inlined, env, records, depth + 1);
            }

            let reduced_recv = instantiate_and_reduce(receiver, env, records, depth + 1);
            if let Some(m) = env.methods.get(&method.name)
                && !m.params.is_empty()
                && m.params[0].as_str() == "self"
                && m.params.len() == reduced_args.len() + 1
            {
                let mut subst = Map::new();
                subst.insert(Text::from("self"), reduced_recv);
                for (param, arg) in m.params.iter().skip(1).zip(reduced_args.iter()) {
                    subst.insert(param.clone(), arg.clone());
                }
                let inlined = substitute_vars(&m.body, &subst, 0);
                return instantiate_and_reduce(&inlined, env, records, depth + 1);
            }

            Expr::new(
                ExprKind::MethodCall {
                    receiver: Heap::new(reduced_recv),
                    method: method.clone(),
                    type_args: type_args.clone(),
                    args: reduced_args,
                },
                expr.span,
            )
        }

        ExprKind::Record { path, fields, base } => {
            let mut new_fields = List::new();
            for f in fields.iter() {
                let new_val = match &f.value {
                    Maybe::Some(v) => {
                        Maybe::Some(instantiate_and_reduce(v, env, records, depth + 1))
                    }
                    Maybe::None => Maybe::None,
                };
                new_fields.push(FieldInit {
                    attributes: f.attributes.clone(),
                    name: f.name.clone(),
                    value: new_val,
                    span: f.span,
                });
            }
            let new_base = match base {
                Maybe::Some(b) => {
                    Maybe::Some(Heap::new(instantiate_and_reduce(b, env, records, depth + 1)))
                }
                Maybe::None => Maybe::None,
            };
            Expr::new(
                ExprKind::Record {
                    path: path.clone(),
                    fields: new_fields,
                    base: new_base,
                },
                expr.span,
            )
        }

        ExprKind::Binary { op, left, right } => {
            let rl = instantiate_and_reduce(left, env, records, depth + 1);
            let rr = instantiate_and_reduce(right, env, records, depth + 1);

            if matches!(op, BinOp::Eq | BinOp::Ne)
                && let Some(expanded) = expand_record_equality(*op, &rl, &rr, records, expr.span)
            {
                return instantiate_and_reduce(&expanded, env, records, depth + 1);
            }

            Expr::new(
                ExprKind::Binary {
                    op: *op,
                    left: Heap::new(rl),
                    right: Heap::new(rr),
                },
                expr.span,
            )
        }

        ExprKind::Unary { op, expr: inner } => {
            let ri = instantiate_and_reduce(inner, env, records, depth + 1);
            Expr::new(
                ExprKind::Unary {
                    op: *op,
                    expr: Heap::new(ri),
                },
                expr.span,
            )
        }

        ExprKind::Forall { bindings, body } => {
            let rb = instantiate_and_reduce(body, env, records, depth + 1);
            Expr::new(
                ExprKind::Forall {
                    bindings: bindings.clone(),
                    body: Heap::new(rb),
                },
                expr.span,
            )
        }

        ExprKind::Exists { bindings, body } => {
            let rb = instantiate_and_reduce(body, env, records, depth + 1);
            Expr::new(
                ExprKind::Exists {
                    bindings: bindings.clone(),
                    body: Heap::new(rb),
                },
                expr.span,
            )
        }

        _ => expr.clone(),
    }
}

/// Expand structural equality/inequality involving a record literal
/// `Type { f1: e1, ... } == rhs` into field-wise equalities `(e1 == rhs.f1) && ...`.
fn expand_record_equality(
    op: BinOp,
    lhs: &Expr,
    rhs: &Expr,
    records: &Map<Text, List<Text>>,
    span: Span,
) -> Option<Expr> {
    let field_eqs: List<Expr> = match (&lhs.kind, &rhs.kind) {
        (
            ExprKind::Record {
                path: p1,
                fields: f1,
                base: Maybe::None,
            },
            ExprKind::Record {
                path: p2,
                fields: f2,
                base: Maybe::None,
            },
        ) => {
            let n1 = last_path_segment_name(p1)?;
            let n2 = last_path_segment_name(p2)?;
            if n1 != n2 || f1.is_empty() || f1.len() != f2.len() {
                return None;
            }
            let mut eqs = List::new();
            for field in f1.iter() {
                let v1 = field_init_expr(field);
                let v2 = lookup_record_field(f2, field.name.as_str())?;
                eqs.push(Expr::new(
                    ExprKind::Binary {
                        op: BinOp::Eq,
                        left: Heap::new(v1),
                        right: Heap::new(v2),
                    },
                    span,
                ));
            }
            eqs
        }
        (
            ExprKind::Record {
                path,
                fields,
                base: Maybe::None,
            },
            other,
        ) => expand_record_against_expr(path, fields, other, records, false, span)?,
        (
            other,
            ExprKind::Record {
                path,
                fields,
                base: Maybe::None,
            },
        ) => expand_record_against_expr(path, fields, other, records, true, span)?,
        _ => return None,
    };

    if field_eqs.is_empty() {
        return None;
    }

    let mut iter = field_eqs.into_iter();
    let first = iter.next()?;
    let conj = iter.fold(first, |acc, next| {
        Expr::new(
            ExprKind::Binary {
                op: BinOp::And,
                left: Heap::new(acc),
                right: Heap::new(next),
            },
            span,
        )
    });

    if op == BinOp::Ne {
        Some(Expr::new(
            ExprKind::Unary {
                op: UnOp::Not,
                expr: Heap::new(conj),
            },
            span,
        ))
    } else {
        Some(conj)
    }
}

fn expand_record_against_expr(
    record_path: &Path,
    fields: &List<FieldInit>,
    other_kind: &ExprKind,
    records: &Map<Text, List<Text>>,
    other_on_left: bool,
    span: Span,
) -> Option<List<Expr>> {
    let type_name = last_path_segment_name(record_path)?;
    // Require a known single-constructor record declaration (or non-empty field list).
    if let Some(declared) = records.get(&type_name)
        && declared.len() != fields.len()
    {
        return None;
    }
    if fields.is_empty() {
        return None;
    }
    // Only project fields off a path or field-projection receiver.
    let other_expr = match other_kind {
        ExprKind::Path(_) | ExprKind::Field { .. } => Expr::new(other_kind.clone(), span),
        _ => return None,
    };

    let mut eqs = List::new();
    for field in fields.iter() {
        let lit_val = field_init_expr(field);
        let projected = Expr::new(
            ExprKind::Field {
                expr: Heap::new(other_expr.clone()),
                field: field.name.clone(),
            },
            span,
        );
        let (l, r) = if other_on_left {
            (projected, lit_val)
        } else {
            (lit_val, projected)
        };
        eqs.push(Expr::new(
            ExprKind::Binary {
                op: BinOp::Eq,
                left: Heap::new(l),
                right: Heap::new(r),
            },
            span,
        ));
    }
    Some(eqs)
}

fn field_init_expr(field: &FieldInit) -> Expr {
    match &field.value {
        Maybe::Some(v) => v.clone(),
        Maybe::None => Expr::path(Path::single(field.name.clone())),
    }
}

fn lookup_record_field(fields: &List<FieldInit>, name: &str) -> Option<Expr> {
    for f in fields.iter() {
        if f.name.as_str() == name {
            return Some(field_init_expr(f));
        }
    }
    None
}

fn substitute_vars(expr: &Expr, bindings: &Map<Text, Expr>, depth: usize) -> Expr {
    if depth >= MAX_EXPAND_DEPTH || bindings.is_empty() {
        return expr.clone();
    }
    match &expr.kind {
        ExprKind::Path(path) => {
            if path.segments.len() == 1 {
                match &path.segments[0] {
                    PathSegment::Name(id) => {
                        if let Some(rep) = bindings.get(&id.name) {
                            return rep.clone();
                        }
                    }
                    PathSegment::SelfValue => {
                        if let Some(rep) = bindings.get(&Text::from("self")) {
                            return rep.clone();
                        }
                    }
                    _ => {}
                }
            }
            expr.clone()
        }
        ExprKind::Paren(inner) => Expr::new(
            ExprKind::Paren(Heap::new(substitute_vars(inner, bindings, depth + 1))),
            expr.span,
        ),
        ExprKind::Binary { op, left, right } => Expr::new(
            ExprKind::Binary {
                op: *op,
                left: Heap::new(substitute_vars(left, bindings, depth + 1)),
                right: Heap::new(substitute_vars(right, bindings, depth + 1)),
            },
            expr.span,
        ),
        ExprKind::Unary { op, expr: inner } => Expr::new(
            ExprKind::Unary {
                op: *op,
                expr: Heap::new(substitute_vars(inner, bindings, depth + 1)),
            },
            expr.span,
        ),
        ExprKind::Field { expr: base, field } => Expr::new(
            ExprKind::Field {
                expr: Heap::new(substitute_vars(base, bindings, depth + 1)),
                field: field.clone(),
            },
            expr.span,
        ),
        ExprKind::Call {
            func,
            type_args,
            args,
        } => {
            let new_func = substitute_vars(func, bindings, depth + 1);
            let mut new_args = List::new();
            for a in args.iter() {
                new_args.push(substitute_vars(a, bindings, depth + 1));
            }
            Expr::new(
                ExprKind::Call {
                    func: Heap::new(new_func),
                    type_args: type_args.clone(),
                    args: new_args,
                },
                expr.span,
            )
        }
        ExprKind::MethodCall {
            receiver,
            method,
            type_args,
            args,
        } => {
            let new_recv = substitute_vars(receiver, bindings, depth + 1);
            let mut new_args = List::new();
            for a in args.iter() {
                new_args.push(substitute_vars(a, bindings, depth + 1));
            }
            Expr::new(
                ExprKind::MethodCall {
                    receiver: Heap::new(new_recv),
                    method: method.clone(),
                    type_args: type_args.clone(),
                    args: new_args,
                },
                expr.span,
            )
        }
        ExprKind::Record { path, fields, base } => {
            let mut new_fields = List::new();
            for f in fields.iter() {
                let new_val = match &f.value {
                    Maybe::Some(v) => Maybe::Some(substitute_vars(v, bindings, depth + 1)),
                    Maybe::None => {
                        if let Some(rep) = bindings.get(&f.name.name) {
                            Maybe::Some(rep.clone())
                        } else {
                            Maybe::None
                        }
                    }
                };
                new_fields.push(FieldInit {
                    attributes: f.attributes.clone(),
                    name: f.name.clone(),
                    value: new_val,
                    span: f.span,
                });
            }
            let new_base = match base {
                Maybe::Some(b) => {
                    Maybe::Some(Heap::new(substitute_vars(b, bindings, depth + 1)))
                }
                Maybe::None => Maybe::None,
            };
            Expr::new(
                ExprKind::Record {
                    path: path.clone(),
                    fields: new_fields,
                    base: new_base,
                },
                expr.span,
            )
        }
        _ => expr.clone(),
    }
}

fn lookup_const_path<'a>(path: &Path, env: &'a ConcreteImplEnv) -> Option<&'a Expr> {
    if path.segments.len() == 1
        && let PathSegment::Name(id) = &path.segments[0]
    {
        return env.consts.get(&id.name);
    }
    if path.segments.len() == 2
        && is_self_or_type_segment(&path.segments[0], &env.for_type_name)
        && let PathSegment::Name(id) = &path.segments[1]
    {
        return env.consts.get(&id.name);
    }
    None
}

fn resolve_call_target_method(func: &Expr, env: &ConcreteImplEnv) -> Option<Text> {
    match &func.kind {
        ExprKind::Path(path) => {
            if path.segments.len() == 1
                && let PathSegment::Name(id) = &path.segments[0]
                && env.methods.contains_key(&id.name)
            {
                return Some(id.name.clone());
            }
            if path.segments.len() == 2
                && is_self_or_type_segment(&path.segments[0], &env.for_type_name)
                && let PathSegment::Name(id) = &path.segments[1]
                && env.methods.contains_key(&id.name)
            {
                return Some(id.name.clone());
            }
            None
        }
        ExprKind::Field { expr: base, field } => {
            if let ExprKind::Path(p) = &base.kind
                && is_self_or_type_path(p, &env.for_type_name)
                && env.methods.contains_key(&field.name)
            {
                return Some(field.name.clone());
            }
            None
        }
        _ => None,
    }
}

fn is_self_or_type_path(path: &Path, for_type_name: &Text) -> bool {
    path.segments.len() == 1 && is_self_or_type_segment(&path.segments[0], for_type_name)
}

fn is_self_or_type_segment(seg: &PathSegment, for_type_name: &Text) -> bool {
    match seg {
        PathSegment::SelfValue => true,
        PathSegment::Name(id) => id.as_str() == "Self" || id.name == *for_type_name,
        _ => false,
    }
}

fn last_path_segment_name(path: &Path) -> Option<Text> {
    path.segments.last().and_then(|seg| match seg {
        PathSegment::Name(id) => Some(id.name.clone()),
        _ => None,
    })
}

fn extract_type_name(ty: &Type) -> Text {
    match &ty.kind {
        TypeKind::Path(p) => last_path_segment_name(p).unwrap_or_else(|| Text::from("Self")),
        TypeKind::Generic { base, .. } => extract_type_name(base),
        TypeKind::Int => Text::from("Int"),
        TypeKind::Float => Text::from("Float"),
        TypeKind::Bool => Text::from("Bool"),
        TypeKind::Char => Text::from("Char"),
        TypeKind::Text => Text::from("Text"),
        TypeKind::Unit => Text::from("Unit"),
        _ => Text::from("Self"),
    }
}
