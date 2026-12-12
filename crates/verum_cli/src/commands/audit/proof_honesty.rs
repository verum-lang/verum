//! Syntactic inventory, independent of proof elaboration and kernel replay.
//! An application head is evidence about the spelling of a proof only.
//! Never infer its trusted dependencies or non-vacuity from the number of steps.

use super::{AuditFormat, Manifest, Result, discover_vr_files, parse_audit_input, ui};
use serde_json::{Value, json};
use std::path::{Path, PathBuf};
use verum_ast::decl::{
    FunctionParamKind, ItemKind, ProofBody, ProofMethod, ProofStep, ProofStepKind, TacticExpr,
    TheoremDecl,
};
use verum_ast::expr::{Expr, ExprKind};
use verum_common::{List, Map, Maybe, Text};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum ProofHonestyKind {
    AxiomPlaceholder,
    TheoremNoProofBody,
    TheoremAdmitted,
    TheoremVacuous,
    TheoremTrivialTrue,
    TheoremAxiomOnly,
    TheoremSingleStep,
    TheoremSingleApplication,
    TheoremMultiStep,
}

use ProofHonestyKind::*;

impl ProofHonestyKind {
    const ALL: [Self; 9] = [
        AxiomPlaceholder,
        TheoremNoProofBody,
        TheoremAdmitted,
        TheoremVacuous,
        TheoremTrivialTrue,
        TheoremAxiomOnly,
        TheoremSingleStep,
        TheoremSingleApplication,
        TheoremMultiStep,
    ];

    fn tag(self) -> &'static str {
        match self {
            AxiomPlaceholder => "axiom-placeholder",
            TheoremNoProofBody => "theorem-no-proof-body",
            TheoremAdmitted => "theorem-admitted",
            TheoremVacuous => "theorem-vacuous",
            TheoremTrivialTrue => "theorem-trivial-true",
            TheoremAxiomOnly => "theorem-axiom-only",
            TheoremSingleStep => "theorem-single-step",
            TheoremSingleApplication => "theorem-single-application",
            TheoremMultiStep => "theorem-multi-step",
        }
    }
}

#[derive(Default)]
struct Shape<'a> {
    steps: usize,
    lets: usize,
    admitted: bool,
    application: bool,
    head: Maybe<&'a Text>,
}

fn unparenthesized(mut expr: &Expr) -> &Expr {
    while let ExprKind::Paren(inner) = &expr.kind {
        expr = inner;
    }
    expr
}

fn bare_name(expr: &Expr) -> Maybe<&Text> {
    if let ExprKind::Path(path) = &unparenthesized(expr).kind {
        return path.as_ident().map(|id| &id.name);
    }
    None
}

impl<'a> Shape<'a> {
    // Follow the application/abstraction tree. Arguments can themselves
    // be proof terms. Types, binders and value leaves add no steps.
    fn term(&mut self, expr: &'a Expr) {
        let root = unparenthesized(expr);
        match &root.kind {
            ExprKind::Call { func, .. } => {
                self.application = true;
                self.head = bare_name(func);
            }
            ExprKind::MethodCall { .. } => self.application = true,
            ExprKind::Path(_) => self.head = bare_name(root),
            _ => {}
        }
        let mut pending = List::from_iter([root]);
        let mut nodes = 0;
        while let Some(node) = pending.pop() {
            match &unparenthesized(node).kind {
                ExprKind::Call { func, args, .. } => {
                    nodes += 1;
                    pending.push(func);
                    pending.extend(args.iter());
                }
                ExprKind::MethodCall { receiver, args, .. } => {
                    nodes += 1;
                    pending.push(receiver);
                    pending.extend(args.iter());
                }
                ExprKind::Closure { body, .. } => {
                    nodes += 1;
                    pending.push(body);
                }
                ExprKind::NamedArg { value, .. } => pending.push(value),
                _ => {}
            }
        }
        self.steps += nodes.max(1);
    }

    fn tactic(&mut self, tactic: &'a TacticExpr) {
        use TacticExpr as T;
        let mut pending = List::from_iter([tactic]);
        while let Some(t) = pending.pop() {
            match t {
                T::Admit | T::Sorry => self.admitted = true,
                T::Done | T::Fail { .. } => {}
                T::Apply { lemma, .. } => {
                    // `apply` instantiates one lemma. Its arguments can
                    // include arbitrary data expressions.
                    self.steps += 1;
                    self.application = true;
                    self.head = bare_name(lemma);
                }
                T::Exact(term) => self.term(term),
                T::Try(inner) | T::Repeat(inner) | T::AllGoals(inner) | T::Focus(inner) => {
                    pending.push(inner)
                }
                T::TryElse { body, fallback } => {
                    pending.push(body);
                    pending.push(fallback);
                }
                T::Seq(items) | T::Alt(items) => pending.extend(items.iter()),
                T::Match { arms, .. } => pending.extend(arms.iter().map(|arm| arm.body.as_ref())),
                T::If {
                    then_branch,
                    else_branch,
                    ..
                } => {
                    pending.push(then_branch);
                    if let Some(other) = else_branch {
                        pending.push(other);
                    }
                }
                T::Trivial
                | T::Assumption
                | T::Reflexivity
                | T::Ring
                | T::Field
                | T::Omega
                | T::Blast
                | T::Split
                | T::Left
                | T::Right
                | T::Compute
                | T::Contradiction
                | T::Rewrite { .. }
                | T::Simp { .. }
                | T::Smt { .. }
                | T::Auto { .. }
                | T::Intro(_)
                | T::Exists(_)
                | T::CasesOn(_)
                | T::InductionOn(_)
                | T::Unfold(_)
                | T::Named { .. }
                | T::Let { .. } => self.steps += 1,
            }
        }
    }

    fn walk(body: &'a ProofBody) -> Self {
        use ProofStepKind as S;
        let mut shape = Self::default();
        let mut pending: List<&ProofStep> = List::new();
        match body {
            ProofBody::Term(term) => shape.term(term),
            ProofBody::Tactic(tactic) => shape.tactic(tactic),
            ProofBody::Structured(proof) => {
                pending.extend(proof.steps.iter());
                if let Some(tactic) = &proof.conclusion {
                    shape.tactic(tactic);
                }
            }
            ProofBody::ByMethod(method) => {
                shape.steps += 1;
                match method {
                    ProofMethod::Induction { cases, .. }
                    | ProofMethod::Cases { cases, .. }
                    | ProofMethod::StrongInduction { cases, .. }
                    | ProofMethod::WellFoundedInduction { cases, .. } => {
                        pending.extend(cases.iter().flat_map(|case| case.proof.iter()))
                    }
                    ProofMethod::Contradiction { proof, .. } => pending.extend(proof.iter()),
                }
            }
        }
        while let Some(step) = pending.pop() {
            match &step.kind {
                S::Tactic(t)
                | S::Have {
                    justification: t, ..
                }
                | S::Show {
                    justification: t, ..
                }
                | S::Suffices {
                    justification: t, ..
                } => shape.tactic(t),
                S::Let { .. } => shape.lets += 1,
                S::Obtain { .. } => shape.steps += 1,
                S::Calc(chain) => {
                    shape.steps += 1;
                    for step in &chain.steps {
                        shape.tactic(&step.justification);
                    }
                }
                S::Cases { cases, .. } => {
                    shape.steps += 1;
                    pending.extend(cases.iter().flat_map(|case| case.proof.iter()));
                }
                S::Focus { steps, .. } => pending.extend(steps.iter()),
            }
        }
        shape
    }
}

#[cfg(test)]
pub(super) fn count_tactic_applies(tactic: &TacticExpr) -> usize {
    let mut shape = Shape::default();
    shape.tactic(tactic);
    shape.steps
}

type Bindings = Map<Text, &'static str>;

fn file_bindings(module: &verum_ast::Module) -> Bindings {
    let mut names = Bindings::new();
    for name in verum_ast::decl::locally_visible_type_names(module.items.as_slice()) {
        names.insert(name.into(), "unresolved");
    }
    for item in &module.items {
        let (name, kind) = match &item.kind {
            ItemKind::Axiom(a) => (&a.name.name, "file-axiom"),
            ItemKind::Theorem(t) | ItemKind::Lemma(t) | ItemKind::Corollary(t) => {
                (&t.name.name, "file-theorem")
            }
            ItemKind::Function(f) => (&f.name.name, "file-function"),
            ItemKind::Const(c) => (&c.name.name, "unresolved"),
            ItemKind::Static(s) => (&s.name.name, "unresolved"),
            _ => continue,
        };
        let origin = if names.contains_key(name) {
            "unresolved"
        } else {
            kind
        };
        names.insert(name.clone(), origin);
    }
    names
}

fn origin(name: &Text, decl: &TheoremDecl, names: &Bindings) -> &'static str {
    use verum_ast::ty::GenericParamKind as G;
    if decl.params.iter().any(|param| matches!(
        &param.kind, FunctionParamKind::Regular { pattern, .. } if pattern.binds_name(name.as_str())
    )) || decl.generics.iter().any(|p| match &p.kind {
        G::Type { name: id, .. } | G::HigherKinded { name: id, .. } | G::Const { name: id, .. }
        | G::Meta { name: id, .. } | G::Context { name: id } | G::Level { name: id }
        | G::KindAnnotated { name: id, .. } => id.name == *name,
        G::Lifetime { .. } => false,
    }) {
        return "theorem-parameter";
    }
    names.get(name).copied().unwrap_or("unresolved")
}

pub(super) struct ProofHonestyRow {
    pub(super) name: Text,
    pub(super) kind: ProofHonestyKind,
    pub(super) apply_count: usize,
    let_count: usize,
    head: Maybe<Text>,
    origin: Maybe<&'static str>,
    parameters: usize,
    requires: usize,
    file: PathBuf,
}

fn theorem_row(decl: &TheoremDecl, names: &Bindings, file: &Path) -> ProofHonestyRow {
    let shape = decl.proof.as_ref().map(Shape::walk).unwrap_or_default();
    let total = shape.steps + shape.lets;
    let head = shape.head.filter(|_| total == 1);
    let origin = head.map(|name| origin(name, decl, names));
    let kind = if shape.admitted {
        TheoremAdmitted
    } else if !verum_verification::contract_honesty::check_theorem_honesty(decl).is_empty() {
        TheoremVacuous
    } else if decl.proof.is_none() {
        TheoremNoProofBody
    } else if total == 0 {
        TheoremTrivialTrue
    } else if total > 1 {
        TheoremMultiStep
    } else if origin == Some("file-axiom") {
        TheoremAxiomOnly
    } else if shape.application {
        TheoremSingleApplication
    } else {
        TheoremSingleStep
    };
    ProofHonestyRow {
        name: decl.name.name.clone(),
        file: file.into(),
        kind,
        apply_count: shape.steps,
        let_count: shape.lets,
        head: head.cloned(),
        origin,
        parameters: decl.params.len(),
        requires: decl.requires.len(),
    }
}

#[derive(Default)]
pub(super) struct ProofHonestyScan {
    pub(super) scanned_files: usize,
    pub(super) parsed_files: usize,
    pub(super) parse_errors: List<(PathBuf, Text)>,
    source_errors: List<Value>,
    rejected_files: usize,
    pub(super) rows: List<ProofHonestyRow>,
}

pub(super) fn scan_proof_honesty_dir(root: &Path) -> ProofHonestyScan {
    let mut files = discover_vr_files(root);
    files.sort();
    let mut scan = ProofHonestyScan {
        scanned_files: files.len(),
        ..Default::default()
    };
    for path in files {
        let file = path.strip_prefix(root).unwrap_or(&path);
        let input = match parse_audit_input(&path) {
            Ok(input) => input,
            Err(error) => {
                scan.parse_errors.push((file.into(), error));
                continue;
            }
        };
        scan.parsed_files += 1;
        if !input.errors.is_empty() {
            scan.rejected_files += 1;
            for mut issue in input.errors {
                issue["file"] = json!(file.to_string_lossy());
                scan.source_errors.push(issue);
            }
        }
        let names = file_bindings(&input.module);
        for item in &input.module.items {
            match &item.kind {
                ItemKind::Axiom(decl) => scan.rows.push(ProofHonestyRow {
                    name: decl.name.name.clone(),
                    file: file.into(),
                    kind: AxiomPlaceholder,
                    apply_count: 0,
                    let_count: 0,
                    head: None,
                    origin: None,
                    parameters: decl.params.len(),
                    requires: 0,
                }),
                ItemKind::Theorem(decl) | ItemKind::Lemma(decl) | ItemKind::Corollary(decl) => {
                    scan.rows.push(theorem_row(decl, &names, file))
                }
                _ => {}
            }
        }
    }
    scan
}

fn counts<'a>(rows: impl Iterator<Item = &'a ProofHonestyRow>) -> Value {
    let mut totals = [0usize; ProofHonestyKind::ALL.len()];
    for row in rows {
        totals[row.kind as usize] += 1;
    }
    let mut output = json!({});
    for kind in ProofHonestyKind::ALL {
        output[kind.tag().replace('-', "_")] = json!(totals[kind as usize]);
    }
    output
}

impl ProofHonestyScan {
    fn report(&self) -> Value {
        let lineage = |name: &str| {
            counts(
                self.rows
                    .iter()
                    .filter(|row| row.file.iter().any(|part| part == name)),
            )
        };
        let rows: List<_> = self
            .rows
            .iter()
            .map(|r| {
                json!({
                    "name": r.name.as_str(), "kind": r.kind.tag(), "file": r.file.to_string_lossy(),
                    "apply_count": r.apply_count, "let_bindings": r.let_count,
                    "proof_body_steps": r.apply_count + r.let_count,
                    "head": r.head.as_ref().map(Text::as_str), "head_origin": r.origin,
                    "parameter_count": r.parameters, "requires_count": r.requires,
                    "review_required": r.kind != TheoremMultiStep,
                })
            })
            .collect();
        let failures: List<_> = self
            .parse_errors
            .iter()
            .map(|(file, err)| json!({"file": file.to_string_lossy(), "error": err.as_str()}))
            .collect();
        json!({
            "schema_version": 3, "evidence": "syntax-only", "kernel_replayed": false,
            "scanned_files": self.scanned_files, "parsed_files": self.parsed_files,
            "parse_errors": failures.len(), "parse_error_details": failures.as_slice(),
            "rejected_files": self.rejected_files, "source_errors": self.source_errors.len(),
            "source_error_details": self.source_errors.as_slice(),
            "totals": counts(self.rows.iter()),
            "by_lineage": { "msfs": lineage("msfs"), "diakrisis": lineage("diakrisis") },
            "rows": rows.as_slice()
        })
    }

    fn plain(&self) {
        ui::step("Proof-honesty audit (syntax only, no kernel replay)");
        ui::output(&format!(
            "scanned {} files ({} parsed, {} parse errors, {} rejected after parsing), {} declarations classified",
            self.scanned_files,
            self.parsed_files,
            self.parse_errors.len(),
            self.rejected_files,
            self.rows.len()
        ));
        let report = self.report();
        for kind in ProofHonestyKind::ALL {
            let key = kind.tag().replace('-', "_");
            ui::output(&format!("  {key:<28} {}", report["totals"][&key]));
        }
        ui::output("by lineage:");
        for name in ["msfs", "diakrisis"] {
            ui::output(&format!("  {name:<10} {}", report["by_lineage"][name]));
        }
        for (path, error) in &self.parse_errors {
            ui::output(&format!("  {} — {}", path.display(), error));
        }
        for issue in &self.source_errors {
            ui::output(&format!("  {} — {}", issue["file"], issue["error"]));
        }
    }
}

pub fn audit_proof_honesty_with_format(format: AuditFormat) -> Result<()> {
    let scan = scan_proof_honesty_dir(&Manifest::find_manifest_dir()?);
    match format {
        AuditFormat::Plain => scan.plain(),
        AuditFormat::Json => println!("{}", scan.report()),
    }
    if !scan.parse_errors.is_empty() || scan.rejected_files != 0 {
        return Err(crate::error::CliError::Custom(format!(
            "Proof-honesty audit incomplete: {} file(s) failed to parse, {} rejected after parsing",
            scan.parse_errors.len(), scan.rejected_files
        ).into()));
    }
    Ok(())
}
