//! Share a declaration's value between the contract and body solvers.
//! A mount is a lexical binding. Looking up a spelling in every loaded
//! module would make unrelated files affect proofs.
use super::{Session, SolverStop, Translator, VerifyError};
use crate::phases::proof_verification::closed_scalars::scalar;
use verum_ast::decl::{ConstDecl, FunctionBody};
use verum_ast::visitor::{IterativeCallbacks, IterativeVisitor, VisitControl};
use verum_ast::{Expr, ExprKind, FunctionDecl, ItemKind, Module, Pattern, PatternKind, Span};
use verum_common::{Map, Maybe, Set, Text};
use verum_modules::{ImportResolver, exports::ExportKind};
use verum_verification::vcgen::CONTRACT_EXTERNAL_PREFIX;
use verum_verification::{SmtExpr, VerificationCondition};

#[derive(Default)]
pub(super) struct SourceValues {
    // None is ambiguous. A sole declaration may still have an unsupported RHS.
    values: Map<Text, Maybe<(Span, Maybe<SmtExpr>)>>,
}

fn unresolved(reason: impl Into<Text>) -> VerifyError {
    VerifyError::Stopped(SolverStop::Unknown(reason.into()), "source constant".into())
}

impl SourceValues {
    fn insert(&mut self, name: &Text, decl: &ConstDecl) {
        self.values
            .entry(name.clone())
            .and_modify(|prior| {
                if prior.as_ref().is_some_and(|(span, _)| *span != decl.span) {
                    *prior = None;
                }
            })
            .or_insert_with(|| Some((decl.span, scalar(decl))));
    }

    pub(super) fn collect(session: &Session, module: &Module) -> Self {
        let mut result = Self::default();
        let registry = session.module_registry();
        let registry = registry.read();
        let mut entries = registry
            .all_modules()
            .filter(|(_, m)| m.file_id == module.file_id);
        let owner = entries
            .next()
            .filter(|_| entries.next().is_none())
            .map(|(_, m)| m.id);
        let mut resolver = ImportResolver::new();
        for item in &module.items {
            if !session.cfg_evaluator().should_include_item(item) {
                continue;
            }
            match &item.kind {
                ItemKind::Const(decl) => result.insert(&decl.name.name, decl),
                ItemKind::Mount(mount) => {
                    let Some(owner) = owner else { continue };
                    let Ok(import) = resolver.resolve_import_in_registry(mount, owner, &registry)
                    else {
                        continue;
                    };
                    for binding in &import.items {
                        if binding.kind != ExportKind::Const {
                            continue;
                        }
                        let Some(provider) = registry.get(binding.source_module) else {
                            continue;
                        };
                        let Some(export) = provider.exports.get(&binding.original_name) else {
                            continue;
                        };
                        let Some(origin) = registry.get(export.source_module) else {
                            continue;
                        };
                        let original = export
                            .original_name
                            .as_ref()
                            .unwrap_or(&binding.original_name);
                        let name = if !import.is_glob && import.items.len() == 1 {
                            mount
                                .alias
                                .as_ref()
                                .map_or(&binding.name, |alias| &alias.name)
                        } else {
                            &binding.name
                        };
                        for candidate in &origin.ast.items {
                            if let ItemKind::Const(decl) = &candidate.kind
                                && &decl.name.name == original
                                && session.cfg_evaluator().should_include_item(candidate)
                            {
                                result.insert(name, decl);
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        result
    }

    pub(super) fn bind<'a>(
        &self,
        func: &FunctionDecl,
        contracts: impl Iterator<Item = &'a Expr>,
        translator: &mut Translator<'_>,
        vcs: &mut [VerificationCondition],
    ) -> Result<(), VerifyError> {
        let limit = |e: verum_ast::visitor::VisitLimit| unresolved(e.to_string());

        // Track constants referenced directly in contract clauses separately
        // from those appearing only inside an unmodeled function body (such as
        // early-return `return NAN;` / `return INFINITY;` guards). Constants
        // with exact scalar values are always bound; non-scalar constants only
        // trigger an unresolved error when an obligation (contract or VC) reads them.
        let mut contract_visitor = IterativeVisitor::new(Uses::default());
        for param in &func.params {
            if let verum_ast::FunctionParamKind::Regular { pattern, .. } = &param.kind {
                contract_visitor.traverse_pattern(pattern).map_err(limit)?;
            }
        }
        for expression in contracts {
            contract_visitor.traverse_expr(expression).map_err(limit)?;
        }
        let contract_names = contract_visitor.into_inner();

        let mut vc_free_names: Set<Text> = Set::new();
        for vc in vcs.iter() {
            for var in vc.formula.free_variables() {
                if var.version.is_none() {
                    vc_free_names.insert(var.name.clone());
                }
            }
        }

        let mut body_visitor = IterativeVisitor::new(Uses {
            read: contract_names.read.clone(),
            lexical: contract_names.lexical.clone(),
        });
        match &func.body {
            Some(FunctionBody::Expr(expr)) => body_visitor.traverse_expr(expr).map_err(limit)?,
            Some(FunctionBody::Block(block)) => body_visitor.traverse_block(block).map_err(limit)?,
            None => {}
        }
        let names = body_visitor.into_inner();
        let mut bound = Map::new();
        for name in &names.read {
            if names.lexical.contains(name) {
                continue;
            }
            let Some(value) = self.values.get(name) else {
                continue;
            };
            let required_by_contract = contract_names.read.contains(name);
            let required_by_vc = vc_free_names.contains(name);
            let Some((_, value)) = value else {
                if required_by_contract || required_by_vc {
                    return Err(unresolved(format!("ambiguous constant `{name}`")));
                }
                continue;
            };
            let Some(value) = value else {
                // Non-scalar constants (e.g. `INFINITY = 1.0 / 0.0`, `NAN = 0.0 / 0.0`)
                // must reject contracts that reference them directly, whereas a body VC
                // branch guard (`if x == INFINITY { return ...; }`) can soundly leave
                // them as uninterpreted variables (strictly weaker than any fixed value).
                if required_by_contract {
                    return Err(unresolved(format!(
                        "no exact scalar value for constant `{name}`"
                    )));
                }
                continue;
            };
            use z3::ast::{Bool, Dynamic, Int};
            let term: Dynamic = match value {
                SmtExpr::IntConst(n) => Int::from_i64(*n).into(),
                SmtExpr::BoolConst(b) => Bool::from_bool(*b).into(),
                SmtExpr::RealConst(r) => verum_smt::translate::exact_real(*r)
                    .map_err(|e| unresolved(e.to_string()))?
                    .into(),
                _ => {
                    if required_by_contract || required_by_vc {
                        return Err(unresolved(format!("unsupported constant `{name}`")));
                    }
                    continue;
                }
            };
            translator.bind(name.clone(), term);
            bound.insert(name.clone(), value);
        }
        for vc in vcs {
            for var in vc.formula.free_variables() {
                if var.version.is_some() {
                    continue;
                }
                // An external in a local callee's signature was resolved in
                // that declaration's scope, before the caller bound its locals.
                let value =
                    if let Some(name) = var.name.as_str().strip_prefix(CONTRACT_EXTERNAL_PREFIX) {
                        let Some(Some((_, Some(value)))) = self.values.get_borrowed(name) else {
                            return Err(unresolved(format!(
                                "no unique scalar for callee contract name `{name}`"
                            )));
                        };
                        Some(value)
                    } else {
                        bound.get(&var.name).copied()
                    };
                if let Some(value) = value {
                    vc.formula = vc.formula.substitute(&var, value);
                }
            }
        }
        Ok(())
    }
}

// Never substitute through a lexical binder, even a nested pattern.
// A local let is handled by the normal SSA and contract translators.
#[derive(Default)]
struct Uses {
    read: Set<Text>,
    lexical: Set<Text>,
}

impl IterativeCallbacks for Uses {
    fn enter_expr(&mut self, expr: &Expr) -> VisitControl {
        if let ExprKind::Path(path) = &expr.kind
            && let Some(id) = path.as_ident()
        {
            self.read.insert(id.name.clone());
        }
        VisitControl::Descend
    }

    fn enter_pattern(&mut self, pattern: &Pattern) -> VisitControl {
        use verum_ast::VariantPatternData;
        match &pattern.kind {
            PatternKind::Ident { name, .. }
            | PatternKind::TypeTest { binding: name, .. }
            | PatternKind::Stream {
                rest: Some(name), ..
            } => {
                self.lexical.insert(name.name.clone());
            }
            PatternKind::Record { fields, .. }
            | PatternKind::Variant {
                data: Some(VariantPatternData::Record { fields, .. }),
                ..
            } => {
                for field in fields {
                    if field.pattern.is_none() {
                        self.lexical.insert(field.name.name.clone());
                    }
                }
            }
            _ => {}
        }
        VisitControl::Descend
    }
}
