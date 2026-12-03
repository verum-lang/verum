use super::{MAX_SOURCE_CALL_STEPS, TypeChecker};
use crate::{Type, TypeError};
use verum_ast::{FunctionDecl, Span};
use verum_common::{List, Map, Text};
fn invalid(span: Span, note: &str) -> TypeError {
    TypeError::OtherWithCodeSpanned {
        code: "E312".into(),
        msg: note.into(),
        span,
    }
}
#[derive(Clone, Debug)]
pub(in crate::infer) struct CheckedConsumptionSource {
    pub owner: Text,
    pub source: verum_common::Shared<FunctionDecl>,
    pub inherent_static: bool,
}

#[derive(Debug)]
struct VerifiedConsumptionSource {
    original: verum_common::Shared<FunctionDecl>,
    header: verum_common::Shared<FunctionDecl>,
    inherent_static: bool,
}

fn checked_inputs(function: &FunctionDecl, inherent_static: bool) -> bool {
    use verum_ast::source_signature::{
        checked_borrowed_parameter_results, checked_consumed_applications,
        checked_static_borrowed_parameter_results,
    };
    if inherent_static {
        checked_static_borrowed_parameter_results(function).is_some()
    } else {
        checked_consumed_applications(function).is_some() && checked_borrowed_parameter_results(function).is_some()
    }
}

#[derive(Debug, Default)]
pub(in crate::infer) struct ConsumptionDiscovery {
    known: Map<(Text, Span), VerifiedConsumptionSource>,
    unresolved: List<CheckedConsumptionSource>,
}

pub(super) fn same_consuming_declaration(
    owner: &Text,
    left: &FunctionDecl,
    right: &FunctionDecl,
) -> bool {
    if std::ptr::eq(left, right) {
        return true;
    }
    // Generated declarations can share a span and spelling. Use the same
    // bounded structural encoding that identifies a compiled callable.
    let limits = verum_ast::source_definition::Limits {
        nodes: super::MAX_SOURCE_CALL_STEPS,
        bytes: 256 * 1024,
    };
    let mut original = List::new();
    if verum_ast::source_definition::encode(
        left,
        owner.as_str(),
        None,
        None,
        &[],
        limits,
        &mut |bytes| original.extend_from_slice(bytes),
    )
    .is_err()
    {
        return false;
    }
    let mut remaining = original.as_slice();
    let mut equal = true;
    let verified = verum_ast::source_definition::encode(
        right,
        owner.as_str(),
        None,
        None,
        &[],
        limits,
        &mut |bytes| {
            if let Some(tail) = remaining.strip_prefix(bytes) {
                remaining = tail;
            } else {
                equal = false;
            }
        },
    );
    verified.is_ok() && equal && remaining.is_empty()
}

impl TypeChecker {
    pub(in crate::infer) fn check_discovered_consumption(
        &mut self,
        owner: &Text,
        declaration: &verum_common::Shared<FunctionDecl>,
        signature: &Type,
        inherent_static: bool,
        site: Span,
    ) -> crate::Result<()> {
        let Some(discovery) = self.source_type_registration.consume_discovery.as_mut() else {
            return Ok(());
        };
        if !verum_ast::source_signature::needs_checked_consumed_results(declaration) {
            return Ok(());
        }
        let key = (owner.clone(), declaration.span);
        let source = if let Some(known) = discovery.known.get(&key) {
            if known.inherent_static != inherent_static || !same_consuming_declaration(owner, &known.original, declaration) {
                return Err(invalid(
                    site,
                    "another consuming declaration shares the selected source location",
                ));
            }
            known.header.clone()
        } else if checked_inputs(declaration, inherent_static) {
            declaration.clone()
        } else {
            if declaration.body.is_none() {
                return Err(invalid(
                    site,
                    "missing applied consuming evidence on an imported declaration",
                ));
            }
            if let Some(prior) = discovery
                .unresolved
                .iter()
                .find(|entry| entry.owner == *owner && entry.source.span == declaration.span)
            {
                if prior.inherent_static != inherent_static || !same_consuming_declaration(owner, &prior.source, declaration) {
                    return Err(invalid(
                        site,
                        "ambiguous consuming declaration at the selected source location",
                    ));
                }
            } else {
                if discovery.unresolved.len() >= MAX_SOURCE_CALL_STEPS {
                    return Err(invalid(site, "too many deferred consuming declarations"));
                }
                discovery.unresolved.push(CheckedConsumptionSource {
                    owner: owner.clone(),
                    source: declaration.clone(),
                    inherent_static,
                });
            }
            return Ok(());
        };
        let signature = self.unifier.try_apply(signature, site)?;
        let Type::Function {
            params,
            return_type,
            ..
        } = signature
        else {
            return Err(invalid(
                site,
                "the selected consuming declaration is not callable",
            ));
        };
        if inherent_static {
            return self.check_static_input_results(&source, &params, site);
        }
        let checked = self.scheme_from_source_function(&source, owner.as_str())?;
        self.check_forwarded_receiver_requirements(&checked, &params, &return_type, site)
    }

    pub(in crate::infer) fn checked_applied_source_signature(
        &mut self,
        owner: &Text,
        declaration: &verum_common::Shared<FunctionDecl>,
        inherent_static: bool,
        graph: &verum_common::Shared<parking_lot::RwLock<verum_modules::ModuleRegistry>>,
        budget: &mut usize,
        site: Span,
    ) -> crate::Result<verum_common::Shared<FunctionDecl>> {
        use verum_ast::source_signature::{
            needs_checked_consumed_results,
            set_checked_consumed_applications, set_checked_consumed_results,
        };
        let invalid_at = |message| invalid(site, message);
        let mut known = Map::new();
        let root = (owner.clone(), declaration.span);
        let mut pending = List::from_single((
            CheckedConsumptionSource {
                owner: owner.clone(),
                source: declaration.clone(),
                inherent_static,
            },
            false,
        ));
        let mut active = verum_common::Set::new();
        while let Some((entry, recheck)) = pending.pop() {
            let key = (entry.owner.clone(), entry.source.span);
            if let Some(prior) = known.get(&key) {
                let prior: &VerifiedConsumptionSource = prior;
                if prior.inherent_static != entry.inherent_static
                    || !same_consuming_declaration(&entry.owner, &prior.original, &entry.source) {
                    return Err(invalid_at(
                        "ambiguous consuming declaration in the evidence graph",
                    ));
                }
                continue;
            }
            if !recheck && !active.insert(key.clone()) {
                return Err(invalid_at("cyclic unverified consuming declarations"));
            }
            if checked_inputs(&entry.source, entry.inherent_static) || !needs_checked_consumed_results(&entry.source)
            {
                active.remove(&key);
                known.insert(
                    key,
                    VerifiedConsumptionSource {
                        original: entry.source.clone(),
                        header: entry.source,
                        inherent_static: entry.inherent_static,
                    },
                );
                continue;
            }
            let lexical = self.callable_source_module(&entry.owner).ok_or_else(|| {
                invalid_at("the declaring source of a consuming function is unavailable")
            })?;
            *budget = budget
                .checked_sub(lexical.module().items.len().max(1) + 1)
                .ok_or_else(|| invalid_at("too many pending consuming declarations"))?;
            let mut checker = self
                .prepare_callable_evidence(&entry.owner, lexical.module(), graph)
                .ok_or_else(|| {
                    invalid_at("cannot prepare the declaring module of a consuming function")
                })?;
            checker.source_type_registration.consume_discovery = Some(ConsumptionDiscovery {
                known: std::mem::take(&mut known),
                unresolved: List::new(),
            });
            let result = if entry.inherent_static {
                let selected = checker.selected_callable_source(site, &entry.owner, &entry.source)
                    .ok_or_else(|| invalid_at("cannot select the declaring implementation of a static method"))?;
                let verum_ast::ItemKind::Impl(block) = &selected.source.module().items[selected.item].kind else {
                    return Err(invalid_at("the selected static member lacks its implementation"));
                };
                if !matches!(block.kind, verum_ast::decl::ImplKind::Inherent(_)) {
                    return Err(invalid_at("the selected static member is not inherent"));
                }
                checker.check_selected_impl_member(block, &entry.source)
            } else {
                checker.check_function(&entry.source).map(|_| ())
            };
            let discovery = checker
                .source_type_registration
                .consume_discovery
                .take()
                .unwrap();
            known = discovery.known;
            if !discovery.unresolved.is_empty() {
                if discovery.unresolved.len() > budget.saturating_sub(pending.len() + 1) {
                    return Err(invalid_at("too many pending consuming declarations"));
                }
                pending.push((entry, true));
                pending.extend(
                    discovery
                        .unresolved
                        .into_iter()
                        .rev()
                        .map(|child| (child, false)),
                );
                continue;
            }
            result?;
            if !checker.take_deferred_errors().is_empty()
                || !checker.diagnostic_sources().is_empty()
                || checker.diagnostics().iter().any(|d| d.is_error())
            {
                return Err(invalid_at(
                    "cannot publish the requirements of a rejected consuming declaration",
                ));
            }
            let ordinary = checker
                .type_registry
                .consumed_result_conditions(entry.source.span)
                .ok_or_else(|| invalid_at("missing checked consuming receiver obligations"))?;
            let applied = checker
                .type_registry
                .checked_consumed_applications(entry.source.span)
                .ok_or_else(|| invalid_at("missing checked applied receiver obligations"))?;
            let mut function =
                verum_ast::source_signature::capture_source_signature(&entry.source, entry.inherent_static)
                    .map_err(|why| TypeError::OtherWithCodeSpanned {
                        code: "E312".into(),
                        msg: why,
                        span: site,
                    })?;
            let parameters = checker.type_registry.inferred_borrowed_parameter_results(entry.source.span);
            if entry.inherent_static {
                verum_ast::source_signature::set_checked_static_borrowed_parameter_results(&mut function, parameters);
            } else {
                set_checked_consumed_results(&mut function, ordinary);
                set_checked_consumed_applications(&mut function, applied);
                verum_ast::source_signature::set_checked_borrowed_parameter_results(&mut function, parameters);
            }
            active.remove(&key);
            known.insert(
                key,
                VerifiedConsumptionSource {
                    original: entry.source,
                    header: verum_common::Shared::new(function),
                    inherent_static: entry.inherent_static,
                },
            );
        }
        known
            .remove(&root)
            .map(|entry| entry.header)
            .ok_or_else(|| invalid_at("the consuming declaration has no completed proof"))
    }
}
