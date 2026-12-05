//! Conditions on the captured mapper in a returned callable, as in `sink(acc, map(item))`.
use super::*;
use verum_ast::expr::ClosureParam;
use verum_ast::ty::{GenericArg, TypeBoundKind};

fn result_binder(signature: &verum_ast::Type) -> Option<&Text> {
    let TypeKind::Function {
        is_async: false,
        params,
        return_type,
        contexts,
        calling_convention: None,
    } = &signature.kind
    else {
        return None;
    };
    if params.len() != 1 || !contexts.is_empty() {
        return None;
    }
    match &return_type.kind {
        TypeKind::Generic { args, .. } => match args.as_slice() {
            [GenericArg::Type(inner)] => plain_result(inner),
            _ => None,
        },
        _ => plain_result(return_type),
    }
}

/// The result site is only a candidate. The selected, instantiated operand must have the
/// same result, and every payload must satisfy the published condition at the call site.
fn declarations(
    function: &FunctionDecl,
    inputs: &Map<Text, u16>,
    binders: &Map<Text, u16>,
    remaining: &mut usize,
) -> Option<Map<Text, ResultSite>> {
    let mut bounds = Map::new();
    for generic in &function.generics {
        let GenericParamKind::Type {
            name,
            bounds: declared,
            ..
        } = &generic.kind
        else {
            continue;
        };
        *remaining = remaining.checked_sub(declared.len())?;
        let mut callables = declared.iter().filter_map(|bound| match &bound.kind {
            TypeBoundKind::Callable(ty) => Some(ty),
            _ => None,
        });
        if let Some(signature) = callables.next()
            && callables.next().is_none()
        {
            bounds.insert(name.name.clone(), signature);
        }
    }
    let mut results = Map::new();
    for param in &function.params {
        let FunctionParamKind::Regular { pattern, ty, .. } = &param.kind else {
            continue;
        };
        let Some(input) = binding(pattern) else {
            continue;
        };
        let signature = plain_result(ty)
            .and_then(|name| bounds.get(name).copied())
            .unwrap_or(ty);
        let Some(result) = result_binder(signature) else {
            continue;
        };
        if let (Some(&parameter), Some(&input_position)) = (binders.get(result), inputs.get(input))
        {
            results.insert(
                input.clone(),
                ResultSite {
                    function: function.span,
                    binder: result.clone(),
                    condition: CallableResultCondition {
                        parameter,
                        source: Some(CallableResultInput {
                            input: input_position,
                            fields: List::new(),
                        }),
                    },
                },
            );
        }
    }
    Some(results)
}

impl CaptureResultSites {
    pub(super) fn composed_calls(
        &mut self,
        function: &FunctionDecl,
        value: &Expr,
        inputs: &Map<Text, u16>,
        binders: &Map<Text, u16>,
        remaining: &mut usize,
    ) -> Option<()> {
        let declarations = declarations(function, inputs, binders, remaining)?;
        if declarations.is_empty() {
            return Some(());
        }
        let mut work: List<(&Expr, Option<&[ClosureParam]>)> = List::from_single((value, None));
        while let Some((value, scope)) = work.pop() {
            *remaining = remaining.checked_sub(1)?;
            if work.len() > *remaining {
                return None;
            }
            let value = unparen(value);
            match &value.kind {
                ExprKind::Record {
                    fields, base: None, ..
                } if scope.is_none() => {
                    if fields.len().saturating_add(work.len()) > *remaining {
                        return None;
                    }
                    work.extend(
                        fields
                            .iter()
                            .filter_map(|f| f.value.as_ref())
                            .map(|field| (field, scope)),
                    );
                }
                ExprKind::Closure {
                    params,
                    contexts,
                    async_: false,
                    body,
                    ..
                } if contexts.is_empty() => {
                    *remaining = remaining.checked_sub(params.len())?;
                    if params
                        .iter()
                        .all(|p| binding(&p.pattern).is_some_and(|n| !inputs.contains_key(n)))
                    {
                        work.push((body, Some(params.as_slice())));
                    }
                }
                ExprKind::Block(block) if block.stmts.is_empty() => {
                    if let Some(value) = block.expr.as_deref() {
                        work.push((value, scope));
                    }
                }
                ExprKind::Block(block) if scope.is_some() && block.stmts.len() == 1 => {
                    // The declared local is not yet in scope in its own initializer.
                    if let StmtKind::Let {
                        value: Some(value), ..
                    } = &block.stmts[0].kind
                        && matches!(unparen(value).kind, ExprKind::Match { .. })
                    {
                        work.push((value, scope));
                    }
                }
                ExprKind::Match { expr, .. } if scope.is_some() => {
                    // An arm introduces new bindings. Visit only the scrutinee.
                    work.push((expr, scope));
                }
                ExprKind::Call { args, .. } | ExprKind::MethodCall { args, .. } => {
                    let Some(params) = scope else { continue };
                    *remaining = remaining.checked_sub(args.len())?;
                    let operands: Set<_> =
                        params.iter().filter_map(|p| binding(&p.pattern)).collect();
                    for candidate in std::iter::once(value).chain(args.iter().map(unparen)) {
                        let ExprKind::Call { func, args, .. } = &candidate.kind else {
                            continue;
                        };
                        let [argument] = args.as_slice() else {
                            continue;
                        };
                        let Some(site) = name(func).and_then(|n| declarations.get(n)) else {
                            continue;
                        };
                        if name(argument).is_some_and(|n| operands.contains(&n)) {
                            self.calls
                                .entry(candidate.span)
                                .or_default()
                                .push(site.clone());
                        }
                    }
                }
                _ => {}
            }
        }
        Some(())
    }
}
