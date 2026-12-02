//! Track the storage a selected bound method can lend when it is invoked.
//! Merely moving the callable transfers its receiver without borrowing it.

use super::{TypeChecker, write_places::unparen};
use verum_ast::{Expr, ExprKind};
use verum_common::{List, Text};

const MAX_PATHS: usize = 128;
const MAX_DEPTH: usize = 64;

type Paths = List<List<Text>>;

fn whole() -> Paths {
    List::from_single(List::new())
}

fn add_paths(to: &mut Paths, field: Option<&Text>, from: Paths) {
    if to.iter().any(|path| path.is_empty()) {
        return;
    }
    for mut path in from {
        if let Some(field) = field {
            if path.len() >= MAX_DEPTH {
                *to = whole();
                return;
            }
            path.insert(0, field.clone());
        }
        if to.contains(&path) {
            continue;
        }
        if path.is_empty() || to.len() >= MAX_PATHS {
            *to = whole();
            return;
        }
        to.push(path);
    }
}

fn project(paths: Paths, field: &Text) -> Paths {
    paths
        .into_iter()
        .filter_map(|path| {
            if path.is_empty() {
                Some(path)
            } else {
                (path.first() == Some(field)).then(|| List::from(&path.as_slice()[1..]))
            }
        })
        .collect()
}

impl TypeChecker {
    pub(super) fn lending_callable_fields(&self, value: &Expr) -> Paths {
        let value = unparen(value);
        if let Some(external) = self
            .source_type_registration
            .bound_method_external_storage
            .get(&value.span)
        {
            return if *external { List::new() } else { whole() };
        }
        if let Some(paths) = self
            .source_type_registration
            .lending_callable_values
            .get(&value.span)
        {
            return paths.clone();
        }
        // A checked operand with no recorded lending value was empty at its
        // evaluation point. Another operand can already have reassigned it.
        if self.type_registry.lookup_expr(value.span).is_none()
            && let ExprKind::Path(path) = &value.kind
            && let Some(scheme) = path
                .as_ident()
                .and_then(|name| self.ctx.env.lookup(&name.name))
        {
            return scheme.lending_callable_fields.clone();
        }
        List::new()
    }

    /// Observe children at their own evaluation sites. A later update to an
    /// operand cannot replace the earlier field of a record or tuple.
    pub(super) fn observe_lending_callable_fields(&mut self, value: &Expr) {
        if value.span.is_empty()
            || self
                .source_type_registration
                .bound_method_external_storage
                .is_empty()
        {
            return;
        }
        let mut paths = List::new();
        if !self
            .source_type_registration
            .bound_method_external_storage
            .contains_key(&value.span)
        {
            match &value.kind {
                ExprKind::Path(path) => {
                    if let Some(scheme) = path
                        .as_ident()
                        .and_then(|name| self.ctx.env.lookup(&name.name))
                    {
                        paths = scheme.lending_callable_fields.clone();
                    }
                }
                ExprKind::Field { expr, field } => {
                    paths = project(self.lending_callable_fields(expr), &field.name);
                }
                ExprKind::TupleIndex { expr, index } => {
                    paths = project(
                        self.lending_callable_fields(expr),
                        &index.to_string().into(),
                    );
                }
                ExprKind::Record { fields, base, .. } => {
                    if let Some(base) = base {
                        paths = self.lending_callable_fields(base);
                        paths.retain(|path| {
                            path.first()
                                .is_none_or(|head| !fields.iter().any(|f| f.name.name == *head))
                        });
                    }
                    for field in fields {
                        // The field checker evaluates shorthand as this path,
                        // with the identifier's original source span.
                        let sources = match &field.value {
                            Some(value) => self.lending_callable_fields(value),
                            None => self.lending_callable_fields(&Expr::ident(field.name.clone())),
                        };
                        add_paths(&mut paths, Some(&field.name.name), sources);
                    }
                }
                ExprKind::Tuple(items) => {
                    for (index, item) in items.iter().enumerate() {
                        add_paths(
                            &mut paths,
                            Some(&index.to_string().into()),
                            self.lending_callable_fields(item),
                        );
                    }
                }
                ExprKind::Block(block) | ExprKind::Unsafe(block) => {
                    if let Some(tail) = block.expr.as_deref() {
                        paths = self.lending_callable_fields(tail);
                    }
                }
                ExprKind::If {
                    then_branch,
                    else_branch,
                    ..
                } => {
                    for tail in then_branch
                        .expr
                        .as_deref()
                        .into_iter()
                        .chain(else_branch.as_deref())
                    {
                        add_paths(&mut paths, None, self.lending_callable_fields(tail));
                    }
                }
                ExprKind::Match { arms, .. } => {
                    for arm in arms {
                        add_paths(&mut paths, None, self.lending_callable_fields(&arm.body));
                    }
                }
                ExprKind::Call { args, .. } => {
                    if let Some(input) = self
                        .type_registry
                        .returned_value(value.span)
                        .and_then(|body| body.forwarded_parameter())
                        .and_then(|idx| args.get(idx))
                    {
                        paths = self.lending_callable_fields(input);
                    } else if args
                        .iter()
                        .any(|arg| !self.lending_callable_fields(arg).is_empty())
                        && self
                            .type_registry
                            .lookup_expr(value.span)
                            .is_some_and(|ty| self.carries_stored_loan(ty))
                    {
                        paths = whole();
                    }
                }
                _ => {}
            }
        }
        if !paths.is_empty() {
            add_paths(
                self.source_type_registration
                    .lending_callable_values
                    .entry(value.span)
                    .or_default(),
                None,
                paths,
            );
        }
    }

    pub(super) fn store_lending_callable_fields(&mut self, destination: &Expr, value: &Expr) {
        if self
            .source_type_registration
            .bound_method_external_storage
            .is_empty()
        {
            return;
        }
        let mut place = unparen(destination);
        let mut fields = List::new();
        let mut too_deep = false;
        loop {
            let (base, field) = match &place.kind {
                ExprKind::Field { expr, field } => (expr, field.name.clone()),
                ExprKind::TupleIndex { expr, index } => (expr, index.to_string().into()),
                _ => break,
            };
            if fields.len() < MAX_DEPTH {
                fields.push(field);
            } else {
                too_deep = true;
            }
            place = unparen(base);
        }
        let ExprKind::Path(path) = &place.kind else {
            return;
        };
        let Some(name) = path.as_ident() else { return };
        let mut paths = self.lending_callable_fields(value);
        if too_deep && !paths.is_empty() {
            paths = whole();
        } else {
            for field in &fields {
                let mut projected = List::new();
                add_paths(&mut projected, Some(field), paths);
                paths = projected;
            }
        }
        fields.reverse();
        let in_current_scope = self.ctx.env.binds_in_current_scope(&name.name);
        if let Some(stored) = self.ctx.env.local_lending_callable_fields(&name.name) {
            if in_current_scope && !too_deep {
                stored.retain(|path| !path.starts_with(&fields));
            }
            add_paths(stored, None, paths);
        }
    }
}
