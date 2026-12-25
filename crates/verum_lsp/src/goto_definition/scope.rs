//! Collect bindings visible at precisely one cursor. No names from a sibling
//! block, initializer, iterator or another match arm enter the active map.
use super::{Binding, Lookup, Target};
use verum_ast::{
    Expr, ExprKind, FunctionDecl, FunctionParamKind, GenericParam, Ident, MatchArm, MountTree,
    MountTreeKind, PathSegment, Pattern, PatternKind, Span, Stmt, StmtKind, Type,
    VariantPatternData,
    expr::{ConditionKind, RecoverBody},
    ty::GenericParamKind,
    visitor::{IterativeCallbacks, IterativeVisitor, VisitControl},
};
use verum_common::{List, Text};
use verum_lexer::{Lexer, TokenKind};

#[derive(Default)]
struct Binders(List<Ident>);

impl IterativeCallbacks for Binders {
    fn enter_pattern(&mut self, pattern: &Pattern) -> VisitControl {
        match &pattern.kind {
            PatternKind::Ident { name, .. } => self.0.push(name.clone()),
            PatternKind::Record { fields, .. }
            | PatternKind::Variant {
                data: Some(VariantPatternData::Record { fields, .. }),
                ..
            } => {
                self.0.extend(
                    fields
                        .iter()
                        .filter(|field| field.pattern.is_none())
                        .map(|field| field.name.clone()),
                );
            }
            PatternKind::Stream { rest: Some(id), .. } => self.0.push(id.clone()),
            _ => {}
        }
        VisitControl::Descend
    }
    fn enter_expr(&mut self, _: &Expr) -> VisitControl {
        VisitControl::Prune
    }
}

impl Lookup<'_> {
    pub(super) fn mount(&mut self, mut tree: &MountTree) {
        // The general AST visitor deliberately skips mount trees.
        loop {
            if let Some(alias) = &tree.alias {
                self.selected(alias, Target::Missing);
            }
            let path = match &tree.kind {
                MountTreeKind::Path(path) | MountTreeKind::Glob(path) => path,
                MountTreeKind::Nested { prefix, trees } => {
                    if let Some(child) = trees.iter().find(|child| {
                        self.hit(child.span)
                            || child.alias.as_ref().is_some_and(|id| self.hit(id.span))
                    }) {
                        tree = child;
                        continue;
                    }
                    prefix
                }
                MountTreeKind::File { .. } => return,
            };
            for segment in &path.segments {
                if let PathSegment::Name(id) = segment {
                    self.selected(id, Target::Missing);
                }
            }
            return;
        }
    }

    pub(super) fn generics(&mut self, params: &[GenericParam]) {
        use GenericParamKind::*;
        for param in params {
            let id = match &param.kind {
                Type { name, .. }
                | HigherKinded { name, .. }
                | Const { name, .. }
                | Meta { name, .. }
                | Context { name }
                | Level { name }
                | KindAnnotated { name, .. } => name,
                Lifetime { .. } => continue,
            };
            self.declare(id);
            self.generics.insert(id.name.clone(), id.span);
        }
    }

    pub(super) fn parameters(&mut self, func: &FunctionDecl) {
        self.generics(&func.generics);
        for param in &func.params {
            match &param.kind {
                FunctionParamKind::Regular { pattern, ty, .. } => {
                    if self.hit(pattern.span) || self.offset >= param.span.end {
                        self.bind(pattern, Some(ty));
                    }
                }
                _ if param.is_self() => {
                    // A receiver span includes its qualifier and borrow marker.
                    let span = param.span;
                    let Some(text) = self
                        .document
                        .text
                        .get(span.start as usize..span.end as usize)
                    else {
                        continue;
                    };
                    if let Some(token) = Lexer::new(text, span.file_id)
                        .flatten()
                        .find(|t| matches!(t.kind, TokenKind::SelfValue))
                    {
                        let id = Ident::new(
                            "self",
                            Span::new(
                                span.start + token.span.start,
                                span.start + token.span.end,
                                span.file_id,
                            ),
                        );
                        self.declare(&id);
                        self.values.insert(
                            id.name,
                            Some(Binding {
                                name: id.span,
                                owner: self.self_owner.clone(),
                            }),
                        );
                    }
                }
                _ => {}
            }
        }
    }

    fn bind(&mut self, pattern: &Pattern, ty: Option<&Type>) {
        if let PatternKind::Ident {
            name,
            subpattern: None,
            ..
        } = &pattern.kind
        {
            self.bind_one(name, ty.and_then(super::members::declared_owner));
            return;
        }
        let mut collect = IterativeVisitor::new(Binders::default());
        if collect.traverse_pattern(pattern).is_err() {
            self.exhausted = true;
            return;
        }
        let mut seen = verum_common::Set::new();
        for id in collect.into_inner().0 {
            self.declare(&id);
            if seen.insert(id.name.clone()) {
                self.bind_one(&id, None);
            } else {
                self.values.insert(id.name, None);
            }
        }
    }

    fn bind_one(&mut self, id: &Ident, owner: Option<Text>) {
        self.declare(id);
        self.values.insert(
            id.name.clone(),
            Some(Binding {
                name: id.span,
                owner,
            }),
        );
    }

    pub(super) fn statement(&mut self, stmt: &Stmt) {
        match &stmt.kind {
            StmtKind::Let {
                pattern:
                    Pattern {
                        kind:
                            PatternKind::Ident {
                                name,
                                subpattern: None,
                                ..
                            },
                        ..
                    },
                ty: None,
                value:
                    Some(Expr {
                        kind: ExprKind::Record { path, .. },
                        ..
                    }),
            } if self.offset >= stmt.span.end || self.hit(name.span) => {
                self.bind_one(name, Some(super::members::path_name(&path.segments)));
            }
            StmtKind::Let { pattern, ty, .. } | StmtKind::LetElse { pattern, ty, .. }
                if self.offset >= stmt.span.end || self.hit(pattern.span) =>
            {
                self.bind(pattern, ty.as_ref())
            }
            StmtKind::Item(item) if self.offset >= stmt.span.end => {
                if let Some(id) = super::declaration(item) {
                    self.bind_one(id, None);
                }
            }
            _ => {}
        }
    }

    fn arm(&mut self, arms: &[MatchArm], subject: Option<&Expr>) {
        let Some(arm) = arms.iter().find(|arm| self.hit(arm.span)) else {
            return;
        };
        if let Some(subject) = subject {
            self.constructor_at(&arm.pattern, subject);
        }
        self.bind(&arm.pattern, None);
    }

    fn constructor_at(&mut self, mut pattern: &Pattern, subject: &Expr) {
        // Peeling parens and alternatives preserves the expected type. Do
        // not propagate the parent's owner to nested payload patterns.
        while self.hit(pattern.span) {
            match &pattern.kind {
                PatternKind::Variant { path, .. } => {
                    if let Some(id) = path.as_ident()
                        && self.hit(id.span)
                    {
                        self.selected(id, self.constructor(subject, id.as_str()));
                    }
                    return;
                }
                PatternKind::Paren(inner) => pattern = inner,
                PatternKind::Or(choices) => {
                    let Some(next) = choices.iter().find(|p| self.hit(p.span)) else {
                        return;
                    };
                    pattern = next;
                }
                _ => return,
            }
        }
    }

    pub(super) fn expression_bindings(&mut self, expr: &Expr) {
        match &expr.kind {
            ExprKind::Match {
                expr: subject,
                arms,
            } => self.arm(arms, Some(subject)),
            ExprKind::Is {
                expr: subject,
                pattern,
                ..
            } => self.constructor_at(pattern, subject),
            ExprKind::Closure { params, body, .. } => {
                for param in params {
                    if self.hit(param.pattern.span) || self.hit(body.span) {
                        self.bind(&param.pattern, param.ty.as_ref());
                    }
                }
            }
            ExprKind::For { pattern, body, .. } | ExprKind::ForAwait { pattern, body, .. }
                if self.hit(body.span) || self.hit(pattern.span) =>
            {
                self.bind(pattern, None)
            }
            ExprKind::If {
                condition,
                then_branch,
                ..
            } => {
                for clause in &condition.conditions {
                    if let ConditionKind::Let { pattern, value } = clause
                        && (self.hit(pattern.span)
                            || self.hit(then_branch.span)
                            || (self.hit(condition.span) && self.offset >= value.span.end))
                    {
                        self.constructor_at(pattern, value);
                        self.bind(pattern, None);
                    }
                }
            }
            ExprKind::TryRecover { recover, .. } | ExprKind::TryRecoverFinally { recover, .. } => {
                match recover {
                    RecoverBody::MatchArms { arms, .. } => self.arm(arms, None),
                    RecoverBody::Closure { param, body, .. }
                        if self.hit(param.pattern.span) || self.hit(body.span) =>
                    {
                        self.bind(&param.pattern, param.ty.as_ref())
                    }
                    _ => {}
                }
            }
            _ => {}
        }
    }
}
