//! Operations that need no implicit method in this checked unit.
//! A lexical name is not evidence: shadowed locals can have different receivers.

use verum_ast::visitor::{IterativeCallbacks, IterativeVisitor, VisitControl};
use verum_ast::{Expr, ExprKind, Module, Span};
use std::borrow::Borrow;
use verum_common::{Map, Set};
use verum_types::Type;
use verum_vbc::{codegen::VbcCodegen, types::TypeId};

#[derive(Default)]
pub(crate) struct CheckedOperations {
    direct: Set<(Span, Span)>,
    map_literals: Map<Span, verum_ast::Type>,
}

impl CheckedOperations {
    /// Only distinct checker variants have a guaranteed scalar identity. Never
    /// infer it from a Named type's leaf, a pointer ABI or a wrapper's payload.
    fn direct_type(ty: &Type) -> bool {
        // Refinements preserve the represented value (e.g. Int{>= 0}).
        // Type::base peels only these predicates, never a nominal newtype.
        VbcCodegen::has_direct_text_conversion(match ty.base() {
            Type::Text => TypeId::TEXT,
            Type::Int => TypeId::INT,
            Type::Float => TypeId::FLOAT,
            Type::Bool => TypeId::BOOL,
            Type::Char => TypeId::CHAR,
            _ => return false,
        })
    }

    /// Use only built-in storage or the declared owner of List. In particular,
    /// a nominal type's last component cannot authorize dropping an Index call.
    fn direct_index(mut ty: &Type) -> bool {
        use verum_common::well_known_types::WellKnownType;
        for _ in 0..64 {
            match ty.base() {
                Type::Array { .. } | Type::Slice { .. } | Type::Text | Type::Tuple(_) => return true,
                Type::Reference { inner, .. } | Type::CheckedReference { inner, .. }
                | Type::UnsafeReference { inner, .. } => ty = inner,
                Type::Generic { name, args } if args.len() == 1 => {
                    return name.rsplit_once('.').is_some_and(|(owner, leaf)|
                        WellKnownType::from_declaration(leaf, owner) == Some(WellKnownType::List)
                    );
                }
                _ => return false,
            }
        }
        false
    }

    /// Capture only the operands of actual operator sites. Resolve each
    /// file against its own checker before the sibling checker is discarded.
    pub(crate) fn record<T: Borrow<Type>>(&mut self, module: &Module, lookup: impl Fn(Span) -> Option<T>) {
        struct Sites<F> {
            lookup: F,
            file: verum_ast::FileId,
            pairs: Set<(Span, Span)>,
            maps: Map<Span, verum_ast::Type>,
        }
        impl<T: Borrow<Type>, F: Fn(Span) -> Option<T>> IterativeCallbacks for Sites<F> {
            fn enter_expr(&mut self, expr: &Expr) -> VisitControl {
                if matches!(expr.kind, ExprKind::MapLiteral { .. })
                    && expr.span.file_id == self.file
                    && !expr.span.is_empty()
                    && let Some(ty) = (self.lookup)(expr.span)
                    && let Some(application) = ty.borrow().checked_map_literal_application(expr.span)
                {
                    self.maps.insert(expr.span, application);
                }
                let (operands, test): (&[Expr], fn(&Type) -> bool) = match &expr.kind {
                    ExprKind::Index { expr: base, index } if !matches!(index.kind, ExprKind::Range { .. }) =>
                        (std::slice::from_ref(base.as_ref()), CheckedOperations::direct_index),
                    ExprKind::InterpolatedString { handler, exprs, .. }
                        if handler.as_str() == "f" =>
                    {
                        (exprs.as_slice(), CheckedOperations::direct_type)
                    }
                    ExprKind::Call { func, args, .. }
                        if args.len() == 1
                            && matches!(&func.kind, ExprKind::Path(p)
                            if p.is_single() && VbcCodegen::is_direct_output_builtin(p.last_segment_name())) =>
                    {
                        (args.as_slice(), CheckedOperations::direct_type)
                    }
                    _ => return VisitControl::Descend,
                };
                for operand in operands {
                    if expr.span.file_id == self.file
                        && operand.span.file_id == self.file
                        && !expr.span.is_empty()
                        && !operand.span.is_empty()
                        && !matches!(
                            operand.kind,
                            ExprKind::Literal(_) | ExprKind::InterpolatedString { .. }
                        )
                        && (self.lookup)(operand.span).is_some_and(|ty| test(ty.borrow()))
                    {
                        self.pairs.insert((expr.span, operand.span));
                    }
                }
                VisitControl::Descend
            }
        }
        let mut sites = IterativeVisitor::new(Sites {
            lookup,
            file: module.file_id,
            pairs: Set::new(),
            maps: Map::new(),
        });
        for item in &module.items {
            if sites.traverse_item(item).is_err() {
                return;
            }
        }
        let Sites { pairs: candidates, maps, .. } = sites.into_inner();
        if candidates.is_empty() && maps.is_empty() {
            return;
        }

        // Format specifiers and synthetic adjustments can give several
        // operations the very same span. The type registry is span-indexed,
        // so only a unique operand of a unique site can authorize omission.
        struct Unique {
            pending: Set<Span>,
            unique: Set<Span>,
        }
        impl IterativeCallbacks for Unique {
            fn enter_expr(&mut self, expr: &Expr) -> VisitControl {
                if self.pending.remove(&expr.span) {
                    self.unique.insert(expr.span);
                } else {
                    self.unique.remove(&expr.span);
                }
                VisitControl::Descend
            }
        }
        let mut spans = IterativeVisitor::new(Unique {
            pending: candidates
                .iter()
                .flat_map(|&(site, operand)| [site, operand])
                .chain(maps.keys().copied())
                .collect(),
            unique: Set::new(),
        });
        for item in &module.items {
            if spans.traverse_item(item).is_err() {
                return;
            }
        }
        let unique = spans.into_inner().unique;
        for (span, ty) in maps {
            if unique.contains(&span) {
                self.map_literals.insert(span, ty);
            }
        }
        self.direct.extend(
            candidates
                .into_iter()
                .filter(|(site, operand)| unique.contains(site) && unique.contains(operand)),
        );
    }

    pub(super) fn has_checked_map(&self, span: Span) -> bool {
        self.map_literals.contains_key(&span)
    }

    pub(crate) fn into_map_literals(self) -> Map<Span, verum_ast::Type> {
        self.map_literals
    }

    pub(super) fn is_direct(&self, site: &Expr, operand: &Expr) -> bool {
        self.direct.contains(&(site.span, operand.span))
    }
}
