//! Formatting operands that have a direct VBC conversion in this checked unit.
//! A lexical name is not evidence: shadowed locals can have different receivers.

use verum_ast::visitor::{IterativeCallbacks, IterativeVisitor, VisitControl};
use verum_ast::{Expr, ExprKind, Module, Span};
use verum_common::Set;
use verum_types::Type;
use verum_vbc::{codegen::VbcCodegen, types::TypeId};

#[derive(Default)]
pub(crate) struct CheckedFormatting {
    direct: Set<(Span, Span)>,
}

impl CheckedFormatting {
    /// Only distinct checker variants have a guaranteed scalar identity. Never
    /// infer it from a Named type's leaf, a pointer ABI or a wrapper's payload.
    pub(crate) fn direct_type(ty: &Type) -> bool {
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

    /// Capture only the operands of actual formatting sites. Resolve each
    /// file against its own checker before the sibling checker is discarded.
    pub(crate) fn record(&mut self, module: &Module, direct: impl Fn(Span) -> bool) {
        struct Sites<F> {
            direct: F,
            file: verum_ast::FileId,
            pairs: Set<(Span, Span)>,
        }
        impl<F: Fn(Span) -> bool> IterativeCallbacks for Sites<F> {
            fn enter_expr(&mut self, expr: &Expr) -> VisitControl {
                let operands = match &expr.kind {
                    ExprKind::InterpolatedString { handler, exprs, .. }
                        if handler.as_str() == "f" =>
                    {
                        exprs.as_slice()
                    }
                    ExprKind::Call { func, args, .. }
                        if args.len() == 1
                            && matches!(&func.kind, ExprKind::Path(p)
                            if p.is_single() && VbcCodegen::is_direct_output_builtin(p.last_segment_name())) =>
                    {
                        args.as_slice()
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
                        && (self.direct)(operand.span)
                    {
                        self.pairs.insert((expr.span, operand.span));
                    }
                }
                VisitControl::Descend
            }
        }
        let mut sites = IterativeVisitor::new(Sites {
            direct,
            file: module.file_id,
            pairs: Set::new(),
        });
        for item in &module.items {
            if sites.traverse_item(item).is_err() {
                return;
            }
        }
        let candidates = sites.into_inner().pairs;
        if candidates.is_empty() {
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
                .collect(),
            unique: Set::new(),
        });
        for item in &module.items {
            if spans.traverse_item(item).is_err() {
                return;
            }
        }
        let unique = spans.into_inner().unique;
        self.direct.extend(
            candidates
                .into_iter()
                .filter(|(site, operand)| unique.contains(site) && unique.contains(operand)),
        );
    }

    pub(super) fn is_direct(&self, site: &Expr, operand: &Expr) -> bool {
        self.direct.contains(&(site.span, operand.span))
    }
}
