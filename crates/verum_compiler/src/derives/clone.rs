//! Generate the canonical Clone implementation from the nominal constructors.

use super::common::{
    DeriveContext, FieldInfo, VariantInfo, borrow, component_conditions, protocol_bound, reference,
};
use super::{DeriveMacro, DeriveResult, ident_expr, method_call, self_ref};
use verum_ast::decl::{Item, ItemKind, TypeDeclBody, Visibility};
use verum_ast::expr::{Block, Expr, ExprKind, FieldInit};
use verum_ast::pattern::MatchArm;
use verum_ast::ty::{
    GenericArg, GenericParam, GenericParamKind, Ident, Path, PathSegment, Type, TypeKind,
};
use verum_ast::{Span, Stmt};
use verum_common::{Heap, List};

const CLONE: &str = "core.base.protocols.Clone";

/// Derive Clone by invoking each stored component's protocol implementation.
pub struct DeriveClone;

impl DeriveMacro for DeriveClone {
    fn name(&self) -> &'static str {
        "Clone"
    }

    fn protocol_name(&self) -> &'static str {
        "Clone"
    }

    fn expand(&self, ctx: &DeriveContext) -> DeriveResult<Item> {
        let span = ctx.span;
        let info = &ctx.type_info;
        let helper = format!(
            "$clone_field_{}_{}_{}",
            info.name,
            span.file_id.raw(),
            span.start
        );
        let owner = info.as_path(span);
        let expression = if info.is_enum {
            Expr::new(
                ExprKind::Match {
                    expr: Heap::new(self_ref(span)),
                    arms: info
                        .variants
                        .iter()
                        .map(|variant| clone_variant(&info.name, variant, &helper))
                        .collect(),
                },
                span,
            )
        } else if matches!(&ctx.type_decl.body, TypeDeclBody::Unit) {
            Expr::new(ExprKind::Path(owner), span)
        } else {
            let positional = info.is_newtype
                || matches!(
                    &ctx.type_decl.body,
                    TypeDeclBody::Tuple(_) | TypeDeclBody::SigmaTuple(_)
                );
            construct(owner, &info.fields, positional, span, |field| {
                clone_field(&helper, field, borrow(field.access_on_self(field.span)))
            })
        };
        let has_fields = !info.fields.is_empty()
            || info
                .variants
                .iter()
                .any(|variant| !variant.fields.is_empty());
        let body = Block {
            stmts: has_fields
                .then(|| field_cloner(ctx, &helper))
                .into_iter()
                .collect(),
            expr: Some(Heap::new(expression)),
            span,
        };
        let method = ctx.method(
            "clone",
            List::from_iter([ctx.self_ref_param(span)]),
            DeriveContext::self_type(span),
            body,
            span,
        );
        Ok(ctx.generate_impl_inner(
            CLONE,
            List::from_iter([method]),
            component_conditions(ctx, CLONE, |ty| ty),
            span,
        ))
    }

    fn doc_comment(&self) -> &'static str {
        "Clones each stored component using its declared Clone implementation."
    }
}

/// The generic call requires a canonical witness even when the field also has
/// an inherent method named clone. Each call retains its own source span.
fn clone_field(helper: &str, field: &FieldInfo, borrowed: Expr) -> Expr {
    let span = field.ty.span;
    Expr::new(
        ExprKind::Call {
            func: Heap::new(ident_expr(helper, span)),
            type_args: List::from_iter([GenericArg::Type(field.ty.clone())]),
            args: List::from_iter([borrowed]),
        },
        span,
    )
}

fn field_cloner(ctx: &DeriveContext, name: &str) -> Stmt {
    let span = ctx.span;
    let member = Ident::new("Member", span);
    let ty = Type::new(TypeKind::Path(Path::single(member.clone())), span);
    let body = Block {
        stmts: List::new(),
        expr: Some(Heap::new(method_call(
            ident_expr("member", span),
            "clone",
            List::new(),
            span,
        ))),
        span,
    };
    let mut function = ctx.method(
        name,
        List::from_iter([ctx.param("member", reference(ty.clone(), span), span)]),
        ty,
        body,
        span,
    );
    function.visibility = Visibility::Private;
    function.generics.push(GenericParam {
        kind: GenericParamKind::Type {
            name: member,
            default: None,
            bounds: List::from_iter([protocol_bound(CLONE, span)]),
        },
        is_implicit: false,
        span,
    });
    Stmt::item(Item::new(ItemKind::Function(function), span))
}

fn construct(
    path: Path,
    fields: &[FieldInfo],
    positional: bool,
    span: Span,
    mut value: impl FnMut(&FieldInfo) -> Expr,
) -> Expr {
    let kind = if positional {
        ExprKind::Call {
            func: Heap::new(Expr::new(ExprKind::Path(path), span)),
            type_args: List::new(),
            args: fields.iter().map(value).collect(),
        }
    } else {
        ExprKind::Record {
            path,
            fields: fields
                .iter()
                .map(|field| FieldInit {
                    attributes: List::new(),
                    name: field.ident(field.span),
                    value: Some(value(field)),
                    span: field.span,
                })
                .collect(),
            base: None,
        }
    };
    Expr::new(kind, span)
}

fn clone_variant(owner: &str, variant: &VariantInfo, helper: &str) -> MatchArm {
    let span = variant.span;
    let (pattern, names) = variant.binding_pattern(owner, "$member");
    let path = Path::new(
        List::from_iter([
            PathSegment::Name(Ident::new(owner, span)),
            PathSegment::Name(variant.ident(span)),
        ]),
        span,
    );
    let body = if variant.is_unit {
        Expr::new(ExprKind::Path(path), span)
    } else {
        construct(path, &variant.fields, variant.is_tuple, span, |field| {
            let binding = &names[field.index];
            clone_field(helper, field, ident_expr(binding.as_str(), binding.span))
        })
    };
    MatchArm::new(pattern, None, Heap::new(body), span)
}

#[cfg(test)]
#[path = "../../tests/unit/clone_registry.rs"]
pub(crate) mod tests;
