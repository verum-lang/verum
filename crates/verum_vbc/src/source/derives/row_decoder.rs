//! Expand database row decoders using the driver's own column conversion.
use super::common::{DeriveContext, construct_fields};
use super::{field_access, ident_expr, int_lit};
use verum_ast::decl::TypeDeclBody;
use verum_ast::expr::{Block, Expr, ExprKind};
use verum_ast::ty::{GenericArg, Ident, Type};
use verum_ast::{Span, Stmt};
use verum_common::{Heap, List};

#[derive(Clone, Copy)]
pub(super) enum RowDecoder {
    Mysql,
    Postgres,
}

impl RowDecoder {
    pub(super) fn body(self, ctx: &DeriveContext) -> Block {
        let span = ctx.span;
        let info = &ctx.type_info;
        let row = || ident_expr("row", ctx.type_decl.name.span);
        let arity = self.call(
            "expect_arity",
            None,
            List::from_iter([row(), int_lit(info.fields.len() as i128, span)]),
            span,
        );
        let owner = info.as_path(ctx.type_decl.name.span);
        let constructed = if matches!(ctx.type_decl.body, TypeDeclBody::Unit) {
            Expr::new(ExprKind::Path(owner), ctx.type_decl.span)
        } else {
            let positional = info.is_newtype
                || matches!(
                    ctx.type_decl.body,
                    TypeDeclBody::Tuple(_) | TypeDeclBody::SigmaTuple(_)
                );
            construct_fields(
                owner,
                &info.fields,
                positional,
                ctx.type_decl.span,
                |field| {
                    let mut args =
                        List::from_iter([row(), int_lit(field.index as i128, field.span)]);
                    if matches!(self, Self::Postgres) {
                        args.push(ident_expr("desc", span));
                    }
                    let call =
                        self.call("decode_field", Some(field.ty.clone()), args, field.ty.span);
                    Expr::new(ExprKind::Try(Heap::new(call)), field.span)
                },
            )
        };
        let success = Expr::new(
            ExprKind::Call {
                func: Heap::new(ident_expr("Ok", span)),
                type_args: List::new(),
                args: List::from_iter([constructed]),
            },
            ctx.type_decl.span,
        );
        Block {
            stmts: List::from_iter([Stmt::expr(
                Expr::new(ExprKind::Try(Heap::new(arity)), span),
                true,
            )]),
            expr: Some(Heap::new(success)),
            span,
        }
    }

    fn call(self, helper: &str, field_type: Option<Type>, args: List<Expr>, span: Span) -> Expr {
        let module = match self {
            Self::Mysql => "mysql",
            Self::Postgres => "postgres",
        };
        let owner = ["database", module, "typed_row"]
            .into_iter()
            .fold(ident_expr("core", span), |parent, segment| {
                field_access(parent, segment, span)
            });
        Expr::new(
            ExprKind::MethodCall {
                receiver: Heap::new(owner),
                method: Ident::new(helper, span),
                type_args: field_type.into_iter().map(GenericArg::Type).collect(),
                args,
            },
            span,
        )
    }
}
