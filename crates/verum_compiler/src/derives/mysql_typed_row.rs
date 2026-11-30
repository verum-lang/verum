//! Derive the Mysql row protocol from a record's declared field order and types.

use super::common::{DeriveContext, DeriveError};
use super::row_decoder::RowDecoder;
use super::{DeriveMacro, DeriveResult};
use verum_ast::Span;
use verum_ast::decl::{FunctionDecl, FunctionParam, FunctionParamKind, Item, Visibility};
use verum_ast::expr::Block;
use verum_ast::pattern::{Pattern, PatternKind};
use verum_ast::ty::{GenericArg, Ident, Path, PathSegment, Type, TypeKind};
use verum_common::{Heap, List, Maybe, Text};

/// `@derive(MysqlTypedRow)` macro implementation.
pub struct DeriveMysqlTypedRow;

impl DeriveMacro for DeriveMysqlTypedRow {
    fn name(&self) -> &'static str {
        "MysqlTypedRow"
    }

    fn protocol_name(&self) -> &'static str {
        "MysqlTypedRow"
    }

    fn expand(&self, ctx: &DeriveContext) -> DeriveResult<Item> {
        let span = ctx.span;
        let type_info = &ctx.type_info;

        if type_info.is_enum {
            return Err(DeriveError::UnsupportedTypeKind {
                kind: Text::from("enum"),
                hint: Text::from(
                    "Cannot derive MysqlTypedRow for sum types — they need a \
                     hand-rolled impl that picks a discriminator column. \
                     Implement MysqlTypedRow manually.",
                ),
                span,
            });
        }

        let body = RowDecoder::Mysql.body(ctx);
        let method = self.create_from_mysql_row_method(ctx, body, span);
        Ok(ctx.generate_impl_with_field_bounds(
            "core.database.mysql.typed_row.MysqlTypedRow",
            List::from(vec![method]),
            span,
        ))
    }

    fn doc_comment(&self) -> &'static str {
        "Auto-generated MysqlTypedRow implementation — positional column \
         decode via `core.database.mysql.typed_row.decode_field`."
    }
}

impl DeriveMysqlTypedRow {
    /// `fn from_mysql_row(row: &[RowValue]) -> Result<Self, DbError>`
    fn create_from_mysql_row_method(
        &self,
        ctx: &DeriveContext,
        body: Block,
        span: Span,
    ) -> FunctionDecl {
        let cell = self.qualified_type(
            &["core", "database", "mysql", "binlog_rows", "RowValue"],
            span,
        );
        let row_ty = self.ref_type(Type::new(TypeKind::Slice(Heap::new(cell)), span));
        let return_ty = self.generic_type(
            "Result",
            vec![
                DeriveContext::self_type(span),
                self.qualified_type(
                    &[
                        "core",
                        "database",
                        "common",
                        "error",
                        "DbError",
                    ],
                    span,
                ),
            ],
            span,
        );

        let row_param = self.param("row", row_ty, span);

        ctx.method(
            "from_mysql_row",
            List::from(vec![row_param]),
            return_ty,
            body,
            span,
        )
    }

    fn param(&self, name: &str, ty: Type, span: Span) -> FunctionParam {
        FunctionParam::new(
            FunctionParamKind::Regular {
                pattern: Pattern::new(
                    PatternKind::Ident {
                        by_ref: false,
                        name: Ident::new(name, span),
                        mutable: false,
                        subpattern: Maybe::None,
                    },
                    span,
                ),
                ty,
                default_value: Maybe::None,
            },
            span,
        )
    }

    // ------------------------------------------------------------------
    // Type-construction helpers
    // ------------------------------------------------------------------

    fn ref_type(&self, inner: Type) -> Type {
        let span = inner.span;
        Type::new(
            TypeKind::Reference {
                mutable: false,
                inner: Heap::new(inner),
            },
            span,
        )
    }

    fn generic_type(&self, base_name: &str, args: Vec<Type>, span: Span) -> Type {
        let base = Type::new(
            TypeKind::Path(Path::single(Ident::new(base_name, span))),
            span,
        );
        let generic_args: Vec<GenericArg> = args.into_iter().map(GenericArg::Type).collect();
        Type::new(
            TypeKind::Generic {
                base: Heap::new(base),
                args: List::from(generic_args),
            },
            span,
        )
    }

    fn qualified_type(&self, segments: &[&str], span: Span) -> Type {
        let path_segments: Vec<PathSegment> = segments
            .iter()
            .map(|s| PathSegment::Name(Ident::new(*s, span)))
            .collect();
        Type::new(
            TypeKind::Path(Path::new(List::from(path_segments), span)),
            span,
        )
    }
}

#[allow(dead_code)]
const _: Option<Visibility> = None;

#[cfg(test)]
mod tests {
    use super::*;
    use verum_ast::decl::{RecordField, TypeDecl, TypeDeclBody, Visibility};

    fn make_record_decl(name: &str, fields: Vec<(&str, &str)>) -> TypeDecl {
        let span = Span::default();
        let record_fields: Vec<RecordField> = fields
            .into_iter()
            .map(|(fname, fty)| RecordField {
                attributes: List::new(),
                visibility: Visibility::Public,
                name: Ident::new(fname, span),
                ty: Type::new(
                    TypeKind::Path(Path::single(Ident::new(fty, span))),
                    span,
                ),
                default_value: Maybe::None,
                bit_spec: Maybe::None,
                span,
            })
            .collect();
        TypeDecl {
            value_params: List::new(),
            visibility: Visibility::Public,
            name: Ident::new(name, span),
            generics: List::new(),
            attributes: List::new(),
            body: TypeDeclBody::Record(List::from(record_fields)),
            resource_modifier: None,
            generic_where_clause: None,
            meta_where_clause: None,
            span,
        }
    }

    #[test]
    fn record_two_fields_compiles() {
        let decl = make_record_decl("Pair", vec![("first", "Int"), ("second", "Text")]);
        let ctx = DeriveContext::from_type_decl(&decl, Span::default()).unwrap();
        let item = DeriveMysqlTypedRow.expand(&ctx).expect("expand should succeed");
        match item.kind {
            verum_ast::decl::ItemKind::Impl(_) => {}
            other => panic!("expected ItemKind::Impl, got {:?}", other),
        }
    }

    #[test]
    fn enum_rejected() {
        let span = Span::default();
        let decl = TypeDecl {
            value_params: List::new(),
            visibility: Visibility::Public,
            name: Ident::new("Tag", span),
            generics: List::new(),
            attributes: List::new(),
            body: TypeDeclBody::Variant(List::from(vec![verum_ast::decl::Variant::new(
                Ident::new("A", span),
                Maybe::None,
                span,
            )])),
            resource_modifier: None,
            generic_where_clause: None,
            meta_where_clause: None,
            span,
        };
        let ctx = DeriveContext::from_type_decl(&decl, Span::default()).unwrap();
        let err = DeriveMysqlTypedRow.expand(&ctx).expect_err("enum rejected");
        match err {
            DeriveError::UnsupportedTypeKind { kind, .. } => {
                assert_eq!(kind.as_str(), "enum");
            }
            other => panic!("expected UnsupportedTypeKind, got {:?}", other),
        }
    }

    #[test]
    fn newtype_compiles() {
        let span = Span::default();
        let inner = Type::new(
            TypeKind::Path(Path::single(Ident::new("Int", span))),
            span,
        );
        let decl = TypeDecl {
            value_params: List::new(),
            visibility: Visibility::Public,
            name: Ident::new("UserId", span),
            generics: List::new(),
            attributes: List::new(),
            body: TypeDeclBody::Newtype(inner),
            resource_modifier: None,
            generic_where_clause: None,
            meta_where_clause: None,
            span,
        };
        let ctx = DeriveContext::from_type_decl(&decl, Span::default()).unwrap();
        let item = DeriveMysqlTypedRow.expand(&ctx).expect("newtype expand");
        match item.kind {
            verum_ast::decl::ItemKind::Impl(_) => {}
            other => panic!("expected Impl, got {:?}", other),
        }
    }
}
