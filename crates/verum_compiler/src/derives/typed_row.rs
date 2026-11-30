//! Derive the Postgres row protocol from a record's declared field order and types.

use super::common::{DeriveContext, DeriveError};
use super::row_decoder::RowDecoder;
use super::{DeriveMacro, DeriveResult};
use verum_ast::Span;
use verum_ast::decl::{FunctionDecl, FunctionParam, FunctionParamKind, Item, Visibility};
use verum_ast::expr::Block;
use verum_ast::pattern::{Pattern, PatternKind};
use verum_ast::ty::{GenericArg, Ident, Path, PathSegment, Type, TypeKind};
use verum_common::{Heap, List, Maybe, Text};

/// `@derive(TypedRow)` macro implementation.
pub struct DeriveTypedRow;

impl DeriveMacro for DeriveTypedRow {
    fn name(&self) -> &'static str {
        "TypedRow"
    }

    fn protocol_name(&self) -> &'static str {
        "TypedRow"
    }

    fn expand(&self, ctx: &DeriveContext) -> DeriveResult<Item> {
        let span = ctx.span;
        let type_info = &ctx.type_info;

        // Sum types (enums) — runtime-discriminated, can't be
        // derived generically. The caller picks a tag column +
        // hand-writes the impl.
        if type_info.is_enum {
            return Err(DeriveError::UnsupportedTypeKind {
                kind: Text::from("enum"),
                hint: Text::from(
                    "Cannot derive TypedRow for sum types — they need a \
                     hand-rolled impl that picks a discriminator column. \
                     Implement TypedRow manually.",
                ),
                span,
            });
        }

        let body = RowDecoder::Postgres.body(ctx);
        let method = self.create_from_typed_row_method(ctx, body, span);
        // `generate_impl_with_field_bounds` auto-emits
        // `where T: TypedRow` for every type-param T appearing in
        // any field. Without it, generic records like
        // `type Container<T> is { val: T }` would generate a body
        // that calls `decode_field<T>` with no `T: TypedRow`
        // proof, failing type resolution. The bound is no-op for
        // non-generic types (bypasses the where clause emission).
        Ok(ctx.generate_impl_with_field_bounds(
            "core.database.postgres.typed_row.TypedRow",
            List::from(vec![method]),
            span,
        ))
    }

    fn doc_comment(&self) -> &'static str {
        "Auto-generated TypedRow implementation — positional column decode \
         via `core.database.postgres.typed_row.decode_field`."
    }
}

impl DeriveTypedRow {
    /// `fn from_typed_row(row: &[TypedValue], desc: &Maybe<RowDescription>)
    ///     -> Result<Self, DbError>`
    fn create_from_typed_row_method(
        &self,
        ctx: &DeriveContext,
        body: Block,
        span: Span,
    ) -> FunctionDecl {
        let cell = self.qualified_type(
            &["core", "database", "postgres", "wire", "typed", "TypedValue"],
            span,
        );
        let row_ty = self.ref_type(Type::new(TypeKind::Slice(Heap::new(cell)), span));
        let desc_ty = self.ref_type(self.generic_type(
            "Maybe",
            vec![self.qualified_type(
                &[
                    "core",
                    "database",
                    "postgres",
                    "wire",
                    "backend",
                    "RowDescription",
                ],
                span,
            )],
            span,
        ));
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
        let desc_param = self.param("desc", desc_ty, span);

        ctx.method(
            "from_typed_row",
            List::from(vec![row_param, desc_param]),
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

// ----------------------------------------------------------------------
// Suppress unused-import warnings on `Visibility` — the type is only
// referenced through the `ctx.method` helper today, but the import is
// load-bearing for future fields (e.g. private impls under
// `Visibility::Private`).
// ----------------------------------------------------------------------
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
        let derive = DeriveTypedRow;
        let item = derive.expand(&ctx).expect("expand should succeed");
        // Smoke check: result is an Impl item.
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
        let derive = DeriveTypedRow;
        let err = derive.expand(&ctx).expect_err("enum should be rejected");
        match err {
            DeriveError::UnsupportedTypeKind { kind, .. } => {
                assert_eq!(kind.as_str(), "enum");
            }
            other => panic!("expected UnsupportedTypeKind, got {:?}", other),
        }
    }

    /// Generic record `Foo<T> { val: T }` should auto-emit
    /// `where T: TypedRow` on the impl. We verify by inspecting
    /// the generated impl's generic_where_clause.
    #[test]
    fn generic_record_emits_field_bound() {
        use verum_ast::ty::{GenericParam, GenericParamKind, TypeBoundKind, WherePredicateKind};

        let span = Span::default();
        let t_param = GenericParam {
            kind: GenericParamKind::Type {
                name: Ident::new("T", span),
                bounds: List::new(),
                default: Maybe::None,
            },
            is_implicit: false,
            span,
        };
        let val_field = RecordField {
            attributes: List::new(),
            visibility: Visibility::Public,
            name: Ident::new("val", span),
            ty: Type::new(
                TypeKind::Path(Path::single(Ident::new("T", span))),
                span,
            ),
            default_value: Maybe::None,
            bit_spec: Maybe::None,
            span,
        };
        let decl = TypeDecl {
            value_params: List::new(),
            visibility: Visibility::Public,
            name: Ident::new("Container", span),
            generics: List::from(vec![t_param]),
            attributes: List::new(),
            body: TypeDeclBody::Record(List::from(vec![val_field])),
            resource_modifier: None,
            generic_where_clause: None,
            meta_where_clause: None,
            span,
        };
        let ctx = DeriveContext::from_type_decl(&decl, span).unwrap();
        let item = DeriveTypedRow.expand(&ctx).unwrap();
        let impl_decl = match item.kind {
            verum_ast::decl::ItemKind::Impl(i) => i,
            other => panic!("expected Impl, got {:?}", other),
        };
        let where_clause = match impl_decl.generic_where_clause {
            Maybe::Some(wc) => wc,
            Maybe::None => panic!("expected auto-emitted where clause"),
        };
        assert_eq!(where_clause.predicates.len(), 1, "one predicate per used T");
        let pred = where_clause.predicates.iter().next().unwrap();
        match &pred.kind {
            WherePredicateKind::Type { ty, bounds } => {
                if let TypeKind::Path(p) = &ty.kind {
                    assert_eq!(p.last_segment_name(), "T");
                } else {
                    panic!("expected Path type in predicate");
                }
                assert_eq!(bounds.len(), 1);
                let b = bounds.iter().next().unwrap();
                if let TypeBoundKind::Protocol(p) = &b.kind {
                    assert_eq!(p.last_segment_name(), "TypedRow");
                } else {
                    panic!("expected Protocol bound");
                }
            }
            other => panic!("expected Type predicate, got {:?}", other),
        }
    }

    /// Non-generic record gets no auto where-clause — the
    /// optimisation that the bound inference is no-op on
    /// `generics.is_empty()` shapes.
    #[test]
    fn non_generic_record_no_where_clause() {
        let decl = make_record_decl("Plain", vec![("a", "Int")]);
        let ctx = DeriveContext::from_type_decl(&decl, Span::default()).unwrap();
        let item = DeriveTypedRow.expand(&ctx).unwrap();
        let impl_decl = match item.kind {
            verum_ast::decl::ItemKind::Impl(i) => i,
            other => panic!("expected Impl, got {:?}", other),
        };
        match impl_decl.generic_where_clause {
            Maybe::None => {} // expected
            Maybe::Some(wc) => panic!("non-generic shouldn't emit where, got {} predicates", wc.predicates.len()),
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
        let derive = DeriveTypedRow;
        let item = derive.expand(&ctx).expect("newtype expand should succeed");
        match item.kind {
            verum_ast::decl::ItemKind::Impl(_) => {}
            other => panic!("expected ItemKind::Impl, got {:?}", other),
        }
    }
}
