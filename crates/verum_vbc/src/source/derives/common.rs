//! Common types and utilities for derive macros
//!
//! This module provides shared infrastructure for all derive implementations:
//! - TypeInfo: Extracted information about the type being derived
//! - DeriveField: Information about struct/record fields
//! - VariantInfo: Information about enum/variant cases
//! - DeriveContext: Complete context for derive expansion
//! - DeriveError: Error types for derive failures

use verum_ast::decl::{
    FunctionBody, FunctionDecl, FunctionParam, FunctionParamKind, ImplDecl, ImplItem, ImplItemKind,
    ImplKind, Item, ItemKind, RecordField, TypeDecl, TypeDeclBody, Variant, VariantData,
    Visibility,
};
use verum_ast::expr::{Block, Expr, ExprKind, FieldInit};
use verum_ast::pattern::{FieldPattern, Pattern, PatternKind, VariantPatternData};
use verum_ast::ty::{
    GenericParam, GenericParamKind, Ident, Path, PathSegment, Type, TypeBound, TypeBoundKind,
    TypeKind, WhereClause, WherePredicate, WherePredicateKind,
};
use verum_ast::{Span, UnOp};
use verum_common::{Heap, List, Text};

pub(super) fn construct_fields(
    path: Path,
    fields: &[DeriveField],
    positional: bool,
    span: Span,
    mut value: impl FnMut(&DeriveField) -> Expr,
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

/// Walk `ty` collecting any path-segment whose name matches a
/// declared generic type-param (`param_names`). Recurses into
/// generic args + reference / pointer inners. Used by
/// `DeriveContext::generate_impl_with_field_bounds` to drive
/// auto-bound emission. Conservative: unknown TypeKind variants
/// (Function / Tuple / SigmaTuple / etc) are skipped — adding them
/// is purely additive.
pub(crate) fn collect_type_params(
    ty: &Type,
    param_names: &std::collections::HashSet<Text>,
    out: &mut std::collections::BTreeSet<Text>,
) {
    match &ty.kind {
        TypeKind::Path(path) => {
            // A bare `T` is a single-segment path whose ident matches
            // a declared param. Multi-segment paths are foreign types
            // (e.g. `core.foo.Bar`) and don't contribute.
            if path.segments.len() == 1 {
                if let PathSegment::Name(ident) = &path.segments[0] {
                    if param_names.contains(&ident.name) {
                        out.insert(ident.name.clone());
                    }
                }
            }
        }
        TypeKind::Generic { base, args } => {
            collect_type_params(base, param_names, out);
            for arg in args.iter() {
                if let verum_ast::ty::GenericArg::Type(inner) = arg {
                    collect_type_params(inner, param_names, out);
                }
            }
        }
        TypeKind::Reference { inner, .. }
        | TypeKind::CheckedReference { inner, .. }
        | TypeKind::UnsafeReference { inner, .. }
        | TypeKind::Pointer { inner, .. }
        | TypeKind::VolatilePointer { inner, .. } => {
            collect_type_params(inner, param_names, out);
        }
        _ => {} // Other shapes don't carry naked type-params today.
    }
}

/// Helper to create a Path from a dot-separated string like "Foo.Bar"
pub fn path_from_str(s: &str, span: Span) -> Path {
    let segments: Vec<PathSegment> = s
        .split('.')
        .map(|part| PathSegment::Name(Ident::new(part, span)))
        .collect();
    Path::new(segments.into(), span)
}

/// Publish the protocol requirements of the stored components at their source
/// locations. An implementation for a wrapper can have different bounds
/// from an implementation for the type argument inside it.
pub(super) fn component_conditions(
    ctx: &DeriveContext,
    condition: impl Fn(&DeriveField) -> WherePredicate,
) -> Option<WhereClause> {
    let info = &ctx.type_info;
    let mut predicates = ctx
        .type_decl
        .generic_where_clause
        .as_ref()
        .map(|clause| clause.predicates.clone())
        .unwrap_or_default();
    for field in info
        .fields
        .iter()
        .chain(info.variants.iter().flat_map(|variant| &variant.fields))
    {
        predicates.push(condition(field));
    }
    (!predicates.is_empty()).then(|| WhereClause::new(predicates, ctx.span))
}

/// The value carrier of an inline subset. Preserve every nominal and nested type.
pub(super) fn refinement_carrier(mut ty: &Type) -> &Type {
    while let TypeKind::Refined { base, .. } = &ty.kind {
        ty = base;
    }
    ty
}

pub(super) fn field_obligation(ty: Type, protocol: &str) -> WherePredicate {
    let span = ty.span;
    WherePredicate {
        kind: WherePredicateKind::Type {
            ty,
            bounds: List::from_iter([protocol_bound(protocol, span)]),
        },
        span,
    }
}

pub(super) fn protocol_bound(protocol: &str, span: Span) -> TypeBound {
    TypeBound {
        kind: TypeBoundKind::Protocol(path_from_str(protocol, span)),
        span,
    }
}

pub(super) fn reference(ty: Type, span: Span) -> Type {
    Type::new(
        TypeKind::Reference {
            mutable: false,
            inner: Heap::new(ty),
        },
        span,
    )
}

pub(super) fn borrow(value: Expr) -> Expr {
    let span = value.span;
    Expr::new(
        ExprKind::Unary {
            op: UnOp::Ref,
            expr: Heap::new(value),
        },
        span,
    )
}

/// Keep the source access policy, including protected and internal, intact
/// until a derive has finished inspecting the declaration.
pub type FieldInfo = crate::source::reflection::FieldInfo<Visibility>;

/// The shared reflection data and the syntax needed to emit new code have
/// different lifetimes. Keep the AST payload out of the reflected record.
#[derive(Debug, Clone, PartialEq)]
pub struct DeriveField {
    /// Reflection data retained for the source field.
    pub info: FieldInfo,
    /// Original type syntax, including any refinement.
    pub ty: Type,
    /// Tuple members require a numeric projection.
    pub is_positional: bool,
    /// Initializer used by builders and default generation.
    pub default_value: verum_common::Maybe<Expr>,
}

impl std::ops::Deref for DeriveField {
    type Target = FieldInfo;

    fn deref(&self) -> &Self::Target {
        &self.info
    }
}

fn documentation(attributes: &[verum_ast::Attribute]) -> Option<Text> {
    let lines: List<_> = attributes.iter().filter(|attr| attr.is_named("doc"))
        .filter_map(|attr| {
            let ExprKind::Literal(lit) = &attr.args.as_ref()?.first()?.kind else { return None; };
            let verum_ast::LiteralKind::Text(line) = &lit.kind else { return None; };
            Some(line.as_str())
        }).collect();
    (!lines.is_empty()).then(|| lines.join("\n").into())
}

impl DeriveField {
    /// Preserve the declared type, visibility, attributes and source location.
    pub fn from_record_field(field: &RecordField, index: usize) -> Self {
        let mut info = FieldInfo::from_type(
            field.name.name.clone(), &field.ty, index as i64, field.visibility.clone(),
        );
        info.attributes = field.attributes.clone();
        info.doc = documentation(&field.attributes);
        info.span = field.span;
        Self {
            info,
            ty: field.ty.clone(),
            is_positional: false,
            default_value: field.default_value.clone(),
        }
    }

    fn positional(ty: &Type, index: usize, span: Span) -> Self {
        let mut info = FieldInfo::from_type(index.to_string().into(), ty, index as i64, Visibility::Private);
        info.span = span;
        Self {
            info,
            ty: ty.clone(),
            is_positional: true,
            default_value: None,
        }
    }

    /// True iff the field's declared type is `Bool`.
    pub fn is_bool(&self) -> bool {
        match &self.ty.kind {
            verum_ast::ty::TypeKind::Path(path) => path.last_segment_name() == "Bool",
            _ => false,
        }
    }

    /// True iff the declared type is `List<...>`.
    pub fn is_list(&self) -> bool {
        match &self.ty.kind {
            verum_ast::ty::TypeKind::Path(path) => path.last_segment_name() == "List",
            _ => false,
        }
    }

    /// True iff the declared type is `Maybe<...>`.
    pub fn is_maybe(&self) -> bool {
        match &self.ty.kind {
            verum_ast::ty::TypeKind::Path(path) => path.last_segment_name() == "Maybe",
            _ => false,
        }
    }

    /// Check if this field is required (no default value for @builder)
    pub fn is_required(&self) -> bool {
        self.default_value.is_none()
    }

    /// Get the field as an identifier
    pub fn ident(&self, span: Span) -> Ident {
        Ident::new(self.name.as_str(), span)
    }

    /// Create a field access expression on self
    pub fn access_on_self(&self, span: Span) -> Expr {
        self.project(super::self_ref(span), span)
    }

    /// Create a field access expression on other
    pub fn access_on_other(&self, span: Span) -> Expr {
        self.project(super::ident_expr("other", span), span)
    }

    fn project(&self, receiver: Expr, span: Span) -> Expr {
        if self.is_positional {
            let index = u32::try_from(self.index).expect("tuple fields fit in a source span");
            Expr::new(
                ExprKind::TupleIndex {
                    expr: Box::new(receiver),
                    index,
                },
                span,
            )
        } else {
            super::field_access(receiver, self.name.as_str(), span)
        }
    }
}

/// The variant record is shared. Only its field payload carries codegen syntax.
pub type VariantInfo = crate::source::reflection::VariantInfo<DeriveField>;

impl VariantInfo {
    /// Retain the constructor's payload shape and declaration order.
    pub fn from_variant(variant: &Variant, index: usize) -> Self {
        use crate::source::reflection::VariantKind;
        let (kind, fields) = match &variant.data {
            None => (VariantKind::Unit, List::new()),
            Some(VariantData::Tuple(types)) => (
                VariantKind::Tuple,
                types.iter().enumerate().map(|(i, ty)| DeriveField::positional(ty, i, ty.span)).collect(),
            ),
            Some(VariantData::Record(fields)) => (
                VariantKind::Struct,
                fields.iter().enumerate().map(|(i, f)| DeriveField::from_record_field(f, i)).collect(),
            ),
        };
        Self {
            name: variant.name.name.clone(),
            index: index as i64,
            kind,
            fields,
            attributes: variant.attributes.clone(),
            doc: documentation(&variant.attributes),
            span: variant.span,
        }
    }

    /// Bind the payload fields of this constructor in their declared order.
    pub(super) fn binding_pattern(&self, owner: &str, prefix: &str) -> (Pattern, List<Ident>) {
        let span = self.span;
        let path = Path::new(
            List::from_iter([
                PathSegment::Name(Ident::new(owner, span)),
                PathSegment::Name(self.ident(span)),
            ]),
            span,
        );
        let names: List<_> = self
            .fields
            .iter()
            .enumerate()
            .map(|(i, field)| Ident::new(format!("{prefix}{i}"), field.ty.span))
            .collect();
        let binder = |name: &Ident| Pattern::ident(name.clone(), false, name.span);
        let data = if self.is_unit() {
            None
        } else if self.is_tuple() {
            Some(VariantPatternData::Tuple(
                names.iter().map(binder).collect(),
            ))
        } else {
            Some(VariantPatternData::Record {
                fields: self
                    .fields
                    .iter()
                    .zip(&names)
                    .map(|(field, name)| FieldPattern {
                        name: field.ident(field.span),
                        pattern: Some(binder(name)),
                        span: field.span,
                    })
                    .collect(),
                rest: false,
            })
        };
        (
            Pattern::new(PatternKind::Variant { path, data }, span),
            names,
        )
    }

    /// Get the variant as an identifier
    pub fn ident(&self, span: Span) -> Ident {
        Ident::new(self.name.as_str(), span)
    }
}

/// Complete type information for derive expansion
#[derive(Debug, Clone)]
pub struct TypeInfo {
    /// Type name
    pub name: Text,
    /// Generic parameters
    pub generics: List<GenericParam>,
    /// Fields (for struct/record types)
    pub fields: List<DeriveField>,
    /// Variants (for enum types)
    pub variants: List<VariantInfo>,
    /// Whether this is an enum
    pub is_enum: bool,
    /// Whether this is a newtype (single-field wrapper)
    pub is_newtype: bool,
    /// Whether this is a refinement type
    pub is_refinement: bool,
    /// Source span
    pub span: Span,
}

impl TypeInfo {
    /// Extract type info from a TypeDecl
    pub fn from_type_decl(decl: &TypeDecl) -> Result<Self, DeriveError> {
        let name = Text::from(decl.name.as_str());
        let generics = List::from(decl.generics.clone());
        let span = decl.span;

        match &decl.body {
            TypeDeclBody::Record(fields) => {
                let field_infos: List<DeriveField> = fields
                    .iter()
                    .enumerate()
                    .map(|(i, f)| DeriveField::from_record_field(f, i))
                    .collect();

                Ok(Self {
                    name,
                    generics,
                    fields: field_infos,
                    variants: List::new(),
                    is_enum: false,
                    is_newtype: false,
                    is_refinement: false,
                    span,
                })
            }
            TypeDeclBody::Variant(variants) => {
                let variant_infos: List<VariantInfo> = variants
                    .iter()
                    .enumerate()
                    .map(|(i, v)| VariantInfo::from_variant(v, i))
                    .collect();

                Ok(Self {
                    name,
                    generics,
                    fields: List::new(),
                    variants: variant_infos,
                    is_enum: true,
                    is_newtype: false,
                    is_refinement: false,
                    span,
                })
            }
            TypeDeclBody::Newtype(inner_type) => Ok(Self {
                name,
                generics,
                fields: List::from_iter([DeriveField::positional(inner_type, 0, span)]),
                variants: List::new(),
                is_enum: false,
                is_newtype: true,
                is_refinement: false,
                span,
            }),
            TypeDeclBody::Alias(_) => Err(DeriveError::UnsupportedTypeKind {
                kind: Text::from("type alias"),
                hint: Text::from(
                    "Cannot derive for type aliases. Use the underlying type instead.",
                ),
                span,
            }),
            TypeDeclBody::Protocol(_) => Err(DeriveError::UnsupportedTypeKind {
                kind: Text::from("protocol"),
                hint: Text::from(
                    "Cannot derive for protocols. Protocols define interfaces, not data.",
                ),
                span,
            }),
            TypeDeclBody::Tuple(types) | TypeDeclBody::SigmaTuple(types) => {
                let field_infos: List<DeriveField> = types
                    .iter()
                    .enumerate()
                    .map(|(i, ty)| DeriveField::positional(ty, i, span))
                    .collect();

                Ok(Self {
                    name,
                    generics,
                    fields: field_infos,
                    variants: List::new(),
                    is_enum: false,
                    is_newtype: false,
                    is_refinement: false,
                    span,
                })
            }
            TypeDeclBody::Unit => Ok(Self {
                name,
                generics,
                fields: List::new(),
                variants: List::new(),
                is_enum: false,
                is_newtype: false,
                is_refinement: false,
                span,
            }),
            // Inductive/Coinductive types treated like sum types for derive purposes
            TypeDeclBody::Inductive(variants) => {
                let variant_infos: List<VariantInfo> = variants
                    .iter()
                    .enumerate()
                    .map(|(i, v)| VariantInfo::from_variant(v, i))
                    .collect();

                Ok(Self {
                    name,
                    generics,
                    fields: List::new(),
                    variants: variant_infos,
                    is_enum: true,
                    is_newtype: false,
                    is_refinement: false,
                    span,
                })
            }
            TypeDeclBody::Coinductive(_) => Err(DeriveError::UnsupportedTypeKind {
                kind: Text::from("coinductive"),
                hint: Text::from(
                    "Cannot derive for coinductive types. They are defined by observations, not constructors.",
                ),
                span,
            }),
            TypeDeclBody::Quotient { .. } => Err(DeriveError::UnsupportedTypeKind {
                kind: Text::from("quotient"),
                hint: Text::from(
                    "Cannot derive for quotient types directly. Derive on the underlying carrier instead, then map through `.rep`.",
                ),
                span,
            }),
        }
    }

    /// Get the type as a Path
    pub fn as_path(&self, span: Span) -> Path {
        Path::single(Ident::new(self.name.as_str(), span))
    }

    /// Get the type as a Type node
    pub fn as_type(&self, span: Span) -> Type {
        if self.generics.is_empty() {
            Type::new(TypeKind::Path(self.as_path(span)), span)
        } else {
            // Build generic type: Name<T1, T2, ...>
            let base = Type::new(TypeKind::Path(self.as_path(span)), span);
            let args: Vec<verum_ast::ty::GenericArg> = self
                .generics
                .iter()
                .filter_map(|g| match &g.kind {
                    GenericParamKind::Type { name, .. } => Some(verum_ast::ty::GenericArg::Type(
                        Type::new(TypeKind::Path(Path::single(name.clone())), span),
                    )),
                    GenericParamKind::Meta { name, .. } => Some(verum_ast::ty::GenericArg::Type(
                        Type::new(TypeKind::Path(Path::single(name.clone())), span),
                    )),
                    _ => None,
                })
                .collect();
            Type::new(
                TypeKind::Generic {
                    base: Box::new(base),
                    args: args.into(),
                },
                span,
            )
        }
    }
}

/// Context for derive macro expansion
#[derive(Debug, Clone)]
pub struct DeriveContext {
    /// Type information
    pub type_info: TypeInfo,
    /// The original type declaration
    pub type_decl: TypeDecl,
    /// Source span for errors
    pub span: Span,
}

impl DeriveContext {
    /// Create context from a TypeDecl
    pub fn from_type_decl(decl: &TypeDecl, span: Span) -> Result<Self, DeriveError> {
        let type_info = TypeInfo::from_type_decl(decl)?;
        Ok(Self {
            type_info,
            type_decl: decl.clone(),
            span,
        })
    }

    /// Generate an impl block for a protocol — no auto-bounds.
    /// For derives whose generated method bodies don't field-call
    /// the protocol (rare). Most derives want
    /// `generate_impl_with_field_bounds` instead.
    pub fn generate_impl(&self, protocol: &str, methods: List<FunctionDecl>, span: Span) -> Item {
        self.generate_impl_inner(protocol, methods, None, span)
    }

    /// Generate an impl block + auto-emit `where T: <protocol>` for
    /// every type-parameter `T` that appears in any field of
    /// `type_info`. This makes generic derives sound:
    ///
    /// ```text
    /// @derive(P)
    /// type Foo<T> is { val: T };
    ///   ↓
    /// implement<T> P for Foo<T> where T: P {
    ///     // body that can call P methods on `val: T`
    /// }
    /// ```
    ///
    /// Without the bound the call `T::method(val)` inside the
    /// generated body wouldn't resolve. Mirrors what Rust's
    /// `#[derive(Trait)]` infers automatically.
    ///
    /// V0 walks `Path` / `Generic` / `Reference` /
    /// `CheckedReference` / `UnsafeReference` / `Pointer` /
    /// `VolatilePointer` type kinds — covers every common field
    /// shape. Function-type / Tuple / SigmaTuple / Existential
    /// shapes don't surface in derive contexts today; collected
    /// only when those land. No-op for types with no generic
    /// params (`generics.is_empty()`) — preserves the existing
    /// `generate_impl` behaviour byte-for-byte.
    pub fn generate_impl_with_field_bounds(
        &self,
        protocol: &str,
        methods: List<FunctionDecl>,
        span: Span,
    ) -> Item {
        let where_clause = self.infer_field_bounds(protocol, span);
        self.generate_impl_inner(protocol, methods, where_clause, span)
    }

    pub(super) fn generate_impl_inner(
        &self,
        protocol: &str,
        methods: List<FunctionDecl>,
        generic_where_clause: Option<verum_ast::ty::WhereClause>,
        span: Span,
    ) -> Item {
        let items: Vec<ImplItem> = methods
            .iter()
            .map(|m| ImplItem {
                attributes: List::new(),
                visibility: Visibility::Public,
                kind: ImplItemKind::Function(m.clone()),
                span,
            })
            .collect();

        let impl_decl = ImplDecl {
            is_unsafe: false,
            generics: self.type_info.generics.iter().cloned().collect(),
            kind: ImplKind::Protocol {
                protocol: path_from_str(protocol, span),
                protocol_args: List::new(),
                for_type: self.type_info.as_type(span),
            },
            generic_where_clause: generic_where_clause.into(),
            meta_where_clause: None,
            specialize_attr: None,
            items: items.into_iter().collect(),
            span,
        };

        Item::new(ItemKind::Impl(impl_decl), span)
    }

    /// Walk every field of every variant (or every record field)
    /// and collect the names of type-params that appear inside.
    /// Returns `None` if there's nothing to bound (no generics OR
    /// no params used in any field).
    fn infer_field_bounds(
        &self,
        protocol: &str,
        span: Span,
    ) -> Option<verum_ast::ty::WhereClause> {
        use verum_ast::ty::{TypeBound, TypeBoundKind, WhereClause, WherePredicate, WherePredicateKind};

        if self.type_info.generics.is_empty() {
            return None;
        }

        // Build a lookup of type-param names declared on the type.
        let mut param_names: std::collections::HashSet<Text> =
            std::collections::HashSet::new();
        for g in self.type_info.generics.iter() {
            match &g.kind {
                GenericParamKind::Type { name, .. } => {
                    param_names.insert(name.name.clone());
                }
                _ => {} // Meta / Lifetime — skip, not Protocol-bounded.
            }
        }
        if param_names.is_empty() {
            return None;
        }

        // Collect params that appear in any field of any
        // variant / record / newtype shape.
        let mut used: std::collections::BTreeSet<Text> =
            std::collections::BTreeSet::new();
        let collect_field = |used: &mut std::collections::BTreeSet<Text>, ty: &Type| {
            collect_type_params(ty, &param_names, used);
        };
        for f in self.type_info.fields.iter() {
            collect_field(&mut used, &f.ty);
        }
        for v in self.type_info.variants.iter() {
            for f in v.fields.iter() {
                collect_field(&mut used, &f.ty);
            }
        }

        if used.is_empty() {
            return None;
        }

        // Emit one `T: <protocol>` predicate per used param.
        let mut predicates: Vec<WherePredicate> = Vec::with_capacity(used.len());
        for name in used.iter() {
            let ty = Type::new(
                TypeKind::Path(Path::single(Ident::new(name.as_str(), span))),
                span,
            );
            let bound = TypeBound {
                kind: TypeBoundKind::Protocol(path_from_str(protocol, span)),
                span,
            };
            predicates.push(WherePredicate {
                kind: WherePredicateKind::Type {
                    ty,
                    bounds: List::from(vec![bound]),
                },
                span,
            });
        }
        Some(WhereClause::new(List::from(predicates), span))
    }

    /// Create a method declaration
    pub fn method(
        &self,
        name: &str,
        params: List<FunctionParam>,
        return_type: Type,
        body: Block,
        span: Span,
    ) -> FunctionDecl {
        FunctionDecl {
            decreases: Default::default(),
            visibility: Visibility::Public,
            is_async: false,
            is_pure: false, // Derive-generated methods are not pure
            is_meta: false,
            stage_level: 0,
            is_generator: false,
            is_cofix: false,
            is_unsafe: false,
            is_transparent: false,
            extern_abi: None,
            is_variadic: false,
            name: Ident::new(name, span),
            generics: List::new(),
            params: params.into_iter().collect(),
            return_type: Some(return_type),
            throws_clause: None,
            std_attr: None,
            contexts: List::new(),
            generic_where_clause: None,
            meta_where_clause: None,
            attributes: List::new(),
            body: Some(FunctionBody::Block(body)),
            requires: List::new(),
            ensures: List::new(),
            span,
        }
    }

    /// The receiver type in a generated signature uses the same path as parsed `Self`.
    pub fn self_type(span: Span) -> Type {
        let path = Path::new(std::iter::once(PathSegment::SelfValue).collect(), span);
        Type::new(TypeKind::Path(path), span)
    }

    /// Create a &self parameter
    pub fn self_ref_param(&self, span: Span) -> FunctionParam {
        FunctionParam::new(FunctionParamKind::SelfRef, span)
    }

    /// Create a regular parameter
    pub fn param(&self, name: &str, ty: Type, span: Span) -> FunctionParam {
        FunctionParam::new(
            FunctionParamKind::Regular {
                pattern: Pattern::new(
                    PatternKind::Ident {
                        by_ref: false,
                        name: Ident::new(name, span),
                        mutable: false,
                        subpattern: None,
                    },
                    span,
                ),
                ty,
                default_value: verum_common::Maybe::None,
            },
            span,
        )
    }
}

/// Error types for derive macro failures
#[derive(Debug, Clone)]
pub enum DeriveError {
    /// Unknown derive macro
    UnknownDerive {
        /// Requested generator name.
        name: Text,
        /// Location of the offending source.
        span: Span,
    },

    /// The derive supplies multiple declarations which must be applied together.
    RequiresGroup {
        /// Requested generator name.
        name: Text,
        /// Location of the offending source.
        span: Span,
    },

    /// Unsupported type kind
    UnsupportedTypeKind {
        /// Unsupported declaration shape.
        kind: Text,
        /// Suggested correction.
        hint: Text,
        /// Location of the offending source.
        span: Span,
    },

    /// A named field has a malformed derive option.
    InvalidFieldOption {
        /// Field declaring the option.
        field: Text,
        /// Explanation of the failure.
        message: Text,
        /// Location of the offending source.
        span: Span,
    },

    /// Field doesn't implement required protocol
    FieldNotImplement {
        /// Name of the stored component.
        field_name: Text,
        /// Declared type of the component.
        field_type: Type,
        /// Required protocol.
        protocol: Text,
        /// Location of the offending source.
        span: Span,
    },

    /// Variant pattern matching failed
    VariantPatternError {
        /// Affected constructor.
        variant_name: Text,
        /// Explanation of the failure.
        message: Text,
        /// Location of the offending source.
        span: Span,
    },

    /// Refinement type without default value
    RefinementNoDefault {
        /// Name of the refinement.
        type_name: Text,
        /// Suggested correction.
        hint: Text,
        /// Location of the offending source.
        span: Span,
    },

    /// Internal error
    Internal {
        /// Explanation of the failure.
        message: Text,
        /// Location of the offending source.
        span: Span,
    },
}

impl std::fmt::Display for DeriveError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            DeriveError::UnknownDerive { name, .. } => {
                write!(f, "Unknown derive macro: `{}`", name.as_str())
            }
            DeriveError::RequiresGroup { name, .. } => {
                write!(f, "Use grouped expansion for `{name}` to generate all of its implementations")
            }
            DeriveError::UnsupportedTypeKind { kind, hint, .. } => {
                write!(f, "Cannot derive for {}: {}", kind.as_str(), hint.as_str())
            }
            DeriveError::InvalidFieldOption { field, message, .. } => {
                write!(f, "Field `{field}`: {message}")
            }
            DeriveError::FieldNotImplement {
                field_name,
                protocol,
                ..
            } => {
                write!(
                    f,
                    "Field `{}` does not implement `{}`",
                    field_name.as_str(),
                    protocol.as_str()
                )
            }
            DeriveError::VariantPatternError {
                variant_name,
                message,
                ..
            } => {
                write!(
                    f,
                    "Error in variant `{}`: {}",
                    variant_name.as_str(),
                    message.as_str()
                )
            }
            DeriveError::RefinementNoDefault {
                type_name, hint, ..
            } => {
                write!(
                    f,
                    "Refinement type `{}` has no default: {}",
                    type_name.as_str(),
                    hint.as_str()
                )
            }
            DeriveError::Internal { message, .. } => {
                write!(f, "Internal derive error: {}", message.as_str())
            }
        }
    }
}

impl std::error::Error for DeriveError {}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_field_info() {
        let span = Span::default();
        let record = RecordField::new(Visibility::Public, Ident::new("x", span), Type::int(span), span);
        let field = DeriveField::from_record_field(&record, 0);

        assert_eq!(field.name.as_str(), "x");
        assert_eq!(field.index, 0);
        assert!(field.visibility.is_public());
        assert!(field.default_value.is_none());
        assert!(field.is_required());
    }

    #[test]
    fn test_variant_info() {
        let span = Span::default();
        let variant = VariantInfo {
            name: Text::from("Some"),
            fields: List::from(vec![DeriveField::positional(&Type::int(span), 0, span)]),
            kind: crate::source::reflection::VariantKind::Tuple,
            attributes: List::new(),
            doc: None,
            index: 0,
            span,
        };

        assert_eq!(variant.name.as_str(), "Some");
        assert!(!variant.is_unit());
        assert!(variant.is_tuple());
    }

    #[test]
    fn test_path_from_str() {
        let span = Span::default();
        let path = path_from_str("Foo.Bar.Baz", span);
        assert_eq!(path.segments.len(), 3);
    }
}
