//! Structural generators lower selected declarations into ordinary source items.
//! The compiler extends this registry with explicit tool-only macros.

pub mod clone;
mod common;
pub mod hash;
pub mod mysql_typed_row;
pub mod partial_eq;
mod row_decoder;
pub mod typed_row;

use verum_ast::decl::{Item, ItemKind, TypeDecl};
use verum_ast::expr::{Block, Expr, ExprKind};
use verum_ast::literal::IntLit;
use verum_ast::ty::{Ident, Path};
use verum_ast::{Literal, LiteralKind, Span};
use verum_common::{Heap, List, Maybe, Text};

pub use clone::DeriveClone;
pub use common::{
    DeriveContext, DeriveError, DeriveField, FieldInfo, TypeInfo, VariantInfo, path_from_str,
};
pub use hash::DeriveHash;
pub use mysql_typed_row::DeriveMysqlTypedRow;
pub use partial_eq::{DeriveEq, DerivePartialEq};
pub use typed_row::DeriveTypedRow;

/// Failure while selecting or generating an implementation from a source attribute.
#[derive(Debug, thiserror::Error)]
pub enum SourceDeriveError {
    #[error("`@derive({name})` on `{owner}` is disabled by `[meta] derive` at {span:?}")]
    /// The active language profile disallows the requested derive.
    Disabled {
        /// Registered generator name.
        name: &'static str,
        /// Type declaring the attribute.
        owner: Text,
        /// Location of this argument.
        span: Span,
    },
    #[error("duplicate `@derive({name})` on `{owner}` at {span:?}")]
    /// The same generator was named twice for one declaration.
    Duplicate {
        /// Registered generator name.
        name: &'static str,
        /// Type declaring the attribute.
        owner: Text,
        /// Location of this argument.
        span: Span,
    },
    /// A generator rejected the selected declaration.
    #[error(transparent)]
    Expansion(#[from] DeriveError),
}

impl SourceDeriveError {
    /// Return the location of the offending argument, field or declaration.
    pub fn span(&self) -> Span {
        match self {
            Self::Disabled { span, .. } | Self::Duplicate { span, .. } => *span,
            Self::Expansion(error) => match error {
                DeriveError::UnknownDerive { span, .. }
                | DeriveError::RequiresGroup { span, .. }
                | DeriveError::UnsupportedTypeKind { span, .. }
                | DeriveError::InvalidFieldOption { span, .. }
                | DeriveError::FieldNotImplement { span, .. }
                | DeriveError::VariantPatternError { span, .. }
                | DeriveError::RefinementNoDefault { span, .. }
                | DeriveError::Internal { span, .. } => *span,
            },
        }
    }
}

/// Result type for derive operations
pub type DeriveResult<T> = Result<T, DeriveError>;

/// Expand built-in derives supported on the ordinary source path. An applied
/// argument is consumed so an already-prepared project or inline body can
/// safely pass through selection again. Other derive arguments keep their spans.
pub fn expand_source_derives(
    items: &mut List<Item>,
    enabled: bool,
) -> Result<(), SourceDeriveError> {
    static REGISTRY: std::sync::LazyLock<DeriveRegistry> =
        std::sync::LazyLock::new(DeriveRegistry::new);
    fn structural_name(arg: &Expr) -> Option<&'static str> {
        let ExprKind::Path(path) = &arg.kind else {
            return None;
        };
        REGISTRY
            .derives
            .get(&path.as_ident()?.name)
            .map(|generator| generator.name())
    }

    let mut pending = List::from(vec![items]);
    while let Some(items) = pending.pop() {
        let mut generated = List::new();
        for item in &mut *items {
            let ItemKind::Type(decl) = &mut item.kind else {
                continue;
            };
            let mut requested: List<(Text, Span)> = List::new();
            for arg in decl
                .attributes
                .iter()
                .filter(|attr| attr.name.as_str() == "derive")
                .flat_map(|attr| attr.args.iter().flatten())
            {
                let Some(name) = structural_name(arg) else {
                    continue;
                };
                if !enabled {
                    return Err(SourceDeriveError::Disabled {
                        name,
                        owner: decl.name.name.clone(),
                        span: arg.span,
                    });
                }
                if requested.iter().any(|(seen, _)| seen.as_str() == name) {
                    return Err(SourceDeriveError::Duplicate {
                        name,
                        owner: decl.name.name.clone(),
                        span: arg.span,
                    });
                }
                requested.push((name.into(), arg.span));
            }
            if requested.is_empty() {
                continue;
            }
            generated.extend(REGISTRY.expand_requested(decl, &requested)?);
            decl.attributes.retain_mut(|attr| {
                if attr.name.as_str() == "derive"
                    && let Some(args) = &mut attr.args
                {
                    args.retain(|arg| structural_name(arg).is_none());
                    return !args.is_empty();
                }
                true
            });
        }
        items.extend(generated);
        for item in items {
            if let ItemKind::Module(decl) = &mut item.kind
                && let Some(children) = &mut decl.items
            {
                pending.push(children);
            }
        }
    }
    Ok(())
}

/// Registry for all derive macros
pub struct DeriveRegistry {
    /// Registered derive implementations
    derives: verum_common::Map<Text, Box<dyn DeriveMacro>>,
}

impl DeriveRegistry {
    /// Generators that emit ordinary, checked source declarations.
    pub fn new() -> Self {
        let mut registry = Self {
            derives: verum_common::Map::new(),
        };
        let generators: [Box<dyn DeriveMacro>; 6] = [
            Box::new(DeriveClone),
            Box::new(DeriveHash),
            Box::new(DerivePartialEq),
            Box::new(DeriveEq),
            Box::new(DeriveTypedRow),
            Box::new(DeriveMysqlTypedRow),
        ];
        for generator in generators {
            registry.register(generator.name(), generator);
        }
        registry
    }

    /// Register a custom derive macro
    pub fn register(&mut self, name: &str, derive: Box<dyn DeriveMacro>) {
        self.derives.insert(Text::from(name), derive);
    }

    /// Look up a derive by name
    pub fn get(&self, name: &str) -> Option<&dyn DeriveMacro> {
        self.derives.get(&Text::from(name)).map(|d| d.as_ref())
    }

    /// Expand a derive attribute on a type
    pub fn expand(
        &self,
        derive_name: &str,
        type_decl: &TypeDecl,
        span: Span,
    ) -> DeriveResult<Item> {
        let derive = self
            .get(derive_name)
            .ok_or_else(|| DeriveError::UnknownDerive {
                name: Text::from(derive_name),
                span,
            })?;

        let ctx = DeriveContext::from_type_decl(type_decl, span)?;
        derive.expand(&ctx)
    }

    /// Expand all derives on a type declaration
    pub fn expand_all(
        &self,
        type_decl: &TypeDecl,
        derives: &[Text],
        span: Span,
    ) -> DeriveResult<List<Item>> {
        let source_args = type_decl
            .attributes
            .iter()
            .filter(|attr| attr.name.as_str() == "derive")
            .flat_map(|attr| attr.args.iter().flatten());
        let requested: List<_> = derives
            .iter()
            .map(|name| {
                let source_span = source_args.clone().find_map(|arg| {
                    let ExprKind::Path(path) = &arg.kind else {
                        return None;
                    };
                    (path.as_ident()?.as_str() == name.as_str()).then_some(arg.span)
                });
                (name.clone(), source_span.unwrap_or(span))
            })
            .collect();
        self.expand_requested(type_decl, &requested)
    }

    /// Expand a group of requests, emitting shared companion protocols once.
    pub fn expand_requested(
        &self,
        decl: &TypeDecl,
        requested: &[(Text, Span)],
    ) -> DeriveResult<List<Item>> {
        let companions: List<_> = requested
            .iter()
            .filter_map(|(name, _)| self.get(name.as_str())?.companion_protocol())
            .collect();
        let mut items = List::new();
        for (name, span) in requested {
            if companions.contains(&name.as_str()) {
                continue;
            }
            let generator = self
                .get(name.as_str())
                .ok_or_else(|| DeriveError::UnknownDerive {
                    name: name.clone(),
                    span: *span,
                })?;
            let context = DeriveContext::from_type_decl(decl, *span)?;
            items.extend(generator.expand_group(&context)?);
        }
        Ok(items)
    }
}

impl Default for DeriveRegistry {
    fn default() -> Self {
        Self::new()
    }
}

/// Trait for derive macro implementations
pub trait DeriveMacro: Send + Sync {
    /// The name of this derive
    fn name(&self) -> &'static str;

    /// The protocol this derive implements
    fn protocol_name(&self) -> &'static str;

    /// Expand the derive for the given type
    fn expand(&self, ctx: &DeriveContext) -> DeriveResult<Item>;

    /// A companion supplied by this generator also satisfies a separate request for it.
    fn companion_protocol(&self) -> Option<&'static str> {
        None
    }

    /// Expand all declarations this generator supplies for a source attribute.
    fn expand_group(&self, ctx: &DeriveContext) -> DeriveResult<List<Item>> {
        Ok(List::from_iter([self.expand(ctx)?]))
    }

    /// Check if this derive can be applied to the given type
    fn can_derive(&self, _ctx: &DeriveContext) -> Result<(), DeriveError> {
        // Default: can derive for any type with accessible fields
        Ok(())
    }

    /// Get documentation for the generated code
    fn doc_comment(&self) -> &'static str {
        "Auto-generated implementation"
    }
}

/// Helper function to create a method call expression
pub fn method_call(receiver: Expr, method: &str, args: List<Expr>, span: Span) -> Expr {
    Expr::new(
        ExprKind::MethodCall {
            receiver: Box::new(receiver),
            method: Ident::new(method, span),
            type_args: List::new(),
            args: args.clone(),
        },
        span,
    )
}

/// Helper function to create a field access expression
pub fn field_access(receiver: Expr, field: &str, span: Span) -> Expr {
    Expr::new(
        ExprKind::Field {
            expr: Box::new(receiver),
            field: Ident::new(field, span),
        },
        span,
    )
}

/// Helper function to create a self reference expression
pub fn self_ref(span: Span) -> Expr {
    Expr::new(ExprKind::Path(Path::single(Ident::new("self", span))), span)
}

/// Helper function to create an identifier expression
pub fn ident_expr(name: &str, span: Span) -> Expr {
    Expr::new(ExprKind::Path(Path::single(Ident::new(name, span))), span)
}

/// Helper function to create a string literal expression
pub fn string_lit(value: &str, span: Span) -> Expr {
    use verum_ast::literal::StringLit;
    Expr::new(
        ExprKind::Literal(Literal {
            kind: LiteralKind::Text(StringLit::Regular(value.to_string().into())),
            span,
        }),
        span,
    )
}

/// Helper function to create an integer literal expression
pub fn int_lit(value: i128, span: Span) -> Expr {
    Expr::new(
        ExprKind::Literal(Literal {
            kind: LiteralKind::Int(IntLit {
                value,
                suffix: None,
            }),
            span,
        }),
        span,
    )
}

/// Helper function to create a bool literal expression
pub fn bool_lit(value: bool, span: Span) -> Expr {
    Expr::new(
        ExprKind::Literal(Literal {
            kind: LiteralKind::Bool(value),
            span,
        }),
        span,
    )
}

/// Helper function to create a binary operation expression
pub fn binary_op(left: Expr, op: verum_ast::BinOp, right: Expr, span: Span) -> Expr {
    Expr::new(
        ExprKind::Binary {
            left: Box::new(left),
            op,
            right: Box::new(right),
        },
        span,
    )
}

/// Helper function to create a block expression
pub fn block_expr(stmts: List<verum_ast::Stmt>, expr: Maybe<Heap<Expr>>, span: Span) -> Expr {
    Expr::new(
        ExprKind::Block(Block {
            stmts: stmts.clone(),
            expr: expr.map(|e| Box::new((*e).clone())).into(),
            span,
        }),
        span,
    )
}
