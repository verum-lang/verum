//! Type classification for compile-time reflection
//!
//! Provides type kind enumeration matching core/meta/reflection.vr TypeKind.

use verum_ast::MetaValue;
use verum_common::Text;

/// Type classification matching stdlib TypeKind
///
/// Provides complete type classification for compile-time reflection.
/// Matches: core/meta/reflection.vr TypeKind
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum TypeKind {
    /// Struct/record type: `type Foo is { ... }`
    Struct = 0,
    /// Enum/sum type: `type Foo is A | B | C`
    Enum = 1,
    /// Newtype wrapper: `type Foo is (T)`
    Newtype = 2,
    /// Unit type: `type Foo is ()`
    Unit = 3,
    /// Protocol/trait: `type Foo is protocol { ... }`
    Protocol = 4,
    /// Tuple type: `(A, B, C)`
    Tuple = 5,
    /// Array type: `[T; N]`
    Array = 6,
    /// Slice type: `[T]`
    Slice = 7,
    /// Reference type: `&T`, `&mut T`
    Reference = 8,
    /// Pointer type: `*const T`, `*mut T`
    Pointer = 9,
    /// Function type: `fn(A) -> B`
    Function = 10,
    /// Generic type parameter: `T` in `fn foo<T>()`
    TypeParam = 11,
    /// Associated type: `Self.Item`
    Associated = 12,
    /// Primitive type: Int, Bool, Float, etc.
    Primitive = 13,
    /// Never type: `!`
    Never = 14,
    /// Inferred type: `_`
    Infer = 15,
    /// Unknown (error recovery)
    Unknown = 16,
}

impl TypeKind {
    /// Structural facts available before any declaration lookup. Derives
    /// cannot guess a nominal type's owner or the target of an alias.
    pub(crate) fn syntactic(kind: &verum_ast::ty::TypeKind) -> Self {
        use verum_ast::ty::TypeKind as Ast;
        match kind.callable_form() {
            Ast::Tuple(_) => Self::Tuple,
            Ast::Array { .. } => Self::Array,
            Ast::Slice(_) => Self::Slice,
            Ast::Reference { .. } | Ast::CheckedReference { .. } | Ast::UnsafeReference { .. } => {
                Self::Reference
            }
            Ast::Pointer { .. } | Ast::VolatilePointer { .. } => Self::Pointer,
            Ast::Function { .. } | Ast::Rank2Function { .. } => Self::Function,
            Ast::AssociatedType { .. } | Ast::Qualified { .. } => Self::Associated,
            Ast::Never => Self::Never,
            Ast::Unit => Self::Unit,
            Ast::Inferred => Self::Infer,
            Ast::Bool | Ast::Char | Ast::Int | Ast::Float | Ast::Text => Self::Primitive,
            _ => Self::Unknown,
        }
    }

    /// Follow transparent aliases only. A nominal wrapper is a newtype
    /// regardless of the representation of the wrapped type. The bound
    /// agrees with the type checker's alias resolution limit.
    pub(crate) fn resolve<'a>(
        mut ty: &'a verum_ast::ty::Type,
        lookup: impl Fn(&Text) -> Option<&'a crate::meta::TypeDefinition>,
    ) -> Result<Self, Text> {
        use crate::meta::TypeDefinition;
        use verum_ast::ty::{GenericArg, TypeKind as Ast};
        use verum_common::List;

        const MAX_ALIAS_DEPTH: usize = 100;
        struct Frame<'a> {
            name: &'a Text,
            params: &'a [Text],
            args: &'a [GenericArg],
        }
        let mut frames: List<Frame<'a>> = List::new();
        let mut steps = 0;
        loop {
            let (owner, args) = match &ty.kind {
                Ast::Generic { base, args } => (base.as_ref(), args.as_slice()),
                Ast::Path(_) => (ty, &[][..]),
                _ => return Ok(Self::syntactic(&ty.kind)),
            };
            let Ast::Path(path) = &owner.kind else {
                return Err("type constructor has no named owner".into());
            };
            // Use the full declaration path, including module qualification.
            let name = verum_ast::pretty::format_type(owner);
            if let Some(frame) = frames.last()
                && let Some(index) = frame.params.iter().position(|param| param == &name)
            {
                let Some(GenericArg::Type(bound)) = frame.args.get(index) else {
                    return Err(format!("expected a type argument for {name}").into());
                };
                if !args.is_empty() {
                    return Err(format!("unresolved type constructor {name}").into());
                }
                ty = bound;
                // A substituted argument belongs to the caller. Id<Id<T>>
                // is finite even though the same declaration is visited twice.
                frames.pop();
                continue;
            }
            match lookup(&name) {
                Some(TypeDefinition::Alias {
                    name,
                    target,
                    generic_params,
                    ..
                }) => {
                    if frames.iter().any(|frame| frame.name == name) {
                        return Err(format!("cyclic type alias {name}").into());
                    }
                    if steps == MAX_ALIAS_DEPTH {
                        return Err(format!("type alias depth exceeds {MAX_ALIAS_DEPTH}").into());
                    }
                    if generic_params.len() != args.len() {
                        return Err(format!("wrong type argument count for alias {name}").into());
                    }
                    steps += 1;
                    frames.push(Frame {
                        name,
                        params: generic_params.as_slice(),
                        args,
                    });
                    ty = target;
                }
                Some(TypeDefinition::Struct { .. }) => return Ok(Self::Struct),
                Some(TypeDefinition::Enum { .. }) => return Ok(Self::Enum),
                Some(TypeDefinition::Protocol { .. }) => return Ok(Self::Protocol),
                Some(TypeDefinition::Newtype { .. }) => return Ok(Self::Newtype),
                None if path.is_single() && args.is_empty() => {
                    return match name.as_str() {
                        "Unit" => Ok(Self::Unit),
                        "Never" => Ok(Self::Never),
                        "Text" => Ok(Self::Primitive),
                        n if verum_common::well_known_types::type_names::is_primitive_value_type(n) => {
                            Ok(Self::Primitive)
                        }
                        _ => Err(format!("unresolved type {name}").into()),
                    };
                }
                None => return Err(format!("unresolved type {name}").into()),
            }
        }
    }

    /// Check if this is a compound type (has fields or variants)
    #[inline]
    pub fn is_compound(&self) -> bool {
        matches!(self, TypeKind::Struct | TypeKind::Enum | TypeKind::Tuple)
    }

    /// Check if this is a reference type
    #[inline]
    pub fn is_reference(&self) -> bool {
        matches!(self, TypeKind::Reference | TypeKind::Pointer)
    }

    /// Check if this is a primitive type
    #[inline]
    pub fn is_primitive(&self) -> bool {
        matches!(self, TypeKind::Primitive)
    }

    /// Get human-readable name
    pub fn name(&self) -> &'static str {
        match self {
            TypeKind::Struct => "struct",
            TypeKind::Enum => "enum",
            TypeKind::Newtype => "newtype",
            TypeKind::Unit => "unit",
            TypeKind::Protocol => "protocol",
            TypeKind::Tuple => "tuple",
            TypeKind::Array => "array",
            TypeKind::Slice => "slice",
            TypeKind::Reference => "reference",
            TypeKind::Pointer => "pointer",
            TypeKind::Function => "function",
            TypeKind::TypeParam => "type parameter",
            TypeKind::Associated => "associated type",
            TypeKind::Primitive => "primitive",
            TypeKind::Never => "never",
            TypeKind::Infer => "inferred",
            TypeKind::Unknown => "unknown",
        }
    }

    /// Convert to MetaValue
    pub fn to_meta_value(&self) -> MetaValue {
        MetaValue::Int(*self as i128)
    }

    /// Alias for to_meta_value for backward compatibility
    #[inline]
    pub fn to_const_value(&self) -> MetaValue {
        self.to_meta_value()
    }
}

/// Item visibility matching stdlib Visibility
#[derive(Debug, Clone, PartialEq, Eq)]
#[repr(u8)]
pub enum Visibility {
    /// Public: accessible everywhere
    Public = 0,
    /// Private: accessible only in current module
    Private = 1,
    /// Crate-visible: accessible within current crate
    Crate = 2,
    /// Super-visible: accessible in parent module
    Super = 3,
    /// Path-restricted: accessible in specific path
    In(Text) = 4,
}

impl Default for Visibility {
    fn default() -> Self {
        Visibility::Private
    }
}

impl Visibility {
    /// Check if publicly visible
    #[inline]
    pub fn is_public(&self) -> bool {
        matches!(self, Visibility::Public)
    }

    /// Get keyword for this visibility
    pub fn keyword(&self) -> verum_common::Maybe<Text> {
        match self {
            Visibility::Public => Some("public".into()),
            Visibility::Private => None,
            Visibility::Crate => Some("public(crate)".into()),
            Visibility::Super => Some("public(super)".into()),
            Visibility::In(path) => Some(format!("public(in {path})").into()),
        }
    }
}

/// Variant kind matching stdlib VariantKind
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum VariantKind {
    /// Unit variant: `None`
    Unit = 0,
    /// Tuple variant: `Some(T)`
    Tuple = 1,
    /// Struct variant: `Point { x: Int, y: Int }`
    Struct = 2,
}
