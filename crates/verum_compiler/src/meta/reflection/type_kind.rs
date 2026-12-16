//! Resolve the source shape against declarations in the compiler's meta context.

use verum_common::Text;
pub use verum_vbc::source::reflection::type_kind::{TypeKind, VariantKind, Visibility};

/// Follow transparent aliases only. A nominal wrapper is a newtype
/// regardless of the representation of the wrapped type. The bound
/// agrees with the type checker's alias resolution limit.
pub(crate) fn resolve<'a>(
    mut ty: &'a verum_ast::ty::Type,
    lookup: impl Fn(&Text) -> Option<&'a crate::meta::TypeDefinition>,
) -> Result<TypeKind, Text> {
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
            _ => return Ok(TypeKind::syntactic(&ty.kind)),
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
            Some(TypeDefinition::Struct { .. }) => return Ok(TypeKind::Struct),
            Some(TypeDefinition::Enum { .. }) => return Ok(TypeKind::Enum),
            Some(TypeDefinition::Protocol { .. }) => return Ok(TypeKind::Protocol),
            Some(TypeDefinition::Newtype { .. }) => return Ok(TypeKind::Newtype),
            None if path.is_single() && args.is_empty() => {
                return match name.as_str() {
                    "Unit" => Ok(TypeKind::Unit),
                    "Never" => Ok(TypeKind::Never),
                    "Text" => Ok(TypeKind::Primitive),
                    n if verum_common::well_known_types::type_names::is_primitive_value_type(n) => {
                        Ok(TypeKind::Primitive)
                    }
                    _ => Err(format!("unresolved type {name}").into()),
                };
            }
            None => return Err(format!("unresolved type {name}").into()),
        }
    }
}
