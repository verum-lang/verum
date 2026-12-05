use crate::{FunctionDecl, FunctionParamKind, PatternKind, Span, TypeKind};
use verum_common::{List, Text};

/// Declaration positions include the receiver. Protocol operands exclude it.
/// An override inherits the promise at the same operand even when it uses a
/// different parameter name.
pub fn scoped_borrow_positions(
    function: &FunctionDecl,
    inherited_operands: &[usize],
) -> Result<List<usize>, (Span, Text)> {
    let mut positions = List::new();
    let mut operand = 0;
    for (position, parameter) in function.params.iter().enumerate() {
        let mut markers = parameter.attributes.iter().filter(|attr| attr.is_named("noescape"));
        let marker = markers.next();
        let inherited = !parameter.is_self() && inherited_operands.contains(&operand);
        if marker.is_some() || inherited {
            if marker.is_some_and(|attr| attr.args.is_some()) || markers.next().is_some() {
                return Err((parameter.span, "@noescape takes no arguments and can appear only once".into()));
            }
            let managed_borrow = matches!(
                &parameter.kind,
                FunctionParamKind::Regular { pattern, ty, default_value: None }
                    if matches!(pattern.kind, PatternKind::Ident { by_ref: false, subpattern: None, .. })
                        && matches!(ty.kind, TypeKind::Reference { .. } | TypeKind::CheckedReference { .. })
            );
            if !managed_borrow || function.is_async || function.is_unsafe || function.is_generator
                || function.is_variadic || function.is_meta || function.extern_abi.is_some()
            {
                return Err((parameter.span,
                    "@noescape requires a named managed reference on a safe synchronous Verum function".into()));
            }
            positions.push(position);
        }
        if !parameter.is_self() {
            operand += 1;
        }
    }
    if inherited_operands.iter().any(|index| *index >= operand) {
        return Err((function.span, "implementation omits a scoped protocol input".into()));
    }
    Ok(positions)
}

/// Indices in a call's explicit argument list.
pub fn scoped_borrow_operands(function: &FunctionDecl) -> Result<List<usize>, (Span, Text)> {
    let positions = scoped_borrow_positions(function, &[])?;
    if positions.is_empty() {
        return Ok(positions);
    }
    Ok(function.params.iter().enumerate().filter(|(_, param)| !param.is_self()).enumerate()
        .filter_map(|(operand, (position, _))| positions.contains(&position).then_some(operand)).collect())
}
