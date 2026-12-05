use crate::{FunctionDecl, FunctionParamKind, PatternKind, Span, TypeKind};
use verum_common::{List, Text};

/// A receiver and an explicit argument have distinct positions in method dispatch.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ScopedBorrowOperands {
    pub receiver: bool,
    pub arguments: List<usize>,
}

impl ScopedBorrowOperands {
    pub fn is_empty(&self) -> bool { !self.receiver && self.arguments.is_empty() }
}

/// Declaration positions include the receiver. Protocol operands exclude it.
/// An override inherits the promise at the same operand even when it uses a
/// different parameter name.
pub fn scoped_borrow_positions(
    function: &FunctionDecl,
    inherited_operands: &ScopedBorrowOperands,
) -> Result<List<usize>, (Span, Text)> {
    let mut positions = List::new();
    let mut operand = 0;
    for (position, parameter) in function.params.iter().enumerate() {
        let mut markers = parameter.attributes.iter().filter(|attr| attr.is_named("noescape"));
        let marker = markers.next();
        let inherited = if parameter.is_self() { inherited_operands.receiver } else { inherited_operands.arguments.contains(&operand) };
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
            let managed_receiver = matches!(parameter.kind, FunctionParamKind::SelfRef
                | FunctionParamKind::SelfRefMut | FunctionParamKind::SelfRefChecked | FunctionParamKind::SelfRefCheckedMut);
            if !(managed_borrow || managed_receiver) || function.is_async || function.is_unsafe || function.is_generator
                || function.is_variadic || function.is_meta || function.extern_abi.is_some()
            {
                return Err((parameter.span,
                    "@noescape requires a managed reference parameter or receiver on a safe synchronous Verum function".into()));
            }
            positions.push(position);
        }
        if !parameter.is_self() {
            operand += 1;
        }
    }
    if inherited_operands.arguments.iter().any(|index| *index >= operand)
        || inherited_operands.receiver && !function.params.iter().any(|parameter| parameter.is_self()) {
        return Err((function.span, "implementation omits a scoped protocol input".into()));
    }
    Ok(positions)
}

/// Checks the source spelling and maps declaration positions to call operands.
pub fn scoped_borrow_operands(function: &FunctionDecl) -> Result<ScopedBorrowOperands, (Span, Text)> {
    let positions = scoped_borrow_positions(function, &ScopedBorrowOperands::default())?;
    let mut scoped = ScopedBorrowOperands::default();
    let mut argument = 0;
    for (position, parameter) in function.params.iter().enumerate() {
        if parameter.is_self() {
            scoped.receiver |= positions.contains(&position);
        } else {
            if positions.contains(&position) { scoped.arguments.push(argument); }
            argument += 1;
        }
    }
    Ok(scoped)
}
