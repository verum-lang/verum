//! A SAT assignment to a mathematical variable is not necessarily a
//! representable source value. Keep incomplete evidence out of the debugger.
use super::{FunctionDecl, FunctionParamKind, SolverStop, Text, Type, TypeKind, VerifyError};
use verum_ast::PatternKind;
use verum_common::{List, Maybe, well_known_types::type_names};
use verum_smt::CounterExampleValue as Value;

pub(super) fn input<'a>(func: &'a FunctionDecl, name: &str) -> Maybe<&'a Type> {
    if name == "result" {
        return func.return_type.as_ref();
    }
    func.params.iter().find_map(|param| match &param.kind {
        FunctionParamKind::Regular {pattern,ty,..}
            if matches!(&pattern.kind, PatternKind::Ident {name: id,..} if id.as_str()==name) =>
                Some(ty),
        _ => None,
    })
}

fn base(mut ty: &Type) -> &Type {
    while let TypeKind::Refined { base, .. } = &ty.kind {
        ty = base
    }
    ty
}

fn integer_name(ty: &Type) -> Maybe<&str> {
    match &base(ty).kind {
        TypeKind::Int => Some("Int"),
        TypeKind::Path(p) => {
            Some(p.as_ident()?.as_str()).filter(|s| type_names::is_integer_type(s))
        }
        _ => None,
    }
}

// Model text can contain an arbitrary-precision integer. In particular,
// parsing the decimal with f64 after i64 overflow would round the witness.
fn integer(ty: &str, text: &str) -> Maybe<Value> {
    let n = text.parse::<i128>().ok()?;
    if n < type_names::integer_limit(ty, "MIN")? || n > type_names::integer_limit(ty, "MAX")? {
        return None;
    }
    i64::try_from(n).ok().map(Value::Int)
}

pub(super) fn check_number(ty: &Type, text: &str) -> Result<Maybe<Value>, Text> {
    let Some(kind) = integer_name(ty) else {
        return Ok(None);
    };
    integer(kind, text)
        .map(Some)
        .ok_or_else(|| format!("model value {text} is not a representable {kind}").into())
}

pub(super) fn slice(
    element: &Type,
    values: Maybe<&List<Text>>,
    identified: bool,
) -> Result<Value, Text> {
    if !identified {
        return Err("the failing iteration or path is not identified in the slice model".into());
    }
    let values = values.ok_or_else(|| {
        Text::from(
            "no complete bounded slice witness (need a known length up to 64 and every element)",
        )
    })?;
    let mut result = List::new();
    if !values.is_empty() && matches!(element.kind, TypeKind::Refined { .. }) {
        return Err("slice element refinement needs independent validation".into());
    }
    for value in values {
        let element_value = if matches!(element.kind, TypeKind::Bool) {
            value.parse::<bool>().ok().map(Value::Bool)
        } else {
            integer_name(element).and_then(|kind| integer(kind, value))
        };
        let Some(value) = element_value else {
            return Err(format!(
                "cannot represent element {} of the modeled slice",
                result.len()
            )
            .into());
        };
        result.push(value);
    }
    Ok(Value::Array(result))
}

pub(super) fn unresolved(name: &str, reason: &str, origin: &str) -> VerifyError {
    VerifyError::Stopped(
        SolverStop::Unknown(format!("cannot replay `{name}` at {origin}: {reason}").into()),
        "source witness".into(),
    )
}
