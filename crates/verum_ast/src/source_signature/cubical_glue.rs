//! Source structure shared by declaration admission and elaboration.
//! A well-shaped declaration is not a term or a boundary certificate.
use crate::{
    Expr, ExprKind, FunctionParam, FunctionParamKind, GenericArg, Ident, Path, PatternKind, Span,
    Type, TypeDecl, TypeDeclBody, TypeKind,
    ty::{CubicalTypePrimitive, GenericParamKind},
};
use verum_common::{Maybe, Text};

type Shape<T> = Result<T, (Text, Span)>;

/// The declared names and domains still requiring resolution in the owner's
/// namespace. In particular, the relation is not identified by its leaf name.
#[derive(Debug)]
pub struct CubicalGlueParameters<'a> {
    pub marker: &'a Path,
    pub carrier: &'a Ident,
    pub intervals: [&'a Type; 3],
    pub relation: &'a Path,
    pub relation_span: Span,
    pub destination: &'a Type,
    pub codomain_span: Span,
}

fn ordinary(parameter: &FunctionParam) -> Shape<&Type> {
    match &parameter.kind {
        FunctionParamKind::Regular { ty, .. } => Ok(ty),
        _ => Err((
            "@builtin_glue requires ordinary value parameters".into(),
            parameter.span,
        )),
    }
}

fn unary(ty: &Type) -> Shape<(&Type, &Type)> {
    if let TypeKind::Function {
        params,
        return_type,
        contexts,
        is_async: false,
        ..
    } = ty.kind.callable_form()
        && contexts.is_empty()
        && let [input] = params.as_slice()
    {
        return Ok((input, return_type));
    }
    Err((
        "@builtin_glue requires synchronous unary families without contexts".into(),
        ty.span,
    ))
}

fn domain(input: &Type) -> &Type {
    match &input.kind {
        TypeKind::CallableInput { domain, .. } => domain,
        _ => input,
    }
}

/// Check the one carrier and the scope of the application `F(j)` in
/// `R<F(j), B>`. A standalone archive cannot resolve aliases or prove that
/// a particular relation represents an equivalence.
pub fn cubical_glue_parameters(declaration: &TypeDecl) -> Shape<Maybe<CubicalGlueParameters<'_>>> {
    let TypeDeclBody::Alias(target) = &declaration.body else {
        return Ok(None);
    };
    if CubicalTypePrimitive::of_target(target) != Some(CubicalTypePrimitive::Glue) {
        return Ok(None);
    }
    let TypeKind::Path(marker) = &target.kind else {
        unreachable!("cubical marker")
    };
    let [carrier] = declaration.generics.as_slice() else {
        return Err((
            "@builtin_glue requires one carrier type parameter".into(),
            declaration.span,
        ));
    };
    let GenericParamKind::Type { name, .. } = &carrier.kind else {
        return Err((
            "@builtin_glue requires a type as its carrier".into(),
            carrier.span,
        ));
    };
    let [face, family, evidence] = declaration.value_params.as_slice() else {
        return Err((
            "@builtin_glue requires three value parameters for the face, family and equivalence"
                .into(),
            declaration.span,
        ));
    };
    let face = ordinary(face)?;
    let family_type = ordinary(family)?;
    let (family_input, family_result) = unary(family_type)?;
    if !matches!(family_type.kind, TypeKind::PureCallable(_))
        || !matches!(family_result.kind, TypeKind::Universe { .. })
    {
        return Err((
            "@builtin_glue requires a pure type family".into(),
            family_type.span,
        ));
    }
    let (argument, codomain) = unary(ordinary(evidence)?)?;
    let intervals = [face, domain(family_input), domain(argument)];
    for ty in intervals {
        if super::cannot_be_cubical_variable(ty) {
            return Err((
                "@builtin_glue requires an interval face and interval domains".into(),
                ty.span,
            ));
        }
    }
    let malformed = || {
        (
            Text::from(
                "@builtin_glue requires the equivalence from the indexed family to its carrier",
            ),
            codomain.span,
        )
    };
    let FunctionParamKind::Regular { pattern, .. } = &family.kind else {
        return Err(malformed());
    };
    let PatternKind::Ident {
        name: family_name,
        mutable: false,
        by_ref: false,
        subpattern: None,
    } = &pattern.kind
    else {
        return Err(malformed());
    };
    let TypeKind::CallableInput { name: point, .. } = &argument.kind else {
        return Err(malformed());
    };
    let TypeKind::Generic { base, args } = &codomain.kind else {
        return Err(malformed());
    };
    let TypeKind::Path(relation) = &base.kind else {
        return Err(malformed());
    };
    let [GenericArg::Type(input), GenericArg::Type(output)] = args.as_slice() else {
        return Err(malformed());
    };
    let TypeKind::DependentApp {
        carrier: head,
        value_args,
    } = &input.kind
    else {
        return Err(malformed());
    };
    if family_name.name == point.name
        || !matches!(&head.kind, TypeKind::Path(path) if path.as_ident().is_some_and(|id| id.name == family_name.name))
        || !matches!(value_args.as_slice(), [Expr { kind: ExprKind::Path(path), .. }]
            if path.as_ident().is_some_and(|id| id.name == point.name))
        || !super::possible_cubical_carrier(output, name)
    {
        return Err(malformed());
    }
    Ok(Some(CubicalGlueParameters {
        marker,
        carrier: name,
        intervals,
        relation,
        relation_span: base.span,
        destination: output,
        codomain_span: codomain.span,
    }))
}
