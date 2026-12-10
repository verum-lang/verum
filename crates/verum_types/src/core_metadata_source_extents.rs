//! Check source-owned array dimensions against any concrete dimensions in their ABI.
use super::CoreMetadata;
use super::{
    FieldDescriptor, FunctionDescriptor, TypeDescriptor, TypeDescriptorKind, VariantPayload,
};
use verum_ast::{
    decl::{FunctionParamKind, RecordField, TypeDeclBody, VariantData},
    ty::{GenericArg, TypeKind},
    visitor::{Visitor, walk_type},
};
use verum_common::Text;

fn source_count(count: &verum_ast::Expr) -> Result<Option<usize>, Text> {
    use verum_ast::checked_const::{EvalError, Scalar, evaluate};
    match evaluate(count, 0, &mut |_, _| Ok::<_, ()>(None)) {
        Ok(Scalar::Int(n)) => usize::try_from(n)
            .map(Some)
            .map_err(|_| "source array extent must be nonnegative and representable".into()),
        // A name or layout expression requires the declaration's lexical context.
        Err(EvalError::Unresolved(_)) => Ok(None),
        _ => Err("source array extent is not a supported checked integer expression".into()),
    }
}

struct SourceArrays<'a> {
    scope: &'a Scope<'a>,
    error: Option<Text>,
}

impl Visitor for SourceArrays<'_> {
    fn visit_type(&mut self, ty: &verum_ast::Type) {
        if self.error.is_some() {
            return;
        }
        if let TypeKind::Array {
            size: Some(count), ..
        } = &ty.kind
            && let Err(error) = source_count(count)
        {
            self.error = Some(error);
            return;
        }
        if let TypeKind::Generic { base, args } = &ty.kind
            && let TypeKind::Path(head) = &base.kind
        {
            for (i, arg) in args.iter().enumerate() {
                if let Some(projected) = self.scope.bracket_type(head, args.len(), i, arg) {
                    self.visit_type(&projected);
                }
            }
        }
        walk_type(self, ty);
    }
}

struct Scope<'a> {
    metadata: &'a CoreMetadata,
    module: &'a str,
    generics: &'a [verum_ast::ty::GenericParam],
    where_clause: Option<&'a verum_ast::ty::WhereClause>,
}

impl<'a> Scope<'a> {
    fn new(metadata: &'a CoreMetadata, module: &'a str) -> Self {
        Self {
            metadata,
            module,
            generics: &[],
            where_clause: None,
        }
    }

    fn with_bounds(
        &self,
        generics: &'a [verum_ast::ty::GenericParam],
        where_clause: Option<&'a verum_ast::ty::WhereClause>,
    ) -> Self {
        Self {
            metadata: self.metadata,
            module: self.module,
            generics,
            where_clause,
        }
    }

    fn callable_bound(&self, name: &str) -> Option<&'a verum_ast::Type> {
        use verum_ast::ty::{GenericParamKind, TypeBoundKind, WherePredicateKind};
        let mut found: Option<&'a verum_ast::Type> = None;
        for param in self.generics {
            if let GenericParamKind::Type {
                name: ident,
                bounds,
                ..
            } = &param.kind
                && ident.name.as_str() == name
            {
                for bound in bounds {
                    if let TypeBoundKind::Callable(ty) = &bound.kind {
                        if found.is_some() {
                            return None;
                        }
                        found = Some(ty);
                    }
                }
            }
        }
        if let Some(clause) = self.where_clause {
            for pred in &clause.predicates {
                if let WherePredicateKind::Type { ty, bounds } = &pred.kind
                    && let TypeKind::Path(path) = &ty.kind
                    && path.as_ident().is_some_and(|id| id.name.as_str() == name)
                {
                    for bound in bounds {
                        if let TypeBoundKind::Callable(bound_ty) = &bound.kind {
                            if found.is_some() {
                                return None;
                            }
                            found = Some(bound_ty);
                        }
                    }
                }
            }
        }
        found
    }

    fn resolve_type_key(&self, head: &verum_ast::ty::Path) -> Option<Text> {
        let name = head.to_string().replace("::", ".");
        let (first, tail) = name.split_once('.').unwrap_or((name.as_str(), ""));
        if let Some(bindings) = self
            .metadata
            .declaration_type_bindings
            .get(&Text::from(self.module))
            && let Some(binding) = bindings.get(&Text::from(first))
        {
            // Retain an ambiguous or unresolved lexical binding as a refusal.
            let target = binding.as_ref()?;
            return Some(if tail.is_empty() {
                target.clone()
            } else {
                format!("{target}.{tail}").into()
            });
        }
        let local = verum_common::qualified_name::qualify_module_name(self.module, &name);
        if crate::TypeChecker::metadata_type_with_declaring_key(self.metadata, &local).is_some() {
            return Some(local);
        }
        if name.contains('.') {
            let qualified = Text::from(name.as_str());
            if crate::TypeChecker::metadata_type_with_declaring_key(self.metadata, &qualified)
                .is_some()
            {
                return Some(qualified);
            }
            return None;
        }
        self.metadata
            .types
            .get(&Text::from(name.as_str()))
            .map(super::nominal_declaring_key)
    }

    // Bracket syntax in a generic argument can also denote a repeated value.
    // Only the selected declaration's parameter kind can grant it a type role.
    fn bracket_type(
        &self,
        head: &verum_ast::ty::Path,
        count: usize,
        i: usize,
        arg: &GenericArg,
    ) -> Option<verum_ast::Type> {
        if !matches!(arg, GenericArg::Const(expr) if matches!(expr.kind, verum_ast::ExprKind::Array(_)))
        {
            return None;
        }
        let key = self.resolve_type_key(head)?;
        let descriptor =
            crate::TypeChecker::metadata_type_with_declaring_key(self.metadata, &key)?;
        let is_declared_type_slot = if let Some(decl) = descriptor.source_declaration.as_ref() {
            i < count
                && count <= decl.generics.len()
                && decl.generics.as_slice()[count..].iter().all(|p| {
                    matches!(
                        p.kind,
                        verum_ast::ty::GenericParamKind::Type {
                            default: Some(_),
                            ..
                        }
                    )
                })
                && matches!(
                    decl.generics[i].kind,
                    verum_ast::ty::GenericParamKind::Type { .. }
                )
        } else {
            // `source_type_declaration` retains a source carrier for every
            // declaration with const, meta, or defaulted generic parameters
            // and for every record/protocol/newtype/tuple/unit type. A `Variant`
            // without a source carrier (such as `Maybe<T>` or `Result<T, E>`)
            // declares exclusively ordinary type parameters.
            matches!(descriptor.kind, TypeDescriptorKind::Variant { .. })
                && descriptor.generic_params.len() == count
                && i < count
        };
        if is_declared_type_slot {
            arg.type_for_declared_slot()
        } else {
            None
        }
    }
}

const MAX_ALIAS_EXPANSION_DEPTH: usize = 16;

fn compare(
    source: &verum_ast::Type,
    abi: &verum_ast::Type,
    matched: &mut usize,
    scope: &Scope,
) -> Result<(), Text> {
    compare_inner(source, abi, matched, scope, 0)
}

fn compare_inner(
    source: &verum_ast::Type,
    abi: &verum_ast::Type,
    matched: &mut usize,
    scope: &Scope,
    depth: usize,
) -> Result<(), Text> {
    if depth >= MAX_ALIAS_EXPANSION_DEPTH {
        return Ok(());
    }
    match (&source.kind, &abi.kind) {
        (
            TypeKind::Array { element, size },
            TypeKind::Array {
                element: other,
                size: Some(actual),
            },
        ) => {
            let actual = source_count(actual)?.ok_or_else(|| {
                Text::from("archive array extent is not a concrete checked integer")
            })?;
            let expected = size
                .as_ref()
                .ok_or_else(|| Text::from("source array is missing an extent"))?;
            match source_count(expected)? {
                Some(n) if n == actual => *matched += 1,
                Some(n) => {
                    return Err(format!(
                        "source array extent {n} disagrees with archive extent {actual}"
                    )
                    .into());
                }
                None => {
                    return Err(
                        "source array extent cannot establish the archive's fixed dimension".into(),
                    );
                }
            }
            compare_inner(element, other, matched, scope, depth)?;
        }
        (TypeKind::Slice(_), TypeKind::Array { size: Some(_), .. }) => {
            return Err("source slice disagrees with a fixed archive array".into());
        }
        (TypeKind::Array { element, .. } | TypeKind::Slice(element), TypeKind::Slice(other)) => {
            // The legacy slice spelling provides no evidence about this dimension.
            compare_inner(element, other, matched, scope, depth)?;
        }
        (TypeKind::Reference { inner, .. }, TypeKind::Reference { inner: other, .. })
        | (
            TypeKind::CheckedReference { inner, .. },
            TypeKind::CheckedReference { inner: other, .. },
        )
        | (
            TypeKind::UnsafeReference { inner, .. },
            TypeKind::UnsafeReference { inner: other, .. },
        )
        | (TypeKind::Ownership { inner, .. }, TypeKind::Ownership { inner: other, .. })
        | (TypeKind::Pointer { inner, .. }, TypeKind::Pointer { inner: other, .. })
        | (
            TypeKind::VolatilePointer { inner, .. },
            TypeKind::VolatilePointer { inner: other, .. },
        ) => compare_inner(inner, other, matched, scope, depth)?,
        (TypeKind::Tuple(items), TypeKind::Tuple(others)) if items.len() == others.len() => {
            for (item, other) in items.iter().zip(others) {
                compare_inner(item, other, matched, scope, depth)?;
            }
        }
        (
            TypeKind::Function {
                params,
                return_type,
                ..
            },
            TypeKind::Function {
                params: others,
                return_type: result,
                ..
            },
        )
        | (
            TypeKind::Rank2Function {
                params,
                return_type,
                ..
            },
            TypeKind::Rank2Function {
                params: others,
                return_type: result,
                ..
            },
        ) if params.len() == others.len() => {
            for (item, other) in params.iter().zip(others) {
                compare_inner(item, other, matched, scope, depth)?;
            }
            compare_inner(return_type, result, matched, scope, depth)?;
        }
        (
            TypeKind::Generic { base, args },
            TypeKind::Generic {
                base: other_base,
                args: others,
            },
        ) if let TypeKind::Path(head) = &base.kind
            && let TypeKind::Path(path) = &other_base.kind
            && (head.to_string() == path.to_string()
                || scope
                    .resolve_type_key(head)
                    .is_some_and(|key| Some(key) == scope.resolve_type_key(path)))
            && args.len() == others.len() =>
        {
            for (i, (arg, other)) in args.iter().zip(others).enumerate() {
                match (arg, other) {
                    (GenericArg::Type(ty), GenericArg::Type(other)) => {
                        compare_inner(ty, other, matched, scope, depth)?;
                    }
                    (GenericArg::Type(ty), other) => {
                        if let Some(abi_ty) = scope.bracket_type(path, others.len(), i, other) {
                            compare_inner(ty, &abi_ty, matched, scope, depth)?;
                        }
                    }
                    (arg, GenericArg::Type(other)) => {
                        if let Some(src_ty) = scope.bracket_type(head, args.len(), i, arg) {
                            compare_inner(&src_ty, other, matched, scope, depth)?;
                        }
                    }
                    (arg, other) => {
                        let source = scope.bracket_type(head, args.len(), i, arg);
                        let abi = scope.bracket_type(path, others.len(), i, other);
                        if let (Some(source), Some(abi)) = (source, abi) {
                            compare_inner(&source, &abi, matched, scope, depth)?;
                        }
                    }
                }
            }
        }
        (TypeKind::Path(head), abi_kind) => {
            if matches!(
                abi_kind,
                TypeKind::Function { .. } | TypeKind::Rank2Function { .. }
            ) && let Some(ident) = head.as_ident()
                && let Some(bound_ty) = scope.callable_bound(ident.name.as_str())
            {
                compare_inner(bound_ty, abi, matched, scope, depth + 1)?;
            } else if let Some(key) = scope.resolve_type_key(head)
                && let Some(desc) =
                    crate::TypeChecker::metadata_type_with_declaring_key(scope.metadata, &key)
                && desc.generic_params.is_empty()
            {
                let alias_scope = Scope::new(
                    scope.metadata,
                    desc.origin_module_path
                        .as_ref()
                        .filter(|p| !p.is_empty())
                        .unwrap_or(&desc.module_path),
                );
                if let Some(TypeDeclBody::Alias(target)) =
                    desc.source_declaration.as_ref().map(|d| &d.body)
                {
                    compare_inner(target, abi, matched, &alias_scope, depth + 1)?;
                } else if let TypeDescriptorKind::Alias { target } = &desc.kind
                    && let Ok(parsed) = verum_fast_parser::FastParser::new()
                        .parse_descriptor_type_str(target.as_str(), verum_ast::FileId::new(0))
                {
                    compare_inner(&parsed, abi, matched, &alias_scope, depth + 1)?;
                }
            }
        }
        (
            TypeKind::PureCallable(base)
            | TypeKind::CallableInput { domain: base, .. }
            | TypeKind::Refined { base, .. },
            _,
        ) => compare_inner(base, abi, matched, scope, depth)?,
        _ => (),
    }
    Ok(())
}

fn compare_spelling(
    source: Option<&verum_ast::Type>,
    spelling: &str,
    scope: &Scope,
) -> Result<(), Text> {
    if !spelling.contains(';') {
        return Ok(());
    }
    let mut claimed = 0;
    super::array_extents::visit_archive_extents(spelling, |_| claimed += 1)?;
    if claimed == 0 {
        return Ok(());
    }
    let mut matched = 0;
    if let Some(source) = source {
        compare(
            source,
            &verum_fast_parser::FastParser::new()
                .parse_descriptor_type_str(spelling, verum_ast::FileId::new(0))
                .map_err(|_| Text::from("invalid archive type carrying a fixed array extent"))?,
            &mut matched,
            scope,
        )?;
    }
    if matched != claimed {
        return Err("fixed archive array dimension has no corresponding source array".into());
    }
    Ok(())
}

fn callable(
    source: &verum_ast::FunctionDecl,
    source_params: &[verum_ast::decl::FunctionParam],
    params: &[super::ParamDescriptor],
    result: &str,
    scope: &Scope,
    receiver: Option<&verum_ast::Type>,
) -> Result<(), Text> {
    if !result.contains(';')
        && !params
            .iter()
            .any(|p| p.ty.contains(";") || p.declared_ty.contains(";"))
    {
        return Ok(());
    }
    if source_params.len() != params.len() {
        return Err("source argument count disagrees with its archive descriptor".into());
    }
    let fn_scope = scope.with_bounds(
        source.generics.as_slice(),
        source.generic_where_clause.as_ref(),
    );
    for (param, abi) in source_params.iter().zip(params) {
        let self_type = receiver.and_then(|target| {
            use FunctionParamKind::*;
            let inner = || Box::new(target.clone());
            Some(verum_ast::Type::new(match &param.kind {
                SelfRef | SelfRefMut => TypeKind::Reference { mutable: matches!(param.kind, SelfRefMut), inner: inner() },
                SelfRefChecked | SelfRefCheckedMut => TypeKind::CheckedReference { mutable: matches!(param.kind, SelfRefCheckedMut), inner: inner() },
                SelfRefUnsafe | SelfRefUnsafeMut => TypeKind::UnsafeReference { mutable: matches!(param.kind, SelfRefUnsafeMut), inner: inner() },
                SelfValue | SelfValueMut | SelfOwn | SelfOwnMut => return Some(target.clone()),
                Regular { .. } => return None,
            }, param.span))
        });
        let ty = match &param.kind {
            FunctionParamKind::Regular { ty, .. } => Some(ty),
            _ => self_type.as_ref(),
        };
        compare_spelling(ty, &abi.ty, &fn_scope)?;
        compare_spelling(ty, &abi.declared_ty, &fn_scope)?;
    }
    compare_spelling(source.return_type.as_ref(), result, &fn_scope)
}

pub(super) fn function(
    descriptor: &FunctionDescriptor,
    metadata: &CoreMetadata,
) -> Result<(), Text> {
    let Some(source) = &descriptor.source_signature else {
        return Ok(());
    };
    verum_ast::source_signature::validate_source_signature(
        source,
        descriptor.parent_type.is_some(),
    )?;
    let scope = Scope::new(
        metadata,
        descriptor
            .origin_module_path
            .as_ref()
            .filter(|p| !p.is_empty())
            .unwrap_or(&descriptor.module_path),
    )
    .with_bounds(
        source.generics.as_slice(),
        source.generic_where_clause.as_ref(),
    );
    let mut arrays = SourceArrays {
        scope: &scope,
        error: None,
    };
    arrays.visit_function(source);
    if let Some(err) = arrays.error {
        return Err(err);
    }
    let needs_receiver = source.params.first().is_some_and(|p| p.is_self())
        && descriptor.params.first().is_some_and(|p| p.ty.contains(";") || p.declared_ty.contains(";"));
    let receiver = if needs_receiver && let Some(parent) = &descriptor.parent_type {
        let mut receiver = None;
        let inherent = metadata.inherent_implementations.get(parent).into_iter().flatten();
        let implementations = metadata.implementations.iter().filter_map(|implementation| {
            let target = metadata.types.get(&implementation.target_type)?;
            (super::nominal_declaring_key(target) == *parent).then_some(implementation.source_implementation.as_ref()).flatten()
        });
        for header in inherent.chain(implementations).filter(|header| header.origin_module() == scope.module) {
            let block = header.declaration()?;
            if !block.items.iter().any(|item| matches!(&item.kind,
                verum_ast::decl::ImplItemKind::Function(method) if method == source)) { continue; }
            let target = match block.kind {
                verum_ast::decl::ImplKind::Inherent(ty) | verum_ast::decl::ImplKind::Protocol { for_type: ty, .. } => ty,
            };
            if receiver.as_ref().is_some_and(|previous| previous != &target) {
                return Err("array receiver has conflicting implementation declarations".into());
            }
            receiver = Some(target);
        }
        receiver
    } else { None };
    callable(
        source,
        &source.params,
        &descriptor.params,
        &descriptor.return_type,
        &scope,
        receiver.as_ref(),
    )
}

fn fields(source: &[RecordField], abi: &[FieldDescriptor], scope: &Scope) -> Result<(), Text> {
    for field in abi {
        let ty = source
            .iter()
            .find(|f| f.name.name == field.name)
            .map(|f| &f.ty);
        compare_spelling(ty, &field.ty, scope)?;
    }
    Ok(())
}

pub(super) fn nominal(descriptor: &TypeDescriptor, metadata: &CoreMetadata) -> Result<(), Text> {
    let Some(source) = &descriptor.source_declaration else {
        return Ok(());
    };
    verum_ast::source_signature::validate_source_type_declaration(source)?;
    let scope = &Scope::new(
        metadata,
        descriptor
            .origin_module_path
            .as_ref()
            .filter(|p| !p.is_empty())
            .unwrap_or(&descriptor.module_path),
    )
    .with_bounds(
        source.generics.as_slice(),
        source.generic_where_clause.as_ref(),
    );
    let mut arrays = SourceArrays { scope, error: None };
    arrays.visit_type_decl(source);
    if let Some(err) = arrays.error {
        return Err(err);
    }
    match &descriptor.kind {
        TypeDescriptorKind::Alias { target } => {
            let ty = match &source.body {
                TypeDeclBody::Alias(ty) => Some(ty),
                _ => None,
            };
            compare_spelling(ty, target, scope)?;
        }
        TypeDescriptorKind::Record { fields: abi } => {
            let original = match &source.body {
                TypeDeclBody::Record(tys) => tys.as_slice(),
                _ => &[],
            };
            fields(original, abi, scope)?;
        }
        TypeDescriptorKind::Variant { cases } => {
            for case in cases {
                let data = match &source.body {
                    TypeDeclBody::Variant(original) => original
                        .iter()
                        .find(|v| v.name.name == case.name)
                        .and_then(|v| v.data.as_ref()),
                    _ => None,
                };
                match &case.payload {
                    Some(VariantPayload::Tuple(abi)) => {
                        let original = match data {
                            Some(VariantData::Tuple(tys)) if tys.len() == abi.len() => {
                                tys.as_slice()
                            }
                            _ => &[],
                        };
                        for (i, text) in abi.iter().enumerate() {
                            compare_spelling(original.get(i), text, scope)?;
                        }
                    }
                    Some(VariantPayload::Record(abi)) => {
                        let original = match data {
                            Some(VariantData::Record(tys)) => tys.as_slice(),
                            _ => &[],
                        };
                        fields(original, abi, scope)?;
                    }
                    None => (),
                }
            }
        }
        TypeDescriptorKind::Protocol {
            required_methods, ..
        } => {
            protocol_methods(source, required_methods, scope)?;
        }
        TypeDescriptorKind::Opaque => (),
    }
    Ok(())
}

fn protocol_methods<'a>(
    source: &verum_ast::TypeDecl,
    methods: impl IntoIterator<Item = &'a super::MethodSignature>,
    scope: &Scope,
) -> Result<(), Text> {
    for method in methods {
        let original = match &source.body {
            TypeDeclBody::Protocol(body) => body.items.iter().find_map(|item| match &item.kind {
                verum_ast::decl::ProtocolItemKind::Function { decl, .. }
                    if decl.name.name == method.name =>
                {
                    Some(decl)
                }
                _ => None,
            }),
            _ => None,
        };
        if let Some(original) = original {
            // Keep an explicit ABI receiver paired with its source slot so its
            // own type is checked too. A value-only ABI starts after source self.
            let params = match original.params.split_first() {
                Some((first, rest))
                    if first.is_self() && method.dispatch.receiver.meta().has_self =>
                {
                    if method.stores_receiver() {
                        original.params.as_slice()
                    } else {
                        rest
                    }
                }
                _ if method.stores_receiver() => {
                    return Err(
                        "stored protocol receiver has no corresponding source receiver".into(),
                    );
                }
                _ => original.params.as_slice(),
            };
            callable(original, params, &method.params, &method.return_type, scope, None)?;
        } else {
            for param in &method.params {
                compare_spelling(None, &param.ty, scope)?;
                compare_spelling(None, &param.declared_ty, scope)?;
            }
            compare_spelling(None, &method.return_type, scope)?;
        }
    }
    Ok(())
}

pub(super) fn protocol(
    desc: &super::ProtocolDescriptor,
    metadata: &CoreMetadata,
) -> Result<(), Text> {
    let owner = desc
        .origin_module_path
        .as_ref()
        .filter(|p| !p.is_empty())
        .unwrap_or(&desc.module_path);
    let key = verum_common::qualified_name::qualify_module_name(owner, &desc.name);
    if let Some(source) = crate::TypeChecker::metadata_type_with_declaring_key(metadata, &key)
        .and_then(|d| d.source_declaration.as_ref())
    {
        let scope = Scope::new(metadata, owner).with_bounds(
            source.generics.as_slice(),
            source.generic_where_clause.as_ref(),
        );
        protocol_methods(
            source,
            desc.required_methods.iter().chain(&desc.default_methods),
            &scope,
        )?;
    }
    Ok(())
}

#[cfg(test)]
mod callable_array_tests {
    use super::*;

    #[test]
    fn fixed_arrays_in_contextual_and_ranked_callables_use_source_structure() {
        let metadata = CoreMetadata::default();
        let scope = Scope::new(&metadata, "sample");
        for source in [
            "async fn([Int; 4]) -> Int using [Clock]",
            "fn<T>(T, [Int; 4]) -> [Int; 4]",
        ] {
            let ast = verum_fast_parser::FastParser::new()
                .parse_type_str(source, verum_ast::FileId::new(0))
                .unwrap();
            assert!(compare_spelling(Some(&ast), source, &scope).is_ok());
            assert!(compare_spelling(Some(&ast), &source.replace("; 4", "; 5"), &scope).is_err());
            assert!(compare_spelling(None, source, &scope).is_err());
        }
    }
}
