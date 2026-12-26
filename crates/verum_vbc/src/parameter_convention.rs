//! Executable calling-convention compatibility, independent of source typing.
use crate::{module::{FunctionDescriptor, FunctionId, VbcModule}, types::TypeRef};
use std::borrow::Cow;
use verum_common::{List, Text};

/// An executable declaration paired with the signature instantiated from it.
pub struct CallableDeclaration<'a> {
    /// The exact descriptor selected by the formation instruction.
    pub function: &'a FunctionDescriptor,
    /// Its semantic callable type after substituting the lexical witnesses.
    pub signature: TypeRef,
}

impl VbcModule {
    /// The producer selected at formation owns the environment arity, semantic
    /// signature and lexical parameter roster used by both execution tiers.
    pub fn resolve_callable_producer(
        &self, function: FunctionId, captures: usize, witnesses: &[TypeRef],
    ) -> Result<CallableDeclaration<'_>, Text> {
        let declaration = self.get_function(function).filter(|entry| entry.id == function)
            .ok_or_else(|| Text::from("callable ownership function identity is not declared"))?;
        declaration.validate_closure_environment(captures)?;
        let signature = declaration.semantic_callable_signature()
            .ok_or_else(|| Text::from("callable ownership function lacks its semantic signature"))?;
        if witnesses.len().checked_add(usize::from(declaration.invocation_type_params)) != Some(declaration.type_params.len()) {
            return Err("callable ownership has incomplete lexical witnesses".into());
        }
        let substitution = crate::mono::TypeSubstitution::new(&declaration.type_params, witnesses);
        let signature = crate::associated_types::instantiate_witness(self, &substitution, &signature)
            .map_err(|_| Text::from("callable ownership cannot instantiate its declared signature"))?;
        crate::mono::check_callable_signature(&signature)?;
        Ok(CallableDeclaration { function: declaration, signature })
    }
}

/// Compare declarations without instantiating their local quantifiers. A
/// synchronous producer satisfies an async allowance. Parameter contracts are
/// contravariant, results covariant, and non-callable components invariant.
/// A single matching activation cannot establish a declaration's rank.
pub fn validate_callable_contract(provided: &TypeRef, expected: &TypeRef) -> Result<(), Text> {
    // The shared bounded traversal rejects unresolved witnesses and limits
    // structural depth before leaf equality or this explicit work list runs.
    crate::mono::check_callable_signature(provided)?;
    crate::mono::check_callable_signature(expected)?;
    if matches!((expected, provided),
        (TypeRef::Function { .. }, TypeRef::Rank2Function { .. })
        | (TypeRef::Rank2Function { .. }, TypeRef::Function { .. })) {
        return Err("callable ownership producer does not match the parameter signature (different callable ranks)".into());
    }
    if !matches!((expected, provided),
        (TypeRef::Function { .. }, TypeRef::Function { .. })
        | (TypeRef::Rank2Function { .. }, TypeRef::Rank2Function { .. })) {
        return Err("callable ownership requires a declared function contract".into());
    }
    let mismatch = || Text::from("callable ownership producer does not match the parameter signature");
    // Keep the parameter pair and return pair of a unary call inline.
    let mut pending = smallvec::SmallVec::<[_; 2]>::new();
    pending.push((expected, provided));
    while let Some((expected, provided)) = pending.pop() {
        match (expected, provided) {
            (TypeRef::Rank2Function { type_param_count: required, .. },
             TypeRef::Rank2Function { type_param_count: supplied, .. })
                if required != supplied || *required == 0 => return Err(mismatch()),
            (TypeRef::Function { is_async: permits_async, params: ep, return_type: er, contexts: ec },
             TypeRef::Function { is_async: uses_async, params: pp, return_type: pr, contexts: pc })
            | (TypeRef::Rank2Function { is_async: permits_async, params: ep, return_type: er, contexts: ec, .. },
               TypeRef::Rank2Function { is_async: uses_async, params: pp, return_type: pr, contexts: pc, .. }) => {
                if (*uses_async && !*permits_async) || ep.len() != pp.len() || ec != pc {
                    return Err(mismatch());
                }
                pending.extend(pp.iter().zip(ep));
                pending.push((er, pr));
            }
            _ if expected == provided => (),
            _ => return Err(mismatch()),
        }
    }
    Ok(())
}

/// Recover the invocation witnesses from the complete specialization, never
/// from a register's runtime tag or from the caller's lexical parameter roster.
pub fn ranked_invocation(provided: &TypeRef, expected: &TypeRef) -> Result<List<TypeRef>, Text> {
    let mismatch = || Text::from("ranked callable does not admit this invocation signature");
    let TypeRef::Rank2Function { type_param_count, is_async, params, return_type, contexts } = provided
        else { return Err(mismatch()); };
    if *type_param_count == 0 || !crate::mono::closed_signature(provided)
        || !crate::mono::closed_signature(expected)
        || !matches!(expected, TypeRef::Function { .. })
    { return Err(mismatch()); }
    let pattern = TypeRef::Function { is_async: *is_async, params: params.clone(),
        return_type: return_type.clone(), contexts: contexts.clone() };
    let inferred = callable_instance_bindings(&pattern, expected)?;
    (0..*type_param_count).map(|slot| inferred.get(crate::types::TypeParamId(slot))
        .filter(|ty| crate::mono::closed_signature(ty)).cloned().ok_or_else(mismatch)).collect()
}

/// Named function values and ranked calls both specialize a declaration
/// against a concrete storage or invocation requirement. A type parameter
/// is fixed by the same declaration everywhere it occurs.
pub(crate) fn callable_instance_bindings(
    pattern: &TypeRef,
    expected: &TypeRef,
) -> Result<crate::mono::TypeSubstitution, Text> {
    let mismatch = || Text::from("callable does not admit this specialization");
    if !matches!((pattern, expected), (TypeRef::Function { .. }, TypeRef::Function { .. }))
        || !crate::mono::witnessed_signature(pattern)
        || !crate::mono::closed_signature(expected)
    {
        return Err(mismatch());
    }
    let mut inferred = crate::mono::TypeSubstitution::empty();
    // A producer can be more synchronous than its consumer. Discover variables
    // at corresponding type positions first, then apply the ordinary directional
    // callable contract to the complete specialization, including nested callbacks.
    fn parts(ty: &TypeRef) -> Option<(u32, &[TypeRef], &TypeRef)> {
        match ty {
            TypeRef::Function { params, return_type, .. } => Some((0, params, return_type)),
            TypeRef::Rank2Function { type_param_count, params, return_type, .. } =>
                Some((u32::from(*type_param_count), params, return_type)),
            _ => None,
        }
    }
    let mut corresponding = List::from_iter([(pattern, expected, 0u32)]);
    while let Some((formal, actual, scope)) = corresponding.pop() {
        if let (Some((fk, fp, fr)), Some((ak, ap, ar))) = (parts(formal), parts(actual)) {
            if fk != ak || fp.len() != ap.len() { return Err(mismatch()); }
            let inner = scope.checked_add(fk).ok_or_else(mismatch)?;
            corresponding.extend(fp.iter().zip(ap).map(|(f, a)| (f, a, inner)));
            corresponding.push((fr, ar, inner));
        } else if !crate::mono::match_declared_types_in_scope(formal, actual, &mut inferred, scope) {
            return Err(mismatch());
        }
    }
    let instance = inferred.apply(pattern).map_err(|_| mismatch())?;
    validate_callable_contract(&instance, expected)?;
    Ok(inferred)
}

/// A declaration flag cannot manufacture an executable parameter lifecycle.
pub fn validate_body(function: &FunctionDescriptor) -> Result<(), Text> {
    if function.invocation_type_params != 0 {
        let bad = || Text::from("invalid locally quantified closure declaration");
        let count = usize::from(function.invocation_type_params);
        let lexical = function.type_params.len().checked_sub(count).ok_or_else(bad)?;
        let mut ids = verum_common::Set::new();
        if function.closure_capture_count.is_none() || !function.has_source_body || !function.is_generic
            || function.semantic_callable_signature().is_none()
            || function.type_params.iter().any(|p| !ids.insert(p.id))
            || function.type_params[lexical..].iter().any(|p|
                !p.bounds.is_empty() || !p.type_bounds.is_empty() || p.default.is_some())
        {
            return Err(bad());
        }
    }
    if let Some(captures) = function.closure_capture_count {
        if function.params.first().is_none_or(|parameter|
            parameter.type_ref != crate::TypeRef::Concrete(crate::TypeId::PTR))
            || usize::from(captures) + function.params.len().saturating_sub(1)
                > usize::from(function.register_count)
        {
            return Err("closure environment convention requires its parameter and register layout".into());
        }
    }
    if function.owned_value_parameters
        && (!function.has_source_body
            || function.is_generator
            || function.requires_intrinsic_implementation()
            || (function.bytecode_length == 0
                && function
                    .instructions
                    .as_ref()
                    .is_none_or(|body| body.is_empty())))
    {
        return Err(
            "owned parameter convention requires its emitted eager source body".into(),
        );
    }
    Ok(())
}

/// All valid call edges factor through these declaration classes. No
/// instantiation or register value participates in this comparison.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ParameterConvention {
    Legacy,
    Owned,
    Intrinsic,
}

impl ParameterConvention {
    pub(crate) fn checked(function: &FunctionDescriptor) -> Result<Self, Text> {
        validate_body(function)?;
        Ok(if function.requires_intrinsic_implementation() {
            Self::Intrinsic
        } else if function.owned_value_parameters {
            Self::Owned
        } else {
            Self::Legacy
        })
    }

    #[inline]
    pub(crate) fn accepts(self, caller: Self) -> bool {
        self == Self::Intrinsic || (caller == Self::Owned) == (self == Self::Owned)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CallableUse {
    Declaration,
    Binding,
    Invocation,
}

impl VbcModule {
    /// Compare the declared contracts after resolving transparent aliases.
    pub fn validate_callable_contract(&self, provided: &TypeRef, expected: &TypeRef) -> Result<(), Text> {
        self.resolve_callable_use(Cow::Borrowed(provided), Cow::Borrowed(expected), CallableUse::Declaration).map(|_| ())
    }

    /// Check a producer being bound to a typed slot, copied or retired. A
    /// concrete slot can select one complete instance of a live family. Its
    /// producer retains the original declaration for subsequent activations.
    pub fn validate_callable_binding(&self, provided: &TypeRef, expected: &TypeRef) -> Result<(), Text> {
        self.resolve_callable_use(Cow::Borrowed(provided), Cow::Borrowed(expected), CallableUse::Binding).map(|_| ())
    }

    /// Only a concrete call signature can select an activation. Ordinary
    /// functions require no additional type arguments.
    pub fn callable_invocation_arguments(&self, provided: &TypeRef, expected: &TypeRef)
        -> Result<List<TypeRef>, Text> {
        self.resolve_invocation(Cow::Borrowed(provided), Cow::Borrowed(expected))
    }

    /// The VM may consume a freshly instantiated producer and a decoded
    /// operand. Persistent declarations and slot types must stay unchanged.
    pub(crate) fn resolve_invocation(&self, provided: Cow<'_, TypeRef>, expected: Cow<'_, TypeRef>)
        -> Result<List<TypeRef>, Text> {
        self.resolve_callable_use(provided, expected, CallableUse::Invocation)
    }

    fn resolve_callable_use(&self, provided: Cow<'_, TypeRef>, expected: Cow<'_, TypeRef>, usage: CallableUse)
        -> Result<List<TypeRef>, Text> {
        let normalize = |ty: Cow<'_, TypeRef>| -> Result<TypeRef, Text> {
            crate::mono::check_callable_signature(ty.as_ref())?;
            let mut result = ty.into_owned();
            crate::associated_types::normalize_for(self, &mut result, crate::associated_types::WitnessUse::CallableContract)
                .map_err(|error| Text::from(error.to_string()))?;
            Ok(result)
        };
        let provided = normalize(provided)?;
        let expected = normalize(expected)?;
        if usage == CallableUse::Invocation && !matches!(expected, TypeRef::Function { .. }) {
            return Err("callable invocation requires a concrete function signature".into());
        }
        if usage != CallableUse::Declaration && matches!(provided, TypeRef::Rank2Function { .. })
            && matches!(expected, TypeRef::Function { .. })
        {
            return ranked_invocation(&provided, &expected);
        }
        validate_callable_contract(&provided, &expected)?;
        Ok(List::new())
    }

    /// A source call must use the parameter lifecycle implemented by both
    /// declarations. Intrinsics own their independent ABI.
    pub fn validate_parameter_call(
        &self,
        caller: &FunctionDescriptor,
        callee: &FunctionDescriptor,
    ) -> Result<(), Text> {
        let from = ParameterConvention::checked(caller)?;
        if !ParameterConvention::checked(callee)?.accepts(from) {
            return Err(self.parameter_mismatch(caller, callee));
        }
        Ok(())
    }

    #[cold]
    pub(crate) fn parameter_mismatch(
        &self, caller: &FunctionDescriptor, callee: &FunctionDescriptor,
    ) -> Text {
        let label = |function: &FunctionDescriptor| {
            let name = self.get_string(function.name).unwrap_or("<unnamed>");
            format!("{name} [#{}]", function.id.0)
        };
        format!(
            "incompatible owned parameter calling conventions: {} calls {}",
            label(caller), label(callee)
        ).into()
    }
}
