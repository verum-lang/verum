//! Type substitution for monomorphization.

use verum_common::{List, Map};

use crate::module::FunctionDescriptor;
use crate::types::{
    MAX_TYPE_REF_DEPTH, MAX_TYPE_REF_NODES, TypeParamDescriptor, TypeParamId, TypeRef,
};

// TypeParamId uses all u16 values. Check the full wire count before any
// narrowing, allocation, hashing or choice of a declaration's parameter order.
const WITNESS_SLOTS: u64 = u16::MAX as u64 + 1;

pub(crate) fn checked_witness_count(count: u64) -> Result<usize, SubstitutionError> {
    if count > WITNESS_SLOTS {
        return Err(SubstitutionError::TooManyWitnesses { count });
    }
    usize::try_from(count).map_err(|_| SubstitutionError::TooManyWitnesses { count })
}

/// Type substitution environment for monomorphization.
///
/// Maps type parameters to concrete types.
#[derive(Clone, PartialEq, Eq)]
pub struct TypeSubstitution {
    /// Type parameter bindings: TypeParamId -> concrete TypeRef.
    bindings: Map<TypeParamId, TypeRef>,
}

impl TypeSubstitution {
    /// Creates a new substitution from type parameters and arguments.
    pub fn new(params: &[TypeParamDescriptor], args: &[TypeRef]) -> Self {
        let mut bindings = Map::new();
        for (param, arg) in params.iter().zip(args.iter()) {
            bindings.insert(param.id, arg.clone());
        }
        Self { bindings }
    }

    /// Creates a substitution from a function descriptor and type arguments.
    ///
    /// The descriptor maps compact argument positions to declaration-owned
    /// IDs, including shadowed method parameters. Descriptors without generic
    /// metadata retain the legacy positional argument convention.
    pub fn from_function(
        func: &FunctionDescriptor,
        args: &[TypeRef],
    ) -> Result<Self, SubstitutionError> {
        checked_witness_count(args.len() as u64)?;
        if args.len() <= func.type_params.len() {
            // Compact witnesses occupy declaration order, including partial
            // lists and sparse IDs. Bind in one pass, without a search per ID.
            return Ok(Self::new(&func.type_params, args));
        }
        // Legacy indexed vectors may include const slots absent from the
        // descriptor. Every available position must map to a distinct ID.
        let mut bindings = Map::new();
        for (index, arg) in (0..=u16::MAX).zip(args) {
            bindings.insert(TypeParamId(index), arg.clone());
        }
        Ok(Self { bindings })
    }

    /// Creates an empty substitution.
    pub fn empty() -> Self {
        Self {
            bindings: Map::new(),
        }
    }

    /// Adds a binding to the substitution.
    pub fn bind(&mut self, param: TypeParamId, ty: TypeRef) {
        self.bindings.insert(param, ty);
    }

    /// Gets the binding for a type parameter.
    pub fn get(&self, param: TypeParamId) -> Option<&TypeRef> {
        self.bindings.get(&param)
    }

    /// Applies the substitution to a type reference.
    ///
    /// Check the complete output shape before constructing any replacements.
    pub fn apply(&self, type_ref: &TypeRef) -> Result<TypeRef, SubstitutionError> {
        self.apply_with_members(type_ref, None)
    }

    /// Apply the selected protocol's equations in its declaration telescope.
    /// A member's caller-side value is lifted once, just like a type argument.
    pub(crate) fn apply_with_members(
        &self,
        ty: &TypeRef,
        members: Option<(TypeParamId, &std::collections::BTreeMap<String, TypeRef>)>,
    ) -> Result<TypeRef, SubstitutionError> {
        ParameterMapping::Substitute { parameters: self, members }.apply(ty)
    }

    /// Resolve one operand without copying the current frame's witnesses.
    /// Compact vectors bind only the supplied prefix of the declaration.
    /// A legacy vector longer than the roster is already indexed by slot.
    pub(crate) fn apply_in_frame(
        ty: &TypeRef,
        frame: Option<(&FunctionDescriptor, &[TypeRef])>,
    ) -> Result<TypeRef, SubstitutionError> {
        let Some((function, args)) = frame else {
            return ParameterMapping::Lift(0).apply(ty);
        };
        checked_witness_count(args.len() as u64)?;
        if args.len() > function.type_params.len() {
            return ParameterMapping::Positional(args).apply(ty);
        }
        // One root lookup never benefits from building an index. For a
        // composite operand bound the cost per node even on a wide roster.
        if args.len() <= 8 || matches!(ty, TypeRef::Generic(_)) {
            return ParameterMapping::Compact(function, args).apply(ty);
        }
        let index: Map<_, _> = function.type_params.iter().zip(args).map(|(p, arg)| (p.id, arg)).collect();
        ParameterMapping::Indexed(&index).apply(ty)
    }

    /// Returns the number of bindings.
    pub fn len(&self) -> usize {
        self.bindings.len()
    }

    /// Returns true if there are no bindings.
    pub fn is_empty(&self) -> bool {
        self.bindings.is_empty()
    }
}

/// Substitution must not silently wrap a representable type parameter index.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SubstitutionError {
    /// A legacy positional vector cannot have two entries for one binder.
    TooManyWitnesses {
        /// Number of positional witnesses before narrowing to the host index type.
        count: u64
    },
    /// Moving a free parameter under additional binders would overflow its 16-bit index.
    GenericIndexOverflow {
        /// Original parameter index before lifting.
        index: u16,
        /// Number of binder positions to add to the index.
        shift: u32,
    },
    /// Entering another binder would overflow the accumulated binder depth.
    BinderDepthOverflow,
    /// The substituted result exceeds the shared structural-depth boundary.
    TypeDepthLimit,
    /// The substituted result exceeds the shared total-component boundary.
    TypeNodeLimit,
    /// A closed sequence violates its independent payload extent or depth limit.
    ConstSequenceLimit,
    /// A fixed array extent was specialized with a negative or non-integer value.
    InvalidArrayExtent,
}

impl std::fmt::Display for SubstitutionError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::TooManyWitnesses { count } => write!(
                f,
                "VBC generic witness count {count} exceeds the {WITNESS_SLOTS} available parameter slots"
            ),
            Self::GenericIndexOverflow { index, shift } => write!(
                f,
                "type parameter index {index} cannot be lifted by {shift} in the VBC binder representation"
            ),
            Self::BinderDepthOverflow => write!(f, "VBC type binder depth is not representable"),
            Self::TypeDepthLimit => write!(
                f,
                "substituted VBC type exceeds depth limit {MAX_TYPE_REF_DEPTH}"
            ),
            Self::TypeNodeLimit => write!(
                f,
                "substituted VBC type exceeds component limit {MAX_TYPE_REF_NODES}"
            ),

            Self::InvalidArrayExtent => write!(f, "fixed array count must be a nonnegative integer"),
            Self::ConstSequenceLimit => write!(
                f,
                "substituted VBC constant sequence exceeds its structural limit"
            ),
        }
    }
}
impl std::error::Error for SubstitutionError {}

fn lifted_parameter(id: TypeParamId, shift: u32) -> Result<TypeRef, SubstitutionError> {
    u32::from(id.0)
        .checked_add(shift)
        .and_then(|index| u16::try_from(index).ok())
        .map(|index| TypeRef::Generic(TypeParamId(index)))
        .ok_or(SubstitutionError::GenericIndexOverflow { index: id.0, shift })
}

/// Move free parameters under additional binders. Local variables in nested
/// rank-2 types remain local; replacement types cannot capture those variables.
pub fn lift_free_parameters(ty: &TypeRef, amount: u32) -> Result<TypeRef, SubstitutionError> {
    validate_mapped_shape(ty, ParameterMapping::Lift(amount))?;
    lift_free_parameters_checked(ty, amount)
}

fn lift_free_parameters_checked(ty: &TypeRef, amount: u32) -> Result<TypeRef, SubstitutionError> {
    map_free_parameters(ty, 0, ParameterMapping::Lift(amount))
}

#[derive(Clone, Copy)]
enum ParameterMapping<'a> {
    Substitute {
        parameters: &'a TypeSubstitution,
        members: Option<(TypeParamId, &'a std::collections::BTreeMap<String, TypeRef>)>,
    },
    Positional(&'a [TypeRef]),
    Compact(&'a FunctionDescriptor, &'a [TypeRef]),
    Indexed(&'a Map<TypeParamId, &'a TypeRef>),
    Lift(u32),
}

impl<'a> ParameterMapping<'a> {
    fn apply(self, ty: &TypeRef) -> Result<TypeRef, SubstitutionError> {
        // At the root no binder intervenes. Resolve the slot once for both
        // passes. A replacement belongs to the caller, so even its nested
        // parameters must remain free of this substitution.
        let (ty, mapping) = match self.replacement(ty, 0) {
            Some(argument) => (argument, ParameterMapping::Lift(0)),
            None => (ty, self),
        };
        // These results occupy exactly one node at depth zero. A remaining
        // generic is either unbound or already in caller coordinates.
        const _: () = assert!(MAX_TYPE_REF_DEPTH > 0 && MAX_TYPE_REF_NODES > 0);
        match ty {
            TypeRef::Concrete(id) => return Ok(TypeRef::Concrete(*id)),
            TypeRef::Generic(id) => return Ok(TypeRef::Generic(*id)),
            TypeRef::ConstValue(value) => return Ok(TypeRef::ConstValue(*value)),
            _ => {}
        }
        validate_mapped_shape(ty, mapping)?;
        map_free_parameters(ty, 0, mapping)
    }

    fn replacement(self, ty: &TypeRef, scope: u32) -> Option<&'a TypeRef> {
        let free = |id: TypeParamId| u32::from(id.0).checked_sub(scope)
            .and_then(|index| u16::try_from(index).ok()).map(TypeParamId);
        match ty {
            TypeRef::Generic(id) => {
                let slot = free(*id)?;
                match self {
                    Self::Substitute { parameters, .. } => parameters.get(slot),
                    Self::Positional(args) => args.get(usize::from(slot.0)),
                    // Match the last write of TypeSubstitution::new, even
                    // for a hand-assembled descriptor with duplicate IDs.
                    Self::Compact(function, args) => function.type_params.iter().zip(args).rev()
                        .find_map(|(p, arg)| (p.id == slot).then_some(arg)),
                    Self::Indexed(index) => index.get(&slot).copied(),
                    Self::Lift(_) => None,
                }
            }
            TypeRef::AssociatedProjection { base, qualifier: None, assoc, args } if args.is_empty() => {
                let Self::Substitute { members, .. } = self else { return None; };
                let (subject, bindings) = members?;
                let TypeRef::Generic(id) = base.as_ref() else { return None; };
                (free(*id)? == subject).then(|| bindings.get(assoc.as_str())).flatten()
            }
            _ => None,
        }
    }
}

/// Check an incoming witness against the same limits as a substituted result.
pub(super) fn validate_witness_shape(ty: &TypeRef) -> Result<(), SubstitutionError> {
    validate_mapped_shape(ty, ParameterMapping::Lift(0))
}

/// Walk the prospective result before cloning. A replacement is simultaneous:
/// its free parameters are lifted, never substituted again.
fn validate_mapped_shape<'a>(
    ty: &'a TypeRef,
    mapping: ParameterMapping<'a>,
) -> Result<(), SubstitutionError> {
    // Keep the top work item local. A unary path, including a simultaneous
    // replacement, needs no backing storage. Siblings retain the same LIFO
    // order and the same shared output budget as the current item.
    let mut next = Some((ty, 0usize, 0u32, mapping));
    let mut pending = List::new();
    let mut remaining = MAX_TYPE_REF_NODES;
    while let Some((ty, depth, scope, mapping)) = next.take().or_else(|| pending.pop()) {
        if depth >= MAX_TYPE_REF_DEPTH {
            return Err(SubstitutionError::TypeDepthLimit);
        }
        if let TypeRef::ConstSequence(sequence) = ty {
            sequence
                .validate()
                .map_err(|_| SubstitutionError::ConstSequenceLimit)?;
        }
        if let Some(replacement) = mapping.replacement(ty, scope) {
            next = Some((replacement, depth, 0, ParameterMapping::Lift(scope)));
            continue;
        }
        if let TypeRef::Generic(id) = ty
            && u32::from(id.0) >= scope
            && let ParameterMapping::Lift(amount) = mapping
        {
            lifted_parameter(*id, amount)?;
        }
        remaining = remaining
            .checked_sub(1)
            .ok_or(SubstitutionError::TypeNodeLimit)?;
        let introduced = match ty {
            TypeRef::Rank2Function {
                type_param_count, ..
            } => u32::from(*type_param_count),
            TypeRef::Dynamic(object) => {
                // Protocol applications and equalities carry metadata even when
                // their immediate type-argument lists are empty, as in the codec.
                remaining = remaining
                    .checked_sub(object.bounds.len())
                    .and_then(|count| count.checked_sub(object.bindings.len()))
                    .ok_or(SubstitutionError::TypeNodeLimit)?;
                1
            }
            _ => 0,
        };
        let scope = scope
            .checked_add(introduced)
            .ok_or(SubstitutionError::BinderDepthOverflow)?;
        let mut exceeded = false;
        ty.for_each_child(|child| {
            if pending.len() + usize::from(next.is_some()) >= remaining {
                exceeded = true;
            } else if let Some(sibling) = next.replace((child, depth + 1, scope, mapping)) {
                pending.push(sibling);
            }
        });
        if exceeded {
            return Err(SubstitutionError::TypeNodeLimit);
        }
    }
    Ok(())
}

/// Map only free parameters, presenting their IDs in the outer scope and the
/// number of intervening binders. This is the common traversal for substitution
/// and lifting, including nested quantified functions and compound types.
fn map_free_parameters(
    ty: &TypeRef,
    depth: u32,
    map: ParameterMapping<'_>,
) -> Result<TypeRef, SubstitutionError> {
    if let Some(replacement) = map.replacement(ty, depth) {
        return lift_free_parameters_checked(replacement, depth);
    }
    Ok(match ty {
        TypeRef::Generic(id) if u32::from(id.0) >= depth => match map {
            ParameterMapping::Lift(amount) => lifted_parameter(*id, amount)?,
            _ => ty.clone(),
        },
        TypeRef::Concrete(_)
        | TypeRef::Generic(_)
        | TypeRef::ConstValue(_) | TypeRef::ConstSequence(_)
        | TypeRef::RecordFieldProjection { .. } => ty.clone(),
        TypeRef::Instantiated { base, args } if *base == crate::types::TypeId::ARRAY && args.len() == 2 => {
            let element = map_free_parameters(&args[0], depth, map)?;
            match map_free_parameters(&args[1], depth, map)? {
                TypeRef::ConstValue(value) => TypeRef::Array {
                    element: Box::new(element),
                    length: u64::try_from(value).map_err(|_| SubstitutionError::InvalidArrayExtent)?,
                },
                extent @ TypeRef::Generic(_) => TypeRef::Instantiated { base: *base, args: vec![element, extent] },
                _ => return Err(SubstitutionError::InvalidArrayExtent),
            }
        }
        TypeRef::Instantiated { base, args } => TypeRef::Instantiated {
            base: *base,
            args: args
                .iter()
                .map(|ty| map_free_parameters(ty, depth, map))
                .collect::<Result<_, _>>()?,
        },
        TypeRef::Function {
            is_async,
            params,
            return_type,
            contexts,
        } => TypeRef::Function {
            is_async: *is_async,
            params: params
                .iter()
                .map(|ty| map_free_parameters(ty, depth, map))
                .collect::<Result<_, _>>()?,
            return_type: Box::new(map_free_parameters(return_type, depth, map)?),
            contexts: contexts.clone(),
        },
        TypeRef::Rank2Function {
            is_async,
            type_param_count,
            params,
            return_type,
            contexts,
        } => {
            let depth = depth
                .checked_add(u32::from(*type_param_count))
                .ok_or(SubstitutionError::BinderDepthOverflow)?;
            TypeRef::Rank2Function {
                is_async: *is_async,
                type_param_count: *type_param_count,
                params: params
                    .iter()
                    .map(|ty| map_free_parameters(ty, depth, map))
                    .collect::<Result<_, _>>()?,
                return_type: Box::new(map_free_parameters(return_type, depth, map)?),
                contexts: contexts.clone(),
            }
        }
        TypeRef::Dynamic(object) => {
            let depth = depth.checked_add(1).ok_or(SubstitutionError::BinderDepthOverflow)?;
            TypeRef::Dynamic(object.try_map(|ty| map_free_parameters(ty, depth, map))?)
        }
        TypeRef::Reference {
            inner,
            mutability,
            tier,
        } => TypeRef::Reference {
            inner: Box::new(map_free_parameters(inner, depth, map)?),
            mutability: *mutability,
            tier: *tier,
        },
        TypeRef::Tuple(elements) => TypeRef::Tuple(
            elements
                .iter()
                .map(|ty| map_free_parameters(ty, depth, map))
                .collect::<Result<_, _>>()?,
        ),
        TypeRef::Array { element, length } => TypeRef::Array {
            element: Box::new(map_free_parameters(element, depth, map)?),
            length: *length,
        },
        TypeRef::Slice(element) => {
            TypeRef::Slice(Box::new(map_free_parameters(element, depth, map)?))
        }
        TypeRef::AssociatedProjection { base, qualifier, assoc, args } => TypeRef::AssociatedProjection {
            base: Box::new(map_free_parameters(base, depth, map)?),
            qualifier: qualifier.as_ref().map(|application| {
                Ok(crate::types::ProtocolApplication {
                    protocol: application.protocol,
                    args: application.args.iter().map(|ty| map_free_parameters(ty, depth, map)).collect::<Result<_, SubstitutionError>>()?,
                })
            }).transpose()?,
            assoc: assoc.clone(),
            args: args.iter().map(|ty| map_free_parameters(ty, depth, map)).collect::<Result<_, _>>()?,
        },
    })
}

#[cfg(test)]
mod record_projection_tests {
    use super::*;
    use crate::types::TypeId;

    #[test]
    fn record_projection_is_not_a_free_callable_parameter() {
        let projection = TypeRef::RecordFieldProjection { owner: TypeId(2048), ordinal: u32::MAX };
        let mut substitution = TypeSubstitution::empty();
        substitution.bind(TypeParamId(0), TypeRef::Concrete(TypeId::INT));
        assert_eq!(substitution.apply(&projection).unwrap(), projection);
        assert_eq!(lift_free_parameters(&projection, u32::MAX).unwrap(), projection);
        let nested = TypeRef::Rank2Function {
            is_async: false,
            type_param_count: 1,
            params: vec![TypeRef::Generic(TypeParamId(1))],
            return_type: Box::new(projection.clone()),
            contexts: Default::default(),
        };
        let expected = TypeRef::Rank2Function {
            is_async: false,
            type_param_count: 1,
            params: vec![TypeRef::Concrete(TypeId::INT)],
            return_type: Box::new(projection),
            contexts: Default::default(),
        };
        assert_eq!(substitution.apply(&nested).unwrap(), expected);
    }
}
