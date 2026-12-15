//! Declaration layout queries, separate from object allocation and List storage.
//!
//! Nominal layouts come from the declaring producer. Missing archive facts stay
//! unknown; an object's slot extent is never substituted for semantic layout.

use crate::instruction::LayoutProperty;
use crate::module::VbcModule;
use crate::types::{CbgrTier, TypeDescriptor, TypeId, TypeKind, TypeRef};
use verum_common::layout as abi;

/// Resolve a layout query using a module's exact nominal identities.
pub fn query(module: &VbcModule, ty: &TypeRef, property: LayoutProperty) -> Option<u64> {
    query_with(ty, property, |id| module.get_type(id))
}

/// Shared producer/runtime authority; the lookup must use exact TypeIds.
pub fn query_with<'a>(
    ty: &TypeRef,
    property: LayoutProperty,
    lookup: impl Fn(TypeId) -> Option<&'a TypeDescriptor>,
) -> Option<u64> {
    if property == LayoutProperty::NativeScalarType {
        if ty.is_generic() { return None; }
        let scalar = scalar_identity_with(ty, lookup)
            .filter(|id| crate::module::CType::native_scalar(*id).is_some());
        return Some(u64::from(scalar.unwrap_or(TypeId::UNIT).0));
    }
    if property == LayoutProperty::PackedArrayFormat {
        if ty.is_generic() { return None; }
        let layout = crate::array_storage::PackedElement::for_declaration(ty, lookup);
        return Some(layout.map_or(0, |scalar| u64::from(scalar.format())));
    }
    if property == LayoutProperty::IsSigned {
        return signedness(ty, &lookup, 0).map(u64::from);
    }
    let (size, alignment) = layout(ty, &lookup, 0)?;
    if alignment == 0 || !alignment.is_power_of_two() {
        return None;
    }
    let result = match property {
        LayoutProperty::Size => Some(size),
        LayoutProperty::Bits => size.checked_mul(8),
        LayoutProperty::Alignment => Some(alignment),
        LayoutProperty::Stride => size
            .checked_add(alignment - 1)
            .map(|n| n & !(alignment - 1)),
        LayoutProperty::IsSigned | LayoutProperty::PackedArrayFormat | LayoutProperty::NativeScalarType => unreachable!("handled before layout"),
    };
    // Source properties return Int; never wrap an extent into a negative count.
    result.filter(|value| i64::try_from(*value).is_ok())
}

/// Numeric meaning of a resolved scalar, distinct from an object's storage size.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NumericRepresentation {
    Integer { bits: u32, signed: bool },
    Float { bits: u32 },
}

/// Resolve numeric identity through exact alias declarations. A record with
/// integer-sized storage does not acquire scalar meaning. Traversal shares
/// layout queries' resource bound and uses no recursive call stack.
pub fn numeric_identity_with<'a>(
    ty: &TypeRef,
    lookup: impl Fn(TypeId) -> Option<&'a TypeDescriptor>,
) -> Option<TypeId> {
    scalar_identity_with(ty, lookup).filter(|id| id.is_numeric())
}

fn scalar_identity_with<'a>(
    ty: &TypeRef,
    lookup: impl Fn(TypeId) -> Option<&'a TypeDescriptor>,
) -> Option<TypeId> {
    let mut current = ty.clone();
    for _ in 0..64 {
        let id = match &current {
            TypeRef::Concrete(id) => *id,
            TypeRef::Instantiated { base, .. } => *base,
            _ => return None,
        };
        if id.is_numeric() || matches!(id, TypeId::BOOL | TypeId::CHAR) {
            return matches!(current, TypeRef::Concrete(_)).then_some(id);
        }
        let descriptor = lookup(id)?;
        if descriptor.kind != TypeKind::Alias { return None; }
        current = alias_target(&current, descriptor)?;
    }
    None
}

pub fn numeric_representation_with<'a>(
    ty: &TypeRef,
    lookup: impl Fn(TypeId) -> Option<&'a TypeDescriptor>,
) -> Option<NumericRepresentation> {
    let id = numeric_identity_with(ty, lookup)?;
    let name = id.well_known_name()?;
    let bits = u32::try_from(abi::primitive_size_by_name(name)?.checked_mul(8)?).ok()?;
    if id.is_integer() {
        Some(NumericRepresentation::Integer {
            bits,
            signed: verum_common::well_known_types::type_names::is_signed_integer_type(name),
        })
    } else {
        Some(NumericRepresentation::Float { bits })
    }
}

/// Register slots belonging to a declared source parameter retain its
/// precision and binder identity. An erased ABI slot has no such authority.
pub(crate) fn check_float_parameter(
    module: &VbcModule, function: &crate::module::FunctionDescriptor,
    source: crate::instruction::Reg, operand: &TypeRef,
) -> Result<(), &'static str> {
    let Some(parameter) = function.semantic_parameter_types()
        .and_then(|params| params.get(usize::from(source.0)))
        .and_then(Option::as_ref) else { return Ok(()); };
    if parameter == operand { return Ok(()); }
    let width = |ty| float_math_width_with(ty, |id| module.get_type(id));
    if let Some(bits) = width(parameter)? && Some(bits) == width(operand)? {
        return Ok(());
    }
    Err("floating type witness conflicts with the declared parameter")
}

/// Only a direct generic binder can defer integer selection. The VM and LLVM
/// operate on one machine word, so a wide integer needs its own operation.
pub fn bounded_integer_with<'a>(
    ty: &TypeRef,
    lookup: impl Fn(TypeId) -> Option<&'a TypeDescriptor>,
) -> Result<Option<(u32, bool)>, &'static str> {
    if matches!(ty, TypeRef::Generic(_)) {
        return Ok(None);
    }
    match numeric_representation_with(ty, lookup) {
        Some(NumericRepresentation::Integer {
            bits: bits @ (8 | 16 | 32 | 64),
            signed,
        }) => Ok(Some((bits, signed))),
        _ => Err("bounded arithmetic requires an 8, 16, 32 or 64 bit integer"),
    }
}

/// Width, signedness and binder identity are all part of this operand.
pub fn check_integer_parameter(
    module: &VbcModule,
    function: &crate::module::FunctionDescriptor,
    source: crate::instruction::Reg,
    operand: &TypeRef,
) -> Result<(), &'static str> {
    let Some(parameter) = function
        .semantic_parameter_types()
        .and_then(|params| params.get(usize::from(source.0)))
        .and_then(Option::as_ref)
    else {
        return Ok(());
    };
    if parameter == operand {
        return Ok(());
    }
    let layout = |ty| bounded_integer_with(ty, |id| module.get_type(id));
    if let Some(actual) = layout(parameter)?
        && Some(actual) == layout(operand)?
    {
        return Ok(());
    }
    Err("bounded arithmetic witness conflicts with the declared parameter")
}
/// Resolve an exp10 or remquo operand. Only an actual binder, never an
/// arbitrary generic container, can defer choosing the precision.
pub fn float_math_width_with<'a>(
    ty: &TypeRef,
    lookup: impl Fn(TypeId) -> Option<&'a TypeDescriptor>,
) -> Result<Option<crate::instruction::FloatWidth>, &'static str> {
    if matches!(ty, TypeRef::Generic(_)) { return Ok(None); }
    match numeric_identity_with(ty, lookup) {
        Some(TypeId::F32) => Ok(Some(crate::instruction::FloatWidth::F32)),
        Some(TypeId::F64) => Ok(Some(crate::instruction::FloatWidth::F64)),
        _ => Err("floating operation requires Float32 or Float64"),
    }
}

/// A bitcast changes the interpretation of one scalar payload. Only an unbound
/// witness may postpone this check. Equal storage sizes do not establish numeric
/// identity for references, records, resource handles or the shared PTR carrier.
pub fn scalar_bitcast_with<'a>(
    source: &TypeRef,
    target: &TypeRef,
    lookup: impl Fn(TypeId) -> Option<&'a TypeDescriptor>,
) -> Result<Option<(NumericRepresentation, NumericRepresentation)>, &'static str> {
    let representation = |ty: &TypeRef| {
        if ty.is_generic() && matches!(ty, TypeRef::Generic(_) | TypeRef::Instantiated { .. }) {
            return Ok(None);
        }
        numeric_representation_with(ty, &lookup)
            .map(Some)
            .ok_or("bitcast requires declared numeric scalars")
    };
    let (Some(source), Some(target)) = (representation(source)?, representation(target)?) else {
        return Ok(None);
    };
    let width = |representation| match representation {
        NumericRepresentation::Integer { bits, .. } | NumericRepresentation::Float { bits } => bits,
    };
    if width(source) != width(target) {
        return Err("bitcast requires equal scalar widths");
    }
    Ok(Some((source, target)))
}

/// Exact finite scalar bound, before either tier chooses its value carrier.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum NumericBound {
    Integer { raw: u128, bits: u32, signed: bool },
    Float { value: f64, bits: u32 },
}

pub fn numeric_bound_with<'a>(
    ty: &TypeRef, maximum: bool,
    lookup: impl Fn(TypeId) -> Option<&'a TypeDescriptor>,
) -> Option<NumericBound> {
    match numeric_representation_with(ty, lookup)? {
        NumericRepresentation::Integer { bits, signed } => {
            if !(1..=128).contains(&bits) { return None; }
            // No shift by the carrier width, and no negation of signed MIN.
            let mask = u128::MAX >> (128 - bits);
            let raw = if signed {
                let upper = (mask >> 1) as i128;
                (if maximum { upper } else { -upper - 1 }) as u128
            } else if maximum { mask } else { 0 };
            Some(NumericBound::Integer { raw, bits, signed })
        }
        NumericRepresentation::Float { bits } => {
            let value = match (bits, maximum) {
                (32, false) => f64::from(f32::MIN), (32, true) => f64::from(f32::MAX),
                (64, false) => f64::MIN, (64, true) => f64::MAX,
                _ => return None,
            };
            Some(NumericBound::Float { value, bits })
        }
    }
}

fn alias_target(ty: &TypeRef, descriptor: &TypeDescriptor) -> Option<TypeRef> {
    let args = match ty {
        TypeRef::Instantiated { args, .. } => args.as_slice(),
        _ => &[],
    };
    if args.len() != descriptor.type_params.len() {
        return None;
    }
    crate::mono::TypeSubstitution::new(&descriptor.type_params, args)
        .apply(descriptor.alias_storage_target()?).ok()
}

fn signedness<'a>(
    ty: &TypeRef,
    lookup: &impl Fn(TypeId) -> Option<&'a TypeDescriptor>,
    depth: usize,
) -> Option<bool> {
    if depth >= 64 { return None; }
    match ty {
        TypeRef::Concrete(id) | TypeRef::Instantiated { base: id, .. } => {
            if let Some(name) = id.well_known_name() {
                return Some(id.is_float() || verum_common::well_known_types::type_names::is_signed_integer_type(name));
            }
            let descriptor = lookup(*id)?;
            if descriptor.kind == TypeKind::Alias {
                signedness(&alias_target(ty, descriptor)?, lookup, depth + 1)
            } else {
                Some(false)
            }
        }
        TypeRef::Generic(_) | TypeRef::AssociatedProjection { .. } | TypeRef::RecordFieldProjection { .. }
        | TypeRef::ConstValue(_) | TypeRef::ConstSequence(_) | TypeRef::Dynamic(_) => None,
        TypeRef::Array { .. } | TypeRef::Slice(_) | TypeRef::Reference { .. } | TypeRef::Tuple(_)
        | TypeRef::Function { .. } | TypeRef::Rank2Function { .. } => Some(false),
    }
}

fn layout<'a>(
    ty: &TypeRef,
    lookup: &impl Fn(TypeId) -> Option<&'a TypeDescriptor>,
    depth: usize,
) -> Option<(u64, u64)> {
    if depth >= 64 {
        return None;
    }
    match ty {
        TypeRef::Concrete(id) | TypeRef::Instantiated { base: id, .. } => {
            if *id == TypeId::PTR {
                return Some((abi::POINTER_SIZE, abi::POINTER_SIZE));
            }
            if let Some(name) = id.well_known_name()
                && let Some(size) = abi::primitive_size_by_name(name)
            {
                return Some((size, abi::primitive_alignment_by_name(name)?));
            }
            let descriptor = lookup(*id)?;
            if descriptor.kind == TypeKind::Alias {
                return layout(&alias_target(ty, descriptor)?, lookup, depth + 1);
            }
            descriptor
                .declared_layout
                .map(|fact| (fact.size, fact.alignment))
        }
        TypeRef::Array { element, length } => {
            let (size, alignment) = layout(element, lookup, depth + 1)?;
            if alignment == 0 || !alignment.is_power_of_two() {
                return None;
            }
            let stride = size.checked_add(alignment - 1)? & !(alignment - 1);
            Some((stride.checked_mul(*length)?, alignment))
        }
        TypeRef::Reference { inner, tier, .. } => {
            let fat = unsized_pointee(inner, lookup, depth + 1)?;
            let size = match (tier, fat) {
                (CbgrTier::Tier2, false) => abi::POINTER_SIZE,
                (CbgrTier::Tier2, true) => abi::SLICE_FAT_PTR_SIZE,
                (_, false) => abi::THIN_REF_SIZE,
                (_, true) => abi::FAT_REF_SIZE,
            };
            Some((size, abi::POINTER_SIZE))
        }
        TypeRef::Tuple(elements) => Some((
            (elements.len() as u64).checked_mul(abi::VALUE_SLOT_SIZE)?,
            abi::VALUE_SLOT_SIZE,
        )),
        TypeRef::Function { .. } | TypeRef::Rank2Function { .. } => {
            Some((abi::POINTER_SIZE, abi::POINTER_SIZE))
        }
        TypeRef::Generic(_)
        | TypeRef::Slice(_)
        | TypeRef::AssociatedProjection { .. }
        | TypeRef::RecordFieldProjection { .. }
        | TypeRef::ConstValue(_) | TypeRef::ConstSequence(_) | TypeRef::Dynamic(_) => None,
    }
}

// Pointee classification follows alias declarations too: `&Alias<[T]>` is
// still fat. Unknown declarations/generics cannot silently become thin.
fn unsized_pointee<'a>(
    ty: &TypeRef,
    lookup: &impl Fn(TypeId) -> Option<&'a TypeDescriptor>,
    depth: usize,
) -> Option<bool> {
    if depth >= 64 {
        return None;
    }
    match ty {
        TypeRef::Slice(_) | TypeRef::Dynamic(_) => Some(true),
        TypeRef::Generic(_) | TypeRef::AssociatedProjection { .. }
        | TypeRef::RecordFieldProjection { .. } => None,
        TypeRef::Concrete(id) | TypeRef::Instantiated { base: id, .. } => {
            if id.well_known_name().is_some() || *id == TypeId::PTR {
                return Some(false);
            }
            let descriptor = lookup(*id)?;
            if descriptor.kind == TypeKind::Alias {
                return unsized_pointee(&alias_target(ty, descriptor)?, lookup, depth + 1);
            }
            Some(descriptor.kind == TypeKind::Protocol)
        }
        _ => Some(false),
    }
}
