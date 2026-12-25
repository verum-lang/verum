//! Declaration layout queries, separate from object allocation and List storage.
//!
//! Nominal layouts come from the declaring producer. Missing archive facts stay
//! unknown; an object's slot extent is never substituted for semantic layout.

use crate::instruction::LayoutProperty;
use crate::module::VbcModule;
use crate::target_layout::TargetLayout;
use crate::types::{CbgrTier, TypeDescriptor, TypeId, TypeKind, TypeRef};
use verum_common::layout as abi;

/// Target word properties lower directly to VBC. The archive dependency
/// collector uses the same roster so constants do not seed unrelated modules.
pub fn word_property(member: &str) -> Option<verum_ast::TypeProperty> {
    use verum_ast::TypeProperty;
    match member {
        "MIN" | "min_value" => Some(TypeProperty::Min),
        "MAX" | "max_value" => Some(TypeProperty::Max),
        "BITS" => Some(TypeProperty::Bits),
        _ => None,
    }
}

/// Resolve a portable VM declaration layout, never a native ABI.
pub fn query(module: &VbcModule, ty: &TypeRef, property: LayoutProperty) -> Option<u64> {
    query_with(ty, property, |id| module.get_type(id))
}

/// Shared producer/runtime authority; the lookup must use exact TypeIds.
pub fn query_with<'a>(
    ty: &TypeRef,
    property: LayoutProperty,
    lookup: impl Fn(TypeId) -> Option<&'a TypeDescriptor>,
) -> Option<u64> {
    query_for_target_with(ty, property, &TargetLayout::VBC, lookup)
}

/// Resolve a declaration using the selected execution machine. The same VBC
/// instruction serves direct declarations and instantiated generic witnesses.
pub fn query_for_target(
    module: &VbcModule,
    ty: &TypeRef,
    property: LayoutProperty,
    machine: &TargetLayout,
) -> Option<u64> {
    query_for_target_with(ty, property, machine, |id| module.get_type(id))
}

/// Folding a machine-specific fact here would persist it in a portable
/// function, including when that function is later imported from the stdlib.
/// Fixed-width primitive sizes and storage identities are independent.
pub fn foldable_with<'a>(
    ty: &TypeRef,
    property: LayoutProperty,
    lookup: impl Fn(TypeId) -> Option<&'a TypeDescriptor>,
) -> Option<u64> {
    query_with_machine(ty, property, None, lookup)
}

/// Selected declaration ABI for layout-sensitive compile-time expressions.
pub fn query_for_target_with<'a>(
    ty: &TypeRef,
    property: LayoutProperty,
    machine: &TargetLayout,
    lookup: impl Fn(TypeId) -> Option<&'a TypeDescriptor>,
) -> Option<u64> {
    query_with_machine(ty, property, Some(machine), lookup)
}

// An absent machine is an explicit portability check. The same resolver
// traverses aliases, managed references and arrays in both modes.
fn query_with_machine<'a>(
    ty: &TypeRef,
    property: LayoutProperty,
    machine: Option<&TargetLayout>,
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
    let facts = layout(ty, &lookup, 0, machine)?;
    let result = match property {
        LayoutProperty::Size => Some(facts.size),
        LayoutProperty::Bits => facts.size.checked_mul(8),
        LayoutProperty::Alignment => facts.alignment,
        LayoutProperty::Stride => facts.stride(),
        LayoutProperty::IsSigned | LayoutProperty::PackedArrayFormat | LayoutProperty::NativeScalarType => unreachable!("handled before layout"),
    };
    // Source properties return Int; never wrap an extent into a negative count.
    result.filter(|value| i64::try_from(*value).is_ok())
}

/// Numeric meaning of a resolved scalar, distinct from an object's storage size.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NumericRepresentation {
    /// Integer scalar with a declared range.
    Integer {
        /// Total bit width, including the sign bit for signed types.
        bits: u32,
        /// Whether the scalar represents signed integers.
        signed: bool
    },
    /// Floating-point scalar with a declared storage width.
    Float {
        /// Total bit width of the floating-point encoding.
        bits: u32
    },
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
    let id = scalar_witness_with(ty, lookup)?;
    Some(id.word_carrier().unwrap_or(id))
}

/// Resolve a declaration while preserving the selected machine's word width.
pub fn scalar_witness_with<'a>(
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
        if id.is_numeric() || id.word_carrier().is_some() || matches!(id, TypeId::BOOL | TypeId::CHAR) {
            return matches!(current, TypeRef::Concrete(_)).then_some(id);
        }
        let descriptor = lookup(id)?;
        if descriptor.kind != TypeKind::Alias { return None; }
        current = alias_target(&current, descriptor)?;
    }
    None
}

/// Resolve aliases and read the scalar width and signedness from its primitive ABI.
/// Returns `None` when the type lacks a known numeric identity or primitive size.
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
    /// Minimum or maximum integer in the declared range.
    Integer {
        /// Bound encoded in 128 bits, sign-extended for negative minima.
        raw: u128,
        /// Width of the original integer type in bits.
        bits: u32,
        /// Whether to interpret the bound as a signed integer.
        signed: bool
    },
    /// Most negative or most positive finite floating-point value.
    Float {
        /// Exact bound, widened to `f64` for a 32-bit source.
        value: f64,
        /// Width of the source format, either 32 or 64 bits.
        bits: u32
    },
}

/// Return the finite maximum when `maximum` is true and the minimum otherwise.
/// Unresolved scalars and unsupported widths have no bound here.
pub fn numeric_bound_with<'a>(
    ty: &TypeRef, maximum: bool,
    lookup: impl Fn(TypeId) -> Option<&'a TypeDescriptor>,
) -> Option<NumericBound> {
    numeric_bound_for_target_with(ty, maximum, &TargetLayout::VBC, lookup)
}

/// Resolve the declaration before reducing it to a numeric carrier. A target
/// word and a fixed-width integer can share the same VM register.
pub fn numeric_bound_for_target_with<'a>(
    ty: &TypeRef,
    maximum: bool,
    machine: &TargetLayout,
    lookup: impl Fn(TypeId) -> Option<&'a TypeDescriptor>,
) -> Option<NumericBound> {
    let scalar = scalar_witness_with(ty, &lookup)?;
    let representation = match scalar {
        TypeId::WORD_SIGNED | TypeId::WORD_UNSIGNED => NumericRepresentation::Integer {
            bits: machine.pointer_bits(),
            signed: scalar == TypeId::WORD_SIGNED,
        },
        _ => numeric_representation_with(&TypeRef::Concrete(scalar), lookup)?,
    };
    match representation {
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

/// Preserve the one distinction lost in numeric dispatch while the source and
/// its resolved signature are still together. A generic binder, a nominal
/// type with the same spelling, or a raw pointer never establishes signedness.
/// Arrays inherit the element layout. Pointee types do not affect address size.
pub(crate) fn declaration_witness(mut ty: TypeRef, source: &verum_ast::Type) -> TypeRef {
    retain_word_witness(&mut ty, source, |_| true);
    ty
}

/// A concrete substitution can shadow a primitive spelling at a call site.
/// Project the declared layout only after the caller has checked that scope.
pub(crate) fn retain_word_witness(
    mut slot: &mut TypeRef,
    mut source: &verum_ast::Type,
    unshadowed: impl Fn(&str) -> bool,
) {
    use verum_ast::ty::TypeKind as Ast;
    use verum_common::well_known_types::type_names;

    loop {
        match (&source.kind, slot) {
            (Ast::Refined { base, .. }, current) => {
                source = base;
                slot = current;
            }
            (Ast::Array { element, .. }, TypeRef::Array { element: inner, .. }) => {
                source = element;
                slot = inner;
            }
            (Ast::Path(path), TypeRef::Concrete(id)) => {
                if let Some(name) = path.as_ident()
                    && type_names::is_pointer_width_integer_type(&name.name)
                    && unshadowed(name.name.as_str())
                {
                    let word = if type_names::is_signed_integer_type(&name.name) {
                        TypeId::WORD_SIGNED
                    } else {
                        TypeId::WORD_UNSIGNED
                    };
                    if word.word_carrier() == Some(*id) || *id == TypeId::PTR {
                        *id = word;
                    }
                }
                break;
            }
            _ => break,
        }
    }
}

pub(crate) fn alias_target(ty: &TypeRef, descriptor: &TypeDescriptor) -> Option<TypeRef> {
    let args = match ty {
        TypeRef::Instantiated { args, .. } => args.as_slice(),
        _ => &[],
    };
    if args.len() != descriptor.type_params.len() {
        return None;
    }
    let target = descriptor.alias_storage_target()?;
    let substitution = crate::mono::TypeSubstitution::new(&descriptor.type_params, args);
    // Project before substitution. A binder called USize must not turn
    // a concrete UInt64 supplied by a caller into a pointer-sized integer.
    if let Some(source) = &descriptor.source_declaration
        && let verum_ast::TypeDeclBody::Alias(ast) = &source.body
    {
        return substitution.apply(&declaration_witness(target.clone(), ast)).ok();
    }
    substitution.apply(target).ok()
}

fn signedness<'a>(
    ty: &TypeRef,
    lookup: &impl Fn(TypeId) -> Option<&'a TypeDescriptor>,
    depth: usize,
) -> Option<bool> {
    if depth >= 64 { return None; }
    match ty {
        TypeRef::Concrete(id) | TypeRef::Instantiated { base: id, .. } => {
            if let Some(carrier) = id.word_carrier() {
                return Some(carrier == TypeId::I64);
            }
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

/// Checks if a type definition has @repr(C) attribute.
pub(crate) fn has_repr_c(attributes: &verum_common::List<verum_ast::attr::Attribute>) -> bool {
    attributes.iter().filter(|attr| attr.name.as_str() == "repr").any(|attr| {
        attr.args.iter().flatten().any(|arg| matches!(&arg.kind,
            verum_ast::ExprKind::Path(path) if path.as_ident().is_some_and(|id| id.as_str().eq_ignore_ascii_case("C"))
        ))
    })
}

/// Scalar storage width can be known even when ABI alignment is not.
/// A stride always requires both facts, including inside nested arrays.
#[derive(Clone, Copy)]
struct LayoutFacts {
    size: u64,
    alignment: Option<u64>,
}

impl LayoutFacts {
    fn complete((size, alignment): (u64, u64)) -> Option<Self> {
        alignment.is_power_of_two().then_some(Self { size, alignment: Some(alignment) })
    }

    fn stride(self) -> Option<u64> {
        let mask = self.alignment? - 1;
        Some(self.size.checked_add(mask)? & !mask)
    }
}

fn layout<'a>(
    ty: &TypeRef,
    lookup: &impl Fn(TypeId) -> Option<&'a TypeDescriptor>,
    depth: usize,
    machine: Option<&TargetLayout>,
) -> Option<LayoutFacts> {
    if depth >= 64 {
        return None;
    }
    match ty {
        TypeRef::Concrete(id) | TypeRef::Instantiated { base: id, .. } => {
            if *id == TypeId::PTR || id.word_carrier().is_some() {
                return LayoutFacts::complete(machine?.data_pointer().extent());
            }
            if let Some(name) = id.well_known_name()
                && let Some(size) = abi::primitive_size_by_name(name)
            {
                let alignment = if id.is_integer() || id.is_float() || matches!(*id, TypeId::BOOL | TypeId::CHAR) {
                    let Some(machine) = machine else {
                        return Some(LayoutFacts { size, alignment: None });
                    };
                    machine.scalar_alignment(size, id.is_float())?
                } else {
                    abi::primitive_alignment_by_name(name)?
                };
                return LayoutFacts::complete((size, alignment));
            }
            let descriptor = lookup(*id)?;
            if descriptor.kind == TypeKind::Alias {
                return layout(&alias_target(ty, descriptor)?, lookup, depth + 1, machine);
            }
            if machine.is_none() {
                // A slot record, tagged sum or unit has a declaration-owned
                // layout. An FFI record can have identical extents on this
                // producer, so require source evidence before exporting it.
                use verum_ast::TypeDeclBody;
                let declaration = descriptor.source_declaration.as_ref()?;
                if !matches!((descriptor.kind, &declaration.body),
                    (TypeKind::Record, TypeDeclBody::Record(_))
                    | (TypeKind::Sum, TypeDeclBody::Variant(_))
                    | (TypeKind::Unit, TypeDeclBody::Unit)
                ) || has_repr_c(&declaration.attributes) {
                    return None;
                }
            }
            let fact = descriptor.declared_layout?;
            LayoutFacts::complete((fact.size, fact.alignment))
        }
        TypeRef::Array { element, length } => {
            let facts = layout(element, lookup, depth + 1, machine)?;
            let size = facts.stride()?.checked_mul(*length)?;
            Some(LayoutFacts { size, ..facts })
        }
        TypeRef::Reference { inner, tier, .. } => {
            let fat = unsized_pointee(inner, lookup, depth + 1)?;
            if *tier != CbgrTier::Tier2 {
                // Managed references are VM carriers, not raw addresses.
                let size = if fat { abi::FAT_REF_SIZE } else { abi::THIN_REF_SIZE };
                return LayoutFacts::complete((size, abi::VALUE_SLOT_SIZE));
            }
            let machine = machine?;
            let (size, alignment) = machine.data_pointer().extent();
            if !fat { return LayoutFacts::complete((size, alignment)); }
            // A raw slice is the native pair (address, length). The ABI can
            // align a pointer differently from its same-width integer.
            let length_align = machine.scalar_alignment(size, false)?;
            let record_align = alignment.max(length_align).max(u64::from(machine.aggregate_alignment()));
            let length_offset = (size + length_align - 1) & !(length_align - 1);
            LayoutFacts::complete(((length_offset + size + record_align - 1) & !(record_align - 1), record_align))
        }
        TypeRef::Tuple(elements) => LayoutFacts::complete((
            (elements.len() as u64).checked_mul(abi::VALUE_SLOT_SIZE)?,
            abi::VALUE_SLOT_SIZE,
        )),
        TypeRef::Function { .. } | TypeRef::Rank2Function { .. } => {
            LayoutFacts::complete(machine?.program_pointer().extent())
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
            if id.well_known_name().is_some() || *id == TypeId::PTR || id.word_carrier().is_some() {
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

/// Scalar zero-bit representation shared by `InitMemory` across both tiers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ZeroScalar {
    /// Unit value (`()`).
    Unit,
    /// `Bool` (`false`).
    Bool,
    /// `Char` (`'\0'`).
    Char,
    /// Machine-word integer (`Int`, `Int8..64`, `UInt8..64`, `Byte`).
    Int,
    /// 128-bit integer (`Int128`, `UInt128`).
    Int128 {
        /// Selects `Int128` when true and `UInt128` otherwise.
        signed: bool
    },
    /// Floating-point scalar (`Float`, `Float32`, `Float64`).
    Float,
    /// Raw unsafe thin pointer (`&unsafe T`, `USize`, `ISize`, `TypeId::PTR`).
    RawPtr,
}

/// Concrete physical layout produced by `Instruction::InitMemory`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StorageInitLayout {
    /// Packed 1-byte fixed array (`[Byte; N]`, `[Int8; N]`, `[UInt8; N]`).
    PackedByteArray {
        /// Number of one-byte elements in the declaration.
        length: u64
    },
    /// Packed multi-byte numeric fixed array (`[Int16..64; N]`, `[Float32/64; N]`).
    PackedTypedArray {
        /// Bytes occupied by one packed element.
        width: usize,
        /// Whether elements use a floating-point encoding.
        float: bool,
        /// Element count before multiplying by the byte width.
        length: u64
    },
    /// Non-packed fixed array stored as canonical List of `length` Value slots.
    SlotArray {
        /// Layout used to initialize each individual value slot.
        element: Box<StorageInitLayout>,
        /// Number of slots required by the fixed-size declaration.
        length: u64
    },
    /// Single-register scalar or null raw pointer.
    Scalar(ZeroScalar),
    /// Nominal record/newtype heap object with field layouts in declaration order.
    Record {
        /// Nominal type assigned to the initialized object.
        type_id: TypeId,
        /// Field layouts after substituting the owner's type arguments.
        fields: Vec<StorageInitLayout>
    },
    /// Tuple heap object (`TypeId::TUPLE`) with element layouts in positional order.
    Tuple(Vec<StorageInitLayout>),
}

/// Resolve the `InitMemory` storage layout using a module's exact type table.
pub fn storage_init_layout(
    module: &VbcModule,
    ty: &TypeRef,
) -> Result<Option<StorageInitLayout>, &'static str> {
    storage_init_layout_with(ty, |id| module.get_type(id))
}

/// Shared producer/validator/runtime authority for `zeroed`/`uninit` storage.
/// Returns `Ok(None)` only when an open generic parameter defers concreteness.
/// Unsupported concrete layouts (managed CBGR references, slices, functions,
/// `Text`, `List`, `Map`, sums, protocols) are rejected with `Err`.
pub fn storage_init_layout_with<'a>(
    ty: &TypeRef,
    lookup: impl Fn(TypeId) -> Option<&'a TypeDescriptor>,
) -> Result<Option<StorageInitLayout>, &'static str> {
    storage_init_layout_inner(ty, &lookup, 0)
}

fn storage_init_layout_inner<'a>(
    ty: &TypeRef,
    lookup: &impl Fn(TypeId) -> Option<&'a TypeDescriptor>,
    depth: usize,
) -> Result<Option<StorageInitLayout>, &'static str> {
    if depth >= 64 {
        return Err("storage initialization layout nesting exceeds depth limit");
    }
    match ty {
        TypeRef::Generic(_)
        | TypeRef::AssociatedProjection { .. }
        | TypeRef::RecordFieldProjection { .. }
        | TypeRef::ConstValue(_)
        | TypeRef::ConstSequence(_) => Ok(None),
        TypeRef::Reference { tier: CbgrTier::Tier2, inner, .. } => {
            match unsized_pointee(inner, lookup, depth + 1) {
                None => Ok(None),
                Some(false) => Ok(Some(StorageInitLayout::Scalar(ZeroScalar::RawPtr))),
                Some(true) => Err("zeroed/uninit does not support unsized raw pointers"),
            }
        }
        TypeRef::Reference { .. } => {
            Err("zeroed/uninit cannot initialize managed CBGR references")
        }
        TypeRef::Slice(_) | TypeRef::Dynamic(_) => {
            Err("zeroed/uninit requires a statically sized storage type")
        }
        TypeRef::Function { .. } | TypeRef::Rank2Function { .. } => {
            Err("zeroed/uninit cannot initialize function values")
        }
        TypeRef::Array { element, length } => {
            if let Some(packed) = crate::array_storage::PackedElement::for_declaration(element, lookup) {
                let bytes = length
                    .checked_mul(packed.width as u64)
                    .filter(|&n| n <= isize::MAX as u64)
                    .ok_or("array storage size overflow")?;
                let _ = bytes;
                if packed.width == 1 {
                    return Ok(Some(StorageInitLayout::PackedByteArray { length: *length }));
                }
                return Ok(Some(StorageInitLayout::PackedTypedArray {
                    width: packed.width,
                    float: packed.float,
                    length: *length,
                }));
            }
            let Some(elem_layout) = storage_init_layout_inner(element, lookup, depth + 1)? else {
                return Ok(None);
            };
            length
                .checked_mul(abi::VALUE_SLOT_SIZE)
                .filter(|&n| n <= isize::MAX as u64)
                .ok_or("array storage size overflow")?;
            Ok(Some(StorageInitLayout::SlotArray {
                element: Box::new(elem_layout),
                length: *length,
            }))
        }
        TypeRef::Tuple(elements) => {
            if elements.is_empty() {
                return Ok(Some(StorageInitLayout::Scalar(ZeroScalar::Unit)));
            }
            let mut layouts = Vec::with_capacity(elements.len());
            let mut has_open = false;
            for element in elements {
                match storage_init_layout_inner(element, lookup, depth + 1)? {
                    Some(layout) => layouts.push(layout),
                    None => has_open = true,
                }
            }
            if has_open {
                return Ok(None);
            }
            Ok(Some(StorageInitLayout::Tuple(layouts)))
        }
        TypeRef::Concrete(id) | TypeRef::Instantiated { base: id, .. } => {
            if matches!(ty, TypeRef::Concrete(_)) {
                match *id {
                    TypeId::UNIT => return Ok(Some(StorageInitLayout::Scalar(ZeroScalar::Unit))),
                    TypeId::BOOL => return Ok(Some(StorageInitLayout::Scalar(ZeroScalar::Bool))),
                    TypeId::CHAR => return Ok(Some(StorageInitLayout::Scalar(ZeroScalar::Char))),
                    TypeId::PTR => return Ok(Some(StorageInitLayout::Scalar(ZeroScalar::RawPtr))),
                    TypeId::I128 => {
                        return Ok(Some(StorageInitLayout::Scalar(ZeroScalar::Int128 {
                            signed: true,
                        })));
                    }
                    TypeId::U128 => {
                        return Ok(Some(StorageInitLayout::Scalar(ZeroScalar::Int128 {
                            signed: false,
                        })));
                    }
                    _ if id.is_integer() || id.word_carrier().is_some() => {
                        return Ok(Some(StorageInitLayout::Scalar(ZeroScalar::Int)));
                    }
                    _ if id.is_float() => {
                        return Ok(Some(StorageInitLayout::Scalar(ZeroScalar::Float)));
                    }
                    TypeId::TEXT
                    | TypeId::NEVER
                    | TypeId::RESERVED
                    | TypeId::TOKEN_STREAM
                    | TypeId::TOKEN
                    | TypeId::TOKEN_KIND
                    | TypeId::SPAN => {
                        return Err("zeroed/uninit cannot initialize managed runtime types");
                    }
                    _ => {}
                }
            }
            if id.is_semantic_type() || *id == TypeId::TEXT || *id == TypeId::NEVER {
                return Err("zeroed/uninit cannot initialize managed containers or sum types");
            }
            let descriptor = lookup(*id)
                .ok_or("zeroed/uninit requires a declared type layout")?;
            match descriptor.kind {
                TypeKind::Unit => Ok(Some(StorageInitLayout::Scalar(ZeroScalar::Unit))),
                TypeKind::Alias => {
                    let Some(target) = alias_target(ty, descriptor) else {
                        return if ty.is_generic() {
                            Ok(None)
                        } else {
                            Err("zeroed/uninit alias target could not be resolved")
                        };
                    };
                    storage_init_layout_inner(&target, lookup, depth + 1)
                }
                TypeKind::Record | TypeKind::Newtype | TypeKind::Tuple => {
                    let args = match ty {
                        TypeRef::Instantiated { args, .. } => args.as_slice(),
                        _ => &[],
                    };
                    if args.len() != descriptor.type_params.len() {
                        return Err("zeroed/uninit generic record requires exact type arguments");
                    }
                    let subst = crate::mono::TypeSubstitution::new(&descriptor.type_params, args);
                    let mut fields = Vec::with_capacity(descriptor.fields.len());
                    let mut has_open = false;
                    for field in &descriptor.fields {
                        let declared = field.declaration_type.as_ref().unwrap_or(&field.type_ref);
                        let concrete = subst
                            .apply(declared)
                            .map_err(|_| "zeroed/uninit field substitution failed")?;
                        match storage_init_layout_inner(&concrete, lookup, depth + 1)? {
                            Some(layout) => fields.push(layout),
                            None => has_open = true,
                        }
                    }
                    if has_open {
                        return Ok(None);
                    }
                    Ok(Some(StorageInitLayout::Record {
                        type_id: *id,
                        fields,
                    }))
                }
                TypeKind::Sum
                | TypeKind::Protocol
                | TypeKind::Primitive
                | TypeKind::Array
                | TypeKind::Tensor
                | TypeKind::Slice
                | TypeKind::Function => {
                    Err("zeroed/uninit does not support sum, protocol, slice, function, or unlowered nominal types")
                }
            }
        }
    }
}
