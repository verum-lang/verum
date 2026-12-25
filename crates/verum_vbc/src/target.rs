//! Execution-target facts. Supplied by the backend, never guessed from the host
//! or serialized as host-dependent answers inside portable generic bytecode.
use crate::{
    instruction::LayoutProperty,
    module::VbcModule,
    types::{TypeId, TypeKind, TypeRef},
};
use verum_common::{OrderedMap, Text};

/// The architecture component of a target triple selects x86_64 operations.
/// Vendor, environment and OS names cannot confer an instruction set.
pub fn is_x86_64_target(triple: &str) -> bool {
    matches!(triple.split('-').next(), Some("x86_64" | "x86_64h" | "amd64"))
}

/// CPUID leaf for the maximum supported extended function.
pub const EXTENDED_CPUID_MAX: u32 = 0x8000_0000;
/// CPUID leaf containing the RDTSCP feature flag in EDX.
pub const EXTENDED_CPUID_FEATURES: u32 = 0x8000_0001;
/// Intel SDM, CPUID.80000001H:EDX.RDTSCP[27].
pub const RDTSCP_FEATURE: u32 = 1 << 27;

/// Query only supported leaves. Return registers in (EAX, EDX) order.
pub fn supports_rdtscp(mut cpuid: impl FnMut(u32) -> (u32, u32)) -> bool {
    cpuid(EXTENDED_CPUID_MAX).0 >= EXTENDED_CPUID_FEATURES
        && cpuid(EXTENDED_CPUID_FEATURES).1 & RDTSCP_FEATURE != 0
}

/// The ordered hardware outputs of a single RDTSCP observation.
pub fn rdtscp_result() -> TypeRef {
    TypeRef::Tuple([TypeRef::Concrete(TypeId::U64), TypeRef::Concrete(TypeId::U32)].into())
}

/// Immutable facts from the configured backend target machine.
#[derive(Debug, Clone)]
pub struct TargetCapabilities {
    /// Execution triple supplied by the backend, including for cross-target VM runs.
    pub triple: Text,
    /// Atomic expansion limit in the target's execution model (bits).
    pub max_atomic_bits: u32,
    /// Declaration layout, including disjoint program and data address spaces.
    pub layout: crate::target_layout::TargetLayout,
    /// Actual CPU feature catalog, with enabled and disabled entries.
    pub features: OrderedMap<Text, bool>,
}

impl TargetCapabilities {
    /// Whether the selected target enables this CPU instruction-set feature.
    pub fn has_feature(&self, name: &str) -> bool {
        self.features.get(&name.into()).copied().unwrap_or(false)
    }

    /// Atomic storage for a declared scalar. Unknown type identities are errors;
    /// non-scalar carriers are unsupported, irrespective of a coincidental size.
    pub fn has_atomic(&self, module: &VbcModule, ty: &TypeRef) -> Result<bool, Text> {
        let mut ty = ty.clone();
        for _ in 0..64 {
            match &ty {
                TypeRef::Concrete(id) | TypeRef::Instantiated { base: id, .. } => {
                    if *id == TypeId::PTR {
                        return Ok(self.supports_atomic_width(self.layout.pointer_bits()));
                    }
                    if id.is_builtin() {
                        if !id.is_integer() && *id != TypeId::BOOL {
                            return Ok(false);
                        }
                        let bytes = crate::type_layout::query_for_target(module, &ty, LayoutProperty::Size, &self.layout)
                            .ok_or_else(|| Text::from("missing scalar storage width"))?;
                        return Ok(u32::try_from(bytes.saturating_mul(8))
                            .is_ok_and(|bits| self.supports_atomic_width(bits)));
                    }
                    let declaration = module
                        .get_type(*id)
                        .ok_or_else(|| Text::from("missing atomic type declaration"))?;
                    if declaration.kind != TypeKind::Alias {
                        return Ok(false);
                    }
                    let arguments = match &ty {
                        TypeRef::Instantiated { args, .. } => args.as_slice(),
                        _ => &[],
                    };
                    if arguments.len() != declaration.type_params.len() {
                        return Err("incomplete atomic alias arguments".into());
                    }
                    let target = declaration
                        .alias_target
                        .as_ref()
                        .ok_or_else(|| Text::from("missing atomic alias target"))?;
                    ty = crate::mono::TypeSubstitution::new(&declaration.type_params, arguments)
                        .apply(target)
                        .map_err(|error| Text::from(error.to_string()))?;
                }
                TypeRef::Generic(_)
                | TypeRef::AssociatedProjection { .. }
                | TypeRef::RecordFieldProjection { .. }
                | TypeRef::ConstValue(_)
                | TypeRef::ConstSequence(_) => return Err("unresolved atomic type witness".into()),
                _ => return Ok(false),
            }
        }
        Err("atomic alias traversal limit exceeded".into())
    }

    fn supports_atomic_width(&self, bits: u32) -> bool {
        // The operation registry owns VBC's implemented widths. A target fact
        // cannot manufacture a wider interpreter/native storage operation.
        bits > 0
            && bits <= self.max_atomic_bits
            && crate::intrinsics::registry::supports_atomic_storage(bits)
    }
}
