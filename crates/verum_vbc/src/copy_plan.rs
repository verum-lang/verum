//! Declaration-owned copy operations. Recursive types form a finite graph;
//! interpreting that graph must never traverse borrowed storage.
use crate::{
    associated_types::{instantiate_storage, instantiate_witness},
    module::{FunctionId, VbcModule},
    mono::TypeSubstitution,
    types::{BuiltinValueStorage, FieldDescriptor, MAX_TYPE_REF_NODES, TypeId, TypeKind, TypeRef, VariantKind},
};
use verum_common::{
    List, Map, Maybe, ResourceDiscipline, Text,
    well_known_types::{RuntimeCopyStorage, WellKnownType},
};

/// Shared execution policy for one typed copy, in either tier. Exhaustion is
/// a runtime resource diagnostic, not a restriction on recursive language types.
/// Work bounds both visited edges and the explicit temporary workspace. There is
/// no independent type/value nesting limit and no use of the native call stack.
/// Allocation bytes count copied payload/backing capacity, excluding backend headers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CopyLimits {
    /// Maximum traversal work and temporary workspace for a single copy.
    pub max_work: usize,
    /// Maximum total bytes of payload and backing storage the copy may allocate.
    pub max_allocation_bytes: usize,
}
/// Default per-copy budget of 2²⁰ work units and 64 MiB of backing storage.
pub const DEFAULT_COPY_LIMITS: CopyLimits = CopyLimits {
    max_work: 1 << 20,
    max_allocation_bytes: 64 << 20,
};

/// Internal operation failure shared by execution tiers. Zero denotes success
/// in the native checked helper; these codes are not serialized bytecode ABI.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum CopyFailure {
    /// The runtime value cannot be read as the storage specified by the plan.
    InvalidStorage = 1,
    /// An owned edge leads back to storage already on the active copy path.
    OwnedCycle = 2,
    /// Traversal or temporary workspace would exceed [`CopyLimits::max_work`].
    WorkLimit = 3,
    /// The next allocation would exceed [`CopyLimits::max_allocation_bytes`].
    AllocationLimit = 4,
    /// The allocator could not provide storage for this operation.
    AllocationFailure = 5,
    /// The shared counter is zero or cannot be incremented without overflow.
    RetainRefused = 6,
    /// Undoing a retain could no longer establish a live original owner.
    RollbackFailure = 7,
}
impl CopyFailure {
    /// All failure cases in ascending order of their native status codes.
    pub const ALL: [Self; 7] = [
        Self::InvalidStorage,
        Self::OwnedCycle,
        Self::WorkLimit,
        Self::AllocationLimit,
        Self::AllocationFailure,
        Self::RetainRefused,
        Self::RollbackFailure,
    ];
    /// Diagnostic text for this failure in either execution tier.
    pub const fn message(self) -> &'static str {
        match self {
            Self::InvalidStorage => "typed copy requires valid declared owned storage",
            Self::OwnedCycle => "typed copy encountered a cycle in owned storage",
            Self::WorkLimit => "typed copy exhausted its work budget",
            Self::AllocationLimit => "typed copy exhausted its allocation budget",
            Self::AllocationFailure => "typed copy could not allocate operation storage",
            Self::RetainRefused => "retain_copy requires a nonzero, non-overflowing UInt32 counter",
            Self::RollbackFailure => "retained-copy rollback lost its live original owner",
        }
    }
}

/// Index in a checked copy plan. Node zero describes the requested value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct NodeId(pub usize);

/// The storage operation established by one exact source declaration.
#[derive(Clone, Debug)]
pub enum CopyNode {
    /// Retain the producer-issued tensor allocation in an independent owning handle.
    TensorStorage,
    /// Scalars and explicit references retain their carrier.
    Identity,
    /// Immediate text retains its codec value; a record receives independent
    /// mutable storage. This operation does not call a user Clone method.
    Text,
    /// The signature is necessary, but not sufficient: execution must also
    /// establish an exact producer with no owned captured environment.
    Callable(TypeRef),
    /// An explicit alias preserves the target's copy operation.
    Alias(NodeId),
    /// Record and tuple slots in declaration order.
    Record {
        /// Declaration that defines the ordered slots of this value.
        owner: TypeId,
        /// Copy operation for each slot after substituting type arguments.
        fields: List<NodeId>
    },
    /// The runtime tag chooses one of these declared payloads.
    Sum {
        /// Sum declaration that assigns the runtime tags.
        owner: TypeId,
        /// Each tag paired with its payload operations, empty for unit variants.
        variants: List<(u32, List<NodeId>)>,
    },
    /// The source List declaration authorizes its owned element storage.
    List {
        /// Declaration that supplies the list's runtime representation.
        owner: TypeId,
        /// Operation applied to each initialized element.
        element: NodeId
    },
    /// The Map owns both the key and value of every occupied bucket.
    Map {
        /// Declaration that supplies the map's runtime representation.
        owner: TypeId,
        /// Operation applied to the key of an occupied bucket.
        key: NodeId,
        /// Operation applied to the corresponding mapped value.
        value: NodeId,
    },
    /// A deque owns its initialized ring elements, never the spare capacity.
    Deque {
        /// Declaration that supplies the deque's ring storage.
        owner: TypeId,
        /// Operation applied to each element in the live part of the ring.
        element: NodeId
    },
    /// The selected array storage supplies its initialized prefix.
    Array {
        /// Copy operation for the declared element type.
        element: NodeId,
        /// Element count required by a fixed-size declaration, if present.
        fixed_length: Option<u64>,
        /// Scalar encoding when the declaration permits packed storage.
        packed: Option<crate::array_storage::PackedElement>,
    },
    /// Shared ownership is retained by its exact source Clone implementation.
    Shared {
        /// Handle declaration that selects the retain operation.
        owner: TypeId,
        /// Resolved `Clone` body for this receiver.
        function: FunctionId,
        /// Concrete arguments in the order of the selected body's type parameters.
        type_args: List<TypeRef>,
        /// Evidence that this specialization forwards exactly one `RetainCopy`.
        contract: crate::retain_forward::RetainForward,
    },
}

/// A bounded, fully resolved graph. Back-edges express recursive declarations.
#[derive(Clone, Debug)]
pub struct CopyPlan {
    /// Operations indexed by [`NodeId`], starting with the root value at index zero.
    pub nodes: List<CopyNode>,
}

/// The copy operation selected for a canonical primitive. An unknown owner
/// requires its full declaration, and may execute a retain operation.
pub(crate) fn builtin_copy_node(owner: TypeId) -> Option<CopyNode> {
    // The language tensor has a compiler-owned carrier and no source
    // descriptor. The storage plan checks the live handle before use.
    if owner == TypeId::TENSOR { return Some(CopyNode::TensorStorage); }
    Some(match owner.builtin_value_storage()? {
        BuiltinValueStorage::Immediate => CopyNode::Identity,
        BuiltinValueStorage::Text => CopyNode::Text,
    })
}

struct Builder<'a> {
    module: &'a VbcModule,
    types: List<TypeRef>,
    indices: Map<TypeRef, NodeId>,
}

impl Builder<'_> {
    fn intern(&mut self, ty: TypeRef) -> Result<NodeId, Text> {
        if let Some(index) = self.indices.get(&ty) {
            return Ok(*index);
        }
        if self.types.len() >= MAX_TYPE_REF_NODES {
            return Err("typed copy exceeds the declaration graph limit".into());
        }
        let index = NodeId(self.types.len());
        self.indices.insert(ty.clone(), index);
        self.types.push(ty);
        Ok(index)
    }

    fn fields(
        &mut self,
        fields: &[FieldDescriptor],
        substitution: &TypeSubstitution,
    ) -> Result<List<NodeId>, Text> {
        fields
            .iter()
            .map(|field| {
                let ty = field
                    .declaration_type
                    .as_ref()
                    .ok_or_else(|| Text::from("typed copy field lacks its declaration type"))?;
                let ty = instantiate_storage(self.module, substitution, ty)
                    .map_err(|error| Text::from(error.to_string()))?;
                self.intern(ty)
            })
            .collect()
    }

    fn node(&mut self, ty: &TypeRef) -> Result<CopyNode, Text> {
        let (owner, args) = match ty {
            TypeRef::Reference { .. } => return Ok(CopyNode::Identity),
            TypeRef::Function { .. } | TypeRef::Rank2Function { .. } => {
                if !crate::mono::closed_signature(ty) {
                    return Err("typed callable copy requires a resolved semantic signature".into());
                }
                return Ok(CopyNode::Callable(ty.clone()));
            }
            TypeRef::Concrete(id) => match builtin_copy_node(*id) {
                Some(node) => return Ok(node),
                None => (*id, &[][..]),
            },
            TypeRef::Array { .. } | TypeRef::Instantiated { base: TypeId::ARRAY, .. } => {
                let (element, fixed_length) = ty.array_storage_parts()
                    .ok_or_else(|| Text::from("array copy requires one declared element witness"))?;
                return Ok(CopyNode::Array {
                    element: self.intern(element.clone())?,
                    fixed_length,
                    packed: crate::array_storage::PackedElement::for_declaration(element, |id| self.module.get_type(id)),
                });
            }
            TypeRef::Instantiated { base, args } => (*base, args.as_slice()),
            TypeRef::Tuple(parts) => {
                return Ok(CopyNode::Record {
                    owner: TypeId::TUPLE,
                    fields: parts
                        .iter()
                        .map(|part| self.intern(part.clone()))
                        .collect::<Result<_, _>>()?,
                });
            }
            _ => return Err("typed copy requires a resolved value declaration".into()),
        };
        let declaration = self
            .module
            .get_type(owner)
            .ok_or_else(|| Text::from("typed copy has no declaring owner"))?;
        if declaration.resource_discipline != ResourceDiscipline::Unrestricted {
            return Err("typed copy requires an unrestricted declaring owner".into());
        }
        if declaration.type_params.len() != args.len() {
            return Err("typed copy arguments do not match the declaring owner".into());
        }
        let substitution = TypeSubstitution::new(&declaration.type_params, args);
        if let Some(payload) = crate::source_declaration_integrity::transparent_value_type(
            declaration, &self.module.strings,
        )? {
            let payload = instantiate_storage(self.module, &substitution, payload)
                .map_err(|error| Text::from(error.to_string()))?;
            return Ok(CopyNode::Alias(self.intern(payload)?));
        }
        if self.module.declares_tensor_storage(owner) {
            return Ok(CopyNode::TensorStorage);
        }
        let standard = self.module.declared_runtime_carrier(owner);
        if declaration.kind == TypeKind::Record {
            match standard.and_then(WellKnownType::runtime_copy_storage) {
                Some(RuntimeCopyStorage::List) => {
                    let [element] = args else {
                        return Err("List copy requires its element declaration".into());
                    };
                    return Ok(CopyNode::List {
                        owner,
                        element: self.intern(element.clone())?,
                    });
                }
                Some(RuntimeCopyStorage::Retained) => {
                    let receiver = self.module.lifecycle_receiver(ty)?;
                    let reference = declaration.clone_fn.ok_or_else(|| {
                        Text::from("retained handle copy requires its declared Clone body")
                    })?;
                    let function = self.module.resolved_function_id(reference);
                    let descriptor = self
                        .module
                        .get_function(function)
                        .ok_or_else(|| Text::from("retained handle copy references a missing Clone body"))?;
                    let parameters = descriptor
                        .semantic_parameter_types()
                        .filter(|parameters| parameters.len() == 1)
                        .ok_or_else(|| Text::from("retained handle Clone lacks its receiver declaration"))?;
                    let Some(TypeRef::Reference {
                        inner,
                        mutability: crate::types::Mutability::Immutable,
                        ..
                    }) = &parameters[0]
                    else {
                        return Err("retained handle Clone requires a read-only receiver declaration".into());
                    };
                    let mut selected = TypeSubstitution::empty();
                    if !crate::mono::unify_declared_types(inner, &receiver, &mut selected) {
                        return Err("retained handle Clone belongs to a different receiver".into());
                    }
                    let output = descriptor
                        .semantic_return
                        .as_ref()
                        .ok_or_else(|| Text::from("retained handle Clone lacks its result declaration"))?;
                    if instantiate_witness(self.module, &selected, output)
                        .map_err(|error| Text::from(error.to_string()))?
                        != *receiver
                    {
                        return Err("retained handle Clone returns a different declaration".into());
                    }
                    let type_args = descriptor
                        .type_params
                        .iter()
                        .map(|parameter| selected.get(parameter.id).cloned())
                        .collect::<Option<List<_>>>()
                        .ok_or_else(|| {
                            Text::from("retained handle Clone has unresolved generic witnesses")
                        })?;
                    let contract = crate::retain_forward::RetainForward::verify(
                        self.module,
                        function,
                        &type_args,
                        &receiver,
                    )?;
                    return Ok(CopyNode::Shared {
                        owner,
                        function,
                        type_args,
                        contract,
                    });
                }
                Some(RuntimeCopyStorage::Map) => {
                    let [key, value] = args else {
                        return Err("Map copy requires key and value declarations".into());
                    };
                    return Ok(CopyNode::Map {
                        owner,
                        key: self.intern(key.clone())?,
                        value: self.intern(value.clone())?,
                    });
                }
                Some(RuntimeCopyStorage::Deque) => {
                    let [element] = args else {
                        return Err("Deque copy requires its element declaration".into());
                    };
                    return Ok(CopyNode::Deque {
                        owner,
                        element: self.intern(element.clone())?,
                    });
                }
                None => {}
            }
        }
        match declaration.kind {
            TypeKind::Alias => {
                let target = declaration
                    .alias_storage_target()
                    .ok_or_else(|| Text::from("typed copy alias has no declaration target"))?;
                let target = instantiate_storage(self.module, &substitution, target)
                    .map_err(|error| Text::from(error.to_string()))?;
                Ok(CopyNode::Alias(self.intern(target)?))
            }
            TypeKind::Record | TypeKind::Newtype | TypeKind::Tuple => Ok(CopyNode::Record {
                owner,
                fields: self.fields(&declaration.fields, &substitution)?,
            }),
            TypeKind::Unit => Ok(CopyNode::Record {
                owner,
                fields: List::new(),
            }),
            TypeKind::Sum => {
                let mut variants = List::new();
                for variant in &declaration.variants {
                    let count = match variant.kind {
                        VariantKind::Unit => 0,
                        VariantKind::Tuple => usize::from(variant.arity),
                        VariantKind::Record => variant.fields.len(),
                    };
                    if variant.fields.len() != count {
                        return Err("typed copy variant payload declaration is incomplete".into());
                    }
                    variants.push((variant.tag, self.fields(&variant.fields, &substitution)?));
                }
                Ok(CopyNode::Sum { owner, variants })
            }
            _ => Err("typed copy has no owned declaration operation for this type".into()),
        }
    }
}

/// The complete root operation when the declaration needs no graph lookup.
#[inline]
pub(crate) fn direct_node(ty: &TypeRef) -> Maybe<CopyNode> {
    match ty {
        TypeRef::Reference { .. } => Some(CopyNode::Identity),
        TypeRef::Concrete(id) => builtin_copy_node(*id),
        _ => None,
    }
}

/// Build every owned component before touching runtime storage. Unresolved
/// descriptors, affine owners and nonregular expanding types are refused.
pub fn build(module: &VbcModule, ty: &TypeRef) -> Result<CopyPlan, Text> {
    if let Some(node) = direct_node(ty) {
        return Ok(CopyPlan { nodes: List::from_single(node) });
    }
    let root = instantiate_storage(module, &TypeSubstitution::empty(), ty)
        .map_err(|error| Text::from(error.to_string()))?;
    module.require_unrestricted_ownership(&root)?;
    let mut builder = Builder {
        module,
        types: List::new(),
        indices: Map::new(),
    };
    builder.intern(root)?;
    let mut nodes = List::new();
    while nodes.len() < builder.types.len() {
        let ty = builder.types[nodes.len()].clone();
        nodes.push(builder.node(&ty)?);
    }
    for start in 0..nodes.len() {
        let mut current = NodeId(start);
        let mut remaining = nodes.len();
        while let CopyNode::Alias(next) = nodes[current.0] {
            if remaining == 0 {
                return Err("typed copy alias cycle has no value declaration".into());
            }
            remaining -= 1;
            current = next;
        }
    }
    Ok(CopyPlan { nodes })
}
