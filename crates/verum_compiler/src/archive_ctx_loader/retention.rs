//! Archive-local dependencies of retained function bodies. Their order and the
//! adjacency of method witnesses belong to the bytecode. Resolving any of
//! these edges belongs to a particular owner wave, and must be repeated.
use super::{CtxLoadError, Instruction, List, Map, Maybe, StringId, TypeId, TypeRef, VbcModule};
use verum_vbc::intrinsics::registry::AllocationIntrinsic;
use verum_vbc::{VbcError, instruction::HeapSlotAction, module::FunctionDescriptor};

/// Diagnostic provenance only. The VBC operand visitor remains the sole
/// authority for the actual targets, including future instruction forms.
#[derive(Clone, Copy, serde::Serialize)]
pub(super) enum Callable {
    Call,
    Tail,
    Generic,
    Closure,
    Generator,
    Spawn,
    Context,
    Other,
}

#[derive(Clone)]
pub(super) enum Edge {
    Direct(u32, Callable),
    /// Inline allocation carries only register operands. Its Result still
    /// needs the selected intrinsic declaration after archive relocation.
    Allocation(AllocationIntrinsic),
    Construct(u32),
    Lifecycle(u32),
    Tls,
    Method(usize),
}

#[derive(Clone)]
pub(super) struct Method {
    pub selector: StringId,
    pub head: Maybe<TypeId>,
    pub open: bool,
    pub protocol: Maybe<(TypeId, usize)>,
}

impl Method {
    fn at(selector: StringId, previous: Maybe<&Instruction>) -> Self {
        let (receiver, protocol) = match previous {
            Some(Instruction::BindMethodReceiver { type_ref }) => (type_ref, None),
            Some(Instruction::BindProtocolReceiver {
                receiver,
                application,
            }) => {
                let protocol = match application {
                    TypeRef::Instantiated { base, args } => Some((*base, args.len())),
                    TypeRef::Concrete(base) => Some((*base, 0)),
                    _ => None,
                };
                (receiver, protocol)
            }
            _ => {
                return Self {
                    selector,
                    head: None,
                    open: true,
                    protocol: None,
                };
            }
        };
        Self {
            selector,
            head: receiver.base_type_id(),
            open: receiver.is_generic() || matches!(receiver, TypeRef::Dynamic(_)),
            protocol,
        }
    }
}

#[derive(Clone, Default)]
pub(super) struct Body {
    pub edges: List<Edge>,
    pub methods: List<Method>,
}

impl Body {
    pub(super) fn extract(instructions: &[Instruction]) -> Self {
        let mut facts = Self::default();
        let mut previous = None;
        for instruction in instructions {
            // Use the complete instruction stream for adjacency. Even an
            // instruction with no dependency edges breaks a receiver binding.
            if let Instruction::DropTyped { type_ref, .. }
            | Instruction::HeapSlot {
                action:
                    HeapSlotAction::Init(_)
                    | HeapSlotAction::Drop
                    | HeapSlotAction::SharedInit(_)
                    | HeapSlotAction::SharedDrop,
                type_ref,
                ..
            } = instruction
            {
                facts.lifecycle(type_ref);
            }
            for id in instruction.direct_callable_operands() {
                let kind = match instruction {
                    Instruction::Call { .. } => Callable::Call,
                    Instruction::TailCall { .. } => Callable::Tail,
                    Instruction::CallG { .. } => Callable::Generic,
                    Instruction::NewClosure { .. } => Callable::Closure,
                    Instruction::GenCreate { .. } => Callable::Generator,
                    Instruction::Spawn { .. } => Callable::Spawn,
                    Instruction::ProvideContextMethods { .. } => Callable::Context,
                    _ => Callable::Other,
                };
                facts.edges.push(Edge::Direct(*id, kind));
            }
            match instruction {
                Instruction::CbgrExtended { sub_op, .. } => {
                    if let Some(operation) = AllocationIntrinsic::from_cbgr(*sub_op) {
                        facts.edges.push(Edge::Allocation(operation));
                    }
                }
                Instruction::New { type_id, .. }
                | Instruction::NewG { type_id, .. }
                | Instruction::MakeVariantTyped { type_id, .. } => {
                    facts.edges.push(Edge::Construct(*type_id));
                }
                Instruction::RetainCopy { type_ref, .. }
                | Instruction::CloneTyped { type_ref, .. } => facts.lifecycle(type_ref),
                Instruction::TlsGet { .. } | Instruction::TlsSet { .. } => {
                    facts.edges.push(Edge::Tls)
                }
                Instruction::CallM { method_id, .. } => {
                    facts.edges.push(Edge::Method(facts.methods.len()));
                    facts
                        .methods
                        .push(Method::at(StringId(*method_id), previous));
                }
                _ => {}
            }
            previous = Some(instruction);
        }
        facts
    }

    fn lifecycle(&mut self, ty: &TypeRef) {
        super::visit_nominal_ids(ty, |id| self.edges.push(Edge::Lifecycle(id)));
    }

    fn read(module: &VbcModule, desc: &FunctionDescriptor) -> Result<Self, VbcError> {
        if let Some(body) = &desc.instructions {
            return Ok(Self::extract(body));
        }
        if desc.bytecode_length == 0 {
            return Ok(Self::default());
        }
        let bytes = module
            .bytecode
            .get(desc.bytecode_offset as usize..)
            .and_then(|rest| rest.get(..desc.bytecode_length as usize))
            .ok_or(VbcError::InvalidBytecodeOffset {
                func: desc.id,
                offset: desc.bytecode_offset,
                size: module.bytecode.len() as u32,
            })?;
        Ok(Self::extract(&verum_vbc::bytecode::decode_instructions(
            bytes,
        )?))
    }
}

// A validated archive may contain multiple function ids sharing one encoded
// body. Bind wire facts to the byte range within that owner. In-memory bodies
// have no stable range and are identified by their local function id instead.
#[derive(Eq, Hash, PartialEq)]
enum Source {
    Encoded { offset: u32, length: u32 },
    Instructions(u32),
}

/// One load, one target and one append-only owner list. No resolution result
/// or cross-load key is stored. Limit both the index and the vector backing
/// stores, including spare capacity. The limits govern reuse only. Bodies
/// beyond them still go through exactly the same extraction and resolution.
pub(super) struct Bodies {
    schema: (u16, u16),
    rows: Map<(usize, Source), Body>,
    remaining: usize,
    visits: usize,
    uncached: usize,
}

impl Bodies {
    const MAX_ROWS: usize = 32 * 1024;
    const MAX_PAYLOAD: usize = 16 * 1024 * 1024;

    pub(super) fn new(schema: (u16, u16)) -> Self {
        Self::with_capacity(schema, Self::MAX_PAYLOAD)
    }

    pub(super) fn with_capacity(schema: (u16, u16), remaining: usize) -> Self {
        Self {
            schema,
            rows: Map::new(),
            remaining,
            visits: 0,
            uncached: 0,
        }
    }

    pub(super) fn get(
        &mut self,
        ordinal: usize,
        entry: &str,
        module: &VbcModule,
        desc: &FunctionDescriptor,
    ) -> Result<std::borrow::Cow<'_, Body>, CtxLoadError> {
        let source = if desc.instructions.is_some() {
            Source::Instructions(desc.id.0)
        } else {
            Source::Encoded {
                offset: desc.bytecode_offset,
                length: desc.bytecode_length,
            }
        };
        self.visits += 1;
        let full = self.rows.len() >= Self::MAX_ROWS;
        let slot = match self.rows.entry((ordinal, source)) {
            std::collections::hash_map::Entry::Occupied(slot) => {
                return Ok(std::borrow::Cow::Borrowed(slot.into_mut()));
            }
            std::collections::hash_map::Entry::Vacant(slot) => slot,
        };
        let body = Body::read(module, desc).map_err(|source| CtxLoadError::ModuleDecode {
            module: entry.to_owned(),
            archive_schema: self.schema,
            module_schema: None,
            source: source.into(),
        })?;
        let payload = body
            .edges
            .capacity()
            .saturating_mul(size_of::<Edge>())
            .saturating_add(body.methods.capacity().saturating_mul(size_of::<Method>()));
        if full || payload > self.remaining {
            self.uncached += 1;
            return Ok(std::borrow::Cow::Owned(body));
        }
        self.remaining -= payload;
        Ok(std::borrow::Cow::Borrowed(slot.insert(body)))
    }

    pub(super) fn counts(&self) -> (usize, usize, usize) {
        (self.visits, self.rows.len(), self.uncached)
    }
}
