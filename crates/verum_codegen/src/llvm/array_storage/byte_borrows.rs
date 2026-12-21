//! Read-only fixed byte views. The formal type constrains the required
//! length. Only sealed call operands can establish a full slice cell.
use super::{ArrayResultFact as Fact, ArrayStorage, ByteView, ReadStorage, ViewStorage, operands::Operands};
use verum_common::{Map, Maybe, Set};
use verum_vbc::{
    instruction::{Instruction as I, Reg},
    module::{ParamDescriptor, VbcModule},
    types::{TypeId, TypeRef},
};

/// No slot alias, capture, write, drop or return of a candidate is allowed.
/// Include the entire body so loops cannot change the entry contract.
pub(super) fn required(
    module: Option<&VbcModule>,
    body: &[I],
    parameters: &[ParamDescriptor],
) -> Maybe<Map<Reg, u64>> {
    // Copy validation remains byte-only. A word List never certifies
    // a raw byte copy, even when its elements fit in one byte.
    let (counts, _) = inspect(module, body, parameters, false)?;
    Some(counts)
}

pub(super) fn reads(
    module: Option<&VbcModule>,
    body: &[I],
    parameters: &[ParamDescriptor],
) -> Maybe<(Map<Reg, u64>, Map<Reg, ReadStorage>)> {
    inspect(module, body, parameters, true)
}

/// Identify read-only `[Byte; N]` parameters that are consumed solely through
/// provably in-bounds shared dynamic-layout `RefSlice` views (`&arr[start..end]`,
/// `stride == 0` so native lowering dispatches through the canonical `FatRef`
/// cell arm) whose derived slice registers never escape, mutate, or return.
///
/// Separate from `reads` (`GetE` cell readers) so callers of slice helpers
/// (e.g. `arr32_to_list` using `out.extend_from_slice(&arr[..])`) can pass
/// proven `ViewStorage::Cell(1)` FatRef views from `packed_return_borrows`
/// without forcing non-packed callers of other helpers into `byte_reads`.
pub(super) fn slice_readers(
    module: &VbcModule,
    body: &[I],
    parameters: &[ParamDescriptor],
    return_type: &TypeRef,
) -> Maybe<Map<Reg, u64>> {
    use verum_vbc::encoding::{ProjectionAccess, SliceProjectionLayout};
    use verum_vbc::instruction::{BinaryIntOp, CbgrSubOpcode};
    if body.is_empty()
        || body.len() > 4096
        || matches!(return_type, TypeRef::Reference { .. } | TypeRef::Slice(_))
        || !parameters.iter().any(|p| {
            !p.is_mut
                && matches!(
                    super::normalize_byte_array(Some(module), &p.type_ref).as_ref(),
                    TypeRef::Array { element, length }
                        if matches!(element.as_ref(), TypeRef::Concrete(TypeId::U8)) && *length > 0
                )
        })
        || !body.iter().any(|op| {
            matches!(op, I::CbgrExtended { sub_op, .. } if *sub_op == CbgrSubOpcode::RefSlice.to_byte())
        })
    {
        return None;
    }
    let flow = super::super::vbc_lowering::instruction_flow::InstructionFlow::build(module, body).ok()?;
    let mut inputs = Set::new();
    let mut counts = Map::new();
    let mut slice_ref_pcs: Map<usize, Reg> = Map::new();
    let mut consts: Map<Reg, i64> = Map::new();
    for (pc, op) in body.iter().enumerate() {
        if flow.starts.binary_search(&pc).is_ok() {
            consts.clear();
        }
        if let I::CbgrExtended { sub_op, operands } = op
            && *sub_op == CbgrSubOpcode::RefSlice.to_byte()
            && let Ok(([dst, source, start, len], layout)) =
                SliceProjectionLayout::decode(operands, &mut 0)
            && let Some(formal) = parameters.get(usize::from(source.0))
            && let TypeRef::Array { element, length } =
                super::normalize_byte_array(Some(module), &formal.type_ref).as_ref()
            && matches!(element.as_ref(), TypeRef::Concrete(TypeId::U8))
            && *length > 0
        {
            // Require `stride == 0` so `RefSlice` dispatches through the
            // canonical FatRef `cell_bb` arm (unwrapping `word0` data_ptr and
            // `elem = 1`) rather than treating the FatRef address as raw bytes.
            if formal.is_mut
                || layout.access != ProjectionAccess::Shared
                || layout.stride != 0
                || dst == source
                || start == source
                || len == source
            {
                return None;
            }
            let (&s, &l) = (consts.get(&start)?, consts.get(&len)?);
            if s < 0
                || l < 0
                || (s as u64)
                    .checked_add(l as u64)
                    .is_none_or(|end| end > *length)
            {
                return None;
            }
            inputs.insert(source);
            if inputs.len() > 64 {
                return None;
            }
            counts.insert(source, *length);
            slice_ref_pcs.insert(pc, dst);
        }
        match op {
            I::LoadI { dst, value } => {
                consts.insert(*dst, *value);
            }
            I::LoadSmallI { dst, value } => {
                consts.insert(*dst, i64::from(*value));
            }
            I::Mov { dst, src } => {
                let val = consts.get(src).copied();
                consts.remove(dst);
                if let Some(v) = val {
                    consts.insert(*dst, v);
                }
            }
            I::BinaryI { op: bop, dst, a, b } => {
                let val = match (consts.get(a), consts.get(b), bop) {
                    (Some(&x), Some(&y), BinaryIntOp::Add) => x.checked_add(y),
                    (Some(&x), Some(&y), BinaryIntOp::Sub) => x.checked_sub(y),
                    _ => None,
                };
                consts.remove(dst);
                if let Some(v) = val {
                    consts.insert(*dst, v);
                }
            }
            _ => {
                if let Some(roles) = Operands::for_returned_projection(op) {
                    use super::operands::Assignment;
                    match roles.assignment {
                        Assignment::None => {}
                        Assignment::Overwrite(r) | Assignment::Allocate(r) => {
                            consts.remove(&r);
                        }
                        Assignment::OverwritePair(a, b) => {
                            consts.remove(&a);
                            consts.remove(&b);
                        }
                        Assignment::OverwriteRange(range) => {
                            for r in range.iter() {
                                consts.remove(&r);
                            }
                        }
                        Assignment::Move(dst, _) => {
                            consts.remove(&dst);
                        }
                    }
                } else {
                    consts.clear();
                }
            }
        }
    }
    if counts.is_empty() {
        return None;
    }
    // Verify the borrowed `[Byte; N]` parameter itself is never touched by any
    // instruction other than the verified in-bounds shared `RefSlice` sites.
    for (pc, op) in body.iter().enumerate() {
        if slice_ref_pcs.contains_key(&pc) {
            continue;
        }
        match op {
            I::Jmp { .. }
            | I::Nop
            | I::RetV
            | I::Panic { .. }
            | I::TryBegin { .. }
            | I::TryEnd
            | I::RethrowException => {}
            I::JmpIf { cond, .. } | I::JmpNot { cond, .. } if !inputs.contains(cond) => {}
            I::JmpCmp { a, b, .. } if !inputs.contains(a) && !inputs.contains(b) => {}
            I::Deref { dst, ref_reg } if !inputs.contains(dst) && !inputs.contains(ref_reg) => {}
            I::ChkRef { ref_reg } if !inputs.contains(ref_reg) => {}
            I::Len { dst, arr, .. } if !inputs.contains(dst) && !inputs.contains(arr) => {}
            I::Ret { value } if !inputs.contains(value) => {}
            I::CloneTyped { type_ref, .. }
                if allows_general_clone(Some(module), type_ref)
                    && preserves_inputs(op, &inputs, true)? => {}
            I::Pack { .. }
            | I::Unpack { .. }
            | I::UnaryI { .. }
            | I::LoadK { .. }
            | I::LoadNil { .. }
            | I::Not { .. }
            | I::NewList { .. }
            | I::ListPush { .. }
            | I::InitMemory { .. }
            | I::LocalStorage { .. }
            | I::Assert { .. }
            | I::BoundedInteger { .. }
            | I::RemQuo { .. }
            | I::ScalarBitcast { .. }
            | I::GetF { .. }
            | I::GetFieldNamed { .. }
            | I::GetTag { .. }
            | I::MakeVariant { .. }
            | I::MakeVariantTyped { .. }
            | I::SetVariantData { .. }
            | I::Ref { .. }
            | I::RefMut { .. }
            | I::RefLocal { .. }
            | I::RefObj { .. }
            | I::RefChecked { .. }
            | I::RefUnsafe { .. }
            | I::CallG { .. }
            | I::BindProtocolReceiver { .. }
            | I::SetCallWitness { .. }
            | I::LoadI { .. }
            | I::LoadSmallI { .. }
            | I::LoadUnit { .. }
            | I::LoadTrue { .. }
            | I::LoadFalse { .. }
            | I::GetE { .. }
            | I::CmpI { .. }
            | I::CmpU { .. }
            | I::BinaryI { .. }
            | I::Bitwise { .. }
            | I::CvtBI { .. }
            | I::CvtToI { .. }
            | I::New { .. }
            | I::SetF { .. }
            | I::IterNew { .. }
            | I::IterNext { .. }
            | I::BindMethodReceiver { .. }
            | I::Call { .. }
            | I::CallM { .. }
            | I::IsVar { .. }
            | I::AsVar { .. }
            | I::GetVariantData { .. }
            | I::DropRef { .. }
            | I::DropTyped { .. }
            | I::MemExtended { .. }
            | I::CbgrExtended { .. }
            | I::Mov { .. }
                if preserves_inputs(op, &inputs, true)? => {}
            I::SetE { arr, .. }
                if !inputs.contains(arr) && preserves_inputs(op, &inputs, true)? => {}
            _ => return None,
        }
    }
    // Flow-sensitively verify that derived slice registers never escape into
    // return values, stored fields/containers, mutable borrows, or DropTyped.
    let mut escaped = false;
    flow.propagate(
        body,
        Set::<Reg>::new(),
        &Set::new(),
        |block, live| {
            use super::operands::Assignment;
            for pc in block {
                if escaped {
                    return;
                }
                let op = &body[pc];
                if let Some(&dst) = slice_ref_pcs.get(&pc) {
                    if live.len() >= 64 {
                        escaped = true;
                        return;
                    }
                    live.insert(dst);
                    continue;
                }
                match op {
                    I::Mov { dst, src } => {
                        let is_slice = live.contains(src);
                        live.remove(dst);
                        if is_slice {
                            live.insert(*dst);
                        }
                    }
                    I::CbgrExtended { sub_op, operands }
                        if *sub_op == CbgrSubOpcode::CapAttenuate.to_byte() =>
                    {
                        if let Ok(Some([dst, src])) =
                            crate::llvm::instruction::place_alias(*sub_op, operands)
                        {
                            let is_slice = live.contains(&src);
                            live.remove(&dst);
                            if is_slice {
                                live.insert(dst);
                            }
                        } else {
                            escaped = true;
                        }
                    }
                    I::Ret { value } if live.contains(value) => {
                        escaped = true;
                    }
                    I::DropTyped { src, .. } if live.contains(src) => {
                        escaped = true;
                    }
                    I::SetF { value, .. }
                    | I::SetFieldNamed { value, .. }
                    | I::SetVariantData { value, .. }
                    | I::SetE { value, .. }
                    | I::ListPush { val: value, .. }
                    | I::ProgramStaticSet { value, .. }
                    | I::AtomicStore { val: value, .. }
                    | I::AtomicCas { desired: value, .. }
                        if live.contains(value) =>
                    {
                        escaped = true;
                    }
                    I::Pack { src_start, count, .. }
                        if verum_vbc::instruction::RegRange::new(*src_start, *count)
                            .iter()
                            .any(|r| live.contains(&r)) =>
                    {
                        escaped = true;
                    }
                    I::Ref { src, .. }
                    | I::RefMut { src, .. }
                    | I::RefLocal { src, .. }
                    | I::RefObj { src, .. }
                    | I::RefChecked { src, .. }
                    | I::RefUnsafe { src, .. }
                    | I::LocalStorage { local: src, .. }
                        if live.contains(src) =>
                    {
                        escaped = true;
                    }
                    I::CallM { dst, receiver, args, .. } => {
                        if live.contains(receiver) {
                            escaped = true;
                            return;
                        }
                        let passed_slice = args.iter().any(|r| live.contains(&r));
                        live.remove(dst);
                        if passed_slice {
                            // Conservatively taint `dst` in case the callee
                            // returns a slice derived from the argument; killed
                            // on overwrite before `Ret`.
                            live.insert(*dst);
                        }
                    }
                    I::Call { dst, args, .. } | I::CallG { dst, args, .. } => {
                        let passed_slice = args.iter().any(|r| live.contains(&r));
                        live.remove(dst);
                        if passed_slice {
                            live.insert(*dst);
                        }
                    }
                    I::TryBegin { .. }
                    | I::TryEnd
                    | I::RethrowException
                    | I::Jmp { .. }
                    | I::JmpIf { .. }
                    | I::JmpNot { .. }
                    | I::JmpCmp { .. }
                    | I::Nop
                    | I::RetV
                    | I::Ret { .. }
                    | I::Panic { .. }
                    | I::SetCallWitness { .. }
                    | I::BindMethodReceiver { .. }
                    | I::BindProtocolReceiver { .. } => {}
                    _ => {
                        let Some(roles) = Operands::for_returned_projection(op) else {
                            escaped = true;
                            return;
                        };
                        // Reject any other operation that reads a live slice
                        // except read-only `GetE` / `Len` / `SliceLen` / `DropRef`.
                        let allow_read = matches!(
                            op,
                            I::GetE { .. } | I::Len { .. } | I::DropRef { .. }
                        ) || matches!(
                            op,
                            I::CbgrExtended { sub_op, .. }
                                if *sub_op == CbgrSubOpcode::SliceLen.to_byte()
                        );
                        if !allow_read
                            && (roles.escapes.iter().any(|r| live.contains(r))
                                || roles.projection.is_some_and(|r| live.contains(&r))
                                || roles.packed_base.is_some_and(|r| live.contains(&r)))
                        {
                            escaped = true;
                            return;
                        }
                        match roles.assignment {
                            Assignment::None => {}
                            Assignment::Overwrite(r) | Assignment::Allocate(r) => {
                                live.remove(&r);
                            }
                            Assignment::OverwritePair(a, b) => {
                                live.remove(&a);
                                live.remove(&b);
                            }
                            Assignment::OverwriteRange(range) => {
                                for r in range.iter() {
                                    live.remove(&r);
                                }
                            }
                            Assignment::Move(dst, src) => {
                                let is_slice = live.contains(&src);
                                live.remove(&dst);
                                if is_slice {
                                    live.insert(dst);
                                }
                            }
                        }
                    }
                }
            }
        },
        |prior, incoming| {
            let before = prior.len();
            prior.extend(incoming.iter().copied());
            prior.len() != before
        },
    )
    .ok()?;
    (!escaped).then_some(counts)
}

fn inspect(
    module: Option<&VbcModule>,
    body: &[I],
    parameters: &[ParamDescriptor],
    general: bool,
) -> Maybe<(Map<Reg, u64>, Map<Reg, ReadStorage>)> {
    if body.len() > 4096
        || !parameters.iter().any(|p| {
            matches!(
                super::normalize_byte_array(module, &p.type_ref).as_ref(),
                TypeRef::Array { element, .. }
                    if matches!(element.as_ref(), TypeRef::Concrete(TypeId::U8 | TypeId::U16))
            )
        })
    {
        return None;
    }
    let mut inputs = Set::new();
    let mut counts = Map::new();
    let mut storage = Map::new();
    for op in body {
        let I::GetE { arr, .. } = op else { continue };
        let Some(formal) = parameters.get(usize::from(arr.0)) else {
            if general {
                continue;
            }
            return None;
        };
        // Lowered shared references may have the same TypeRef as a value.
        // A by-value argument cannot satisfy the independent cell proof.
        let normalized = super::normalize_byte_array(module, &formal.type_ref);
        let TypeRef::Array { element, length } = normalized.as_ref() else {
            if general {
                continue;
            }
            return None;
        };
        if formal.is_mut { return None; }
        let need = match element.as_ref() {
            TypeRef::Concrete(TypeId::U8) => ReadStorage::Cell(1),
            TypeRef::Concrete(TypeId::U16) if general => ReadStorage::Cell(2),
            _ => return None,
        };
        storage.insert(*arr, need);
        inputs.insert(*arr);
        if inputs.len() > 64 {
            return None;
        }
        counts.insert(*arr, *length);
    }
    if counts.is_empty() {
        return None;
    }
    for op in body {
        match op {
            // No path is skipped. In particular the cleanup arm gets the
            // same parameter checks as the normal path through a loop.
            I::Jmp { .. } | I::Nop | I::RetV | I::Panic { .. }
            | I::TryBegin { .. } | I::TryEnd | I::RethrowException => {}
            I::JmpIf { cond, .. } | I::JmpNot { cond, .. } if !inputs.contains(cond) => {}
            I::JmpCmp { a, b, .. } if general && !inputs.contains(a) && !inputs.contains(b) => {}
            I::Deref { dst, ref_reg }
                if general && !inputs.contains(dst) && !inputs.contains(ref_reg) => {}
            I::ChkRef { ref_reg } if general && !inputs.contains(ref_reg) => {}
            I::Len { dst, arr, .. }
                if general && !inputs.contains(dst) && !inputs.contains(arr) => {}
            I::Ret { value } if !inputs.contains(value) => {}
            I::CloneTyped { type_ref, .. }
                if general
                    && allows_general_clone(module, type_ref)
                    && preserves_inputs(op, &inputs, true)? => {}
            I::Pack { .. }
            | I::Unpack { .. }
            | I::UnaryI { .. }
            | I::LoadK { .. }
            | I::LoadNil { .. }
            | I::Not { .. }
            | I::NewList { .. }
            | I::ListPush { .. }
            | I::InitMemory { .. }
            | I::LocalStorage { .. }
            | I::Assert { .. }
            | I::BoundedInteger { .. }
            | I::RemQuo { .. }
            | I::ScalarBitcast { .. }
            | I::GetF { .. }
            | I::GetFieldNamed { .. }
            | I::GetTag { .. }
            | I::MakeVariant { .. }
            | I::MakeVariantTyped { .. }
            | I::SetVariantData { .. }
            | I::Ref { .. }
            | I::RefMut { .. }
            | I::RefLocal { .. }
            | I::RefObj { .. }
            | I::RefChecked { .. }
            | I::RefUnsafe { .. }
            | I::CallG { .. }
            | I::BindProtocolReceiver { .. }
            | I::SetCallWitness { .. }
                if general && preserves_inputs(op, &inputs, true)? => {}
            I::SetE { arr, .. }
                if general && !inputs.contains(arr) && preserves_inputs(op, &inputs, true)? => {}
            I::MemExtended { sub_op, .. }
                if general && *sub_op == verum_vbc::instruction::MemSubOpcode::NewByteList.to_byte()
                    && Operands::decode(op)?.preserves_slice_parameters(&inputs) => {}
            I::LoadI { .. }
            | I::LoadSmallI { .. }
            | I::LoadUnit { .. }
            | I::LoadTrue { .. }
            | I::LoadFalse { .. }
            // Returning a byte place by value emits an explicit scalar
            // copy. Neither operand may alias a borrowed parameter.
            | I::CloneTyped { type_ref: TypeRef::Concrete(TypeId::U8), .. }
            | I::GetE { .. }
            | I::CmpI { .. }
            | I::CmpU { .. }
            | I::BinaryI { .. }
            | I::Bitwise { .. }
            // A separate workspace, iterator or direct call is immaterial
            // only when all of its operands, including the receiver and
            // both iterator outputs, are disjoint from the borrowed cells.
            // GetE above is the only admitted use of a borrowed input.
            | I::CvtBI { .. }
            | I::CvtToI { .. }
            | I::New { .. }
            | I::SetF { .. }
            | I::IterNew { .. }
            | I::IterNext { .. }
            | I::BindMethodReceiver { .. }
            | I::Call { .. }
            | I::CallM { .. }
            | I::IsVar { .. }
            | I::GetVariantData { .. }
            | I::DropRef { .. }
            | I::DropTyped { .. }
            | I::MemExtended { .. }
            | I::CbgrExtended { .. }
            | I::Mov { .. }
                if preserves_inputs(op, &inputs, general)? => {}
            _ => return None,
        }
    }
    Some((counts, storage))
}

fn allows_general_clone(module: Option<&VbcModule>, type_ref: &TypeRef) -> bool {
    if let TypeRef::Concrete(id) = type_ref
        && (id.is_numeric() || matches!(*id, TypeId::BOOL | TypeId::CHAR))
    {
        return true;
    }
    let Some(module) = module else {
        return false;
    };
    let Ok(plan) = verum_vbc::copy_plan::build(module, type_ref) else {
        return false;
    };
    use verum_vbc::copy_plan::CopyNode;
    !plan.nodes.is_empty()
        && plan.nodes.iter().all(|node| {
            matches!(
                node,
                CopyNode::Identity
                    | CopyNode::Alias(_)
                    | CopyNode::Record { .. }
                    | CopyNode::Sum { .. }
                    | CopyNode::Array { .. }
            )
        })
}

fn preserves_inputs(op: &I, inputs: &Set<Reg>, general: bool) -> Maybe<bool> {
    // Some extended instructions describe only their output in the
    // projection analysis. Only use fully decoded operand roles here.
    match op {
        I::CbgrExtended { sub_op, .. } => {
            use verum_vbc::instruction::CbgrSubOpcode as Cbgr;
            if *sub_op == Cbgr::RefSlice.to_byte() {
                return Some(Operands::decode(op)?.preserves_slice_parameters(inputs));
            }
            if general
                && (*sub_op == Cbgr::CapAttenuate.to_byte()
                    || *sub_op == Cbgr::RefField.to_byte())
            {
                return Some(Operands::for_packed_result(op)?.preserves_slice_parameters(inputs));
            }
            return None;
        }
        I::MemExtended { sub_op, .. } => {
            if *sub_op != verum_vbc::instruction::MemSubOpcode::NewByteList.to_byte() {
                verum_vbc::encoding::PackedArrayLayout::for_subopcode(*sub_op)?;
            }
        }
        _ => {}
    }
    Some(Operands::decode(op)?.preserves_slice_parameters(inputs))
}

impl ArrayStorage {
    /// Called only by native RefSlice emission after materializing a shared
    /// unit-stride cell. A CFG allocation or a selected producer must
    /// establish the full extent independently of the declared length.
    pub(in crate::llvm) fn observe_byte_view(&mut self, dst: Reg, src: Reg, start: Reg, len: Reg, stride: u16) {
        let initializer = self
            .returned_bytes
            .filter(|producer| self.projection.is_none() && producer.destination == src);
        let selected = self
            .projection
            .or_else(|| initializer.map(|_| (src, self.facts.get(src))));
        if let Some((
            base,
            Some(Fact::Packed {
                width,
                float: false,
                count,
            }),
        )) = selected
            && src == base
            && matches!(width, 1 | 2) && u16::try_from(width).ok() == Some(stride)
            && self.facts.get(start) == Some(Fact::Integer(0))
            && let Ok(extent) = i64::try_from(count)
            && self.facts.get(len) == Some(Fact::Integer(extent))
        {
            if self.byte_views.len() < 64 {
                self.byte_views.insert(dst, ByteView { count, initializer, storage: ViewStorage::Cell(width as u8) });
            }
        }
    }

    /// Called only by native read-only `RefField` emission on a sealed
    /// `[Byte; count]` record field after materializing its FatRef cell.
    pub(in crate::llvm) fn observe_sealed_byte_view(&mut self, dst: Reg, count: u64) {
        if self.byte_views.len() < 64 {
            self.byte_views.insert(
                dst,
                ByteView {
                    count,
                    initializer: None,
                    storage: ViewStorage::Cell(1),
                },
            );
        }
    }

    /// A call which produced the next independent array did not consume any
    /// preceding borrow. A clobbered register still loses its former role.
    pub(super) fn finish_views(&mut self, op: &I) {
        if let I::Call { dst, args, .. } = op {
            if args.count == 0
                && self
                    .returned_bytes
                    .is_some_and(|init| init.destination == *dst)
            {
                self.byte_views.remove(dst);
                return;
            }
            self.byte_views.clear();
        }
        if !matches!(op, I::LoadI { .. } | I::LoadSmallI { .. }) {
            self.returned_bytes = None;
        }
    }

    /// Only bound setup may intervene between the selected initializer
    /// result and the range borrow. A block boundary also clears the result.
    pub(super) fn advance_views(&mut self, op: &I) {
        if let Some(initializer) = self.returned_bytes {
            match op {
                I::LoadI { dst, .. } | I::LoadSmallI { dst, .. }
                    if *dst != initializer.destination => {}
                I::CbgrExtended { sub_op, .. }
                    if *sub_op == verum_vbc::instruction::CbgrSubOpcode::RefSlice.to_byte() => {}
                _ => self.returned_bytes = None,
            }
        }
        if self.byte_views.is_empty() {
            return;
        }
        match op {
            I::Mov { dst, src } => {
                let prior = self.byte_views.get(src).copied();
                self.byte_views.remove(dst);
                if let Some(view) = prior
                    && self.byte_views.len() < 64
                {
                    self.byte_views.insert(*dst, view);
                }
            }
            I::LoadI { dst, .. }
            | I::LoadSmallI { dst, .. }
            | I::UnaryI { dst, .. }
            | I::LoadTrue { dst }
            | I::LoadFalse { dst }
            | I::LoadUnit { dst } => {
                self.byte_views.remove(dst);
            }
            I::CbgrExtended { sub_op, operands }
                if *sub_op == verum_vbc::instruction::CbgrSubOpcode::CapAttenuate.to_byte() =>
            {
                match crate::llvm::instruction::place_alias(*sub_op, operands) {
                    Ok(Some([dst, src])) => {
                        let prior = self.byte_views.get(&src).copied();
                        self.byte_views.remove(&dst);
                        if let Some(view) = prior
                            && self.byte_views.len() < 64
                        {
                            self.byte_views.insert(dst, view);
                        }
                    }
                    _ => self.byte_views.clear(),
                }
            }
            I::CbgrExtended { sub_op, operands }
                if *sub_op == verum_vbc::instruction::CbgrSubOpcode::RefField.to_byte() =>
            {
                match verum_vbc::encoding::decode_record_field_projection(operands, &mut 0) {
                    Ok(([dst, _], _)) => {
                        self.byte_views.remove(&dst);
                    }
                    Err(_) => self.byte_views.clear(),
                }
            }
            I::CbgrExtended { sub_op, operands }
                if *sub_op == verum_vbc::instruction::CbgrSubOpcode::RefSlice.to_byte() =>
            {
                match verum_vbc::encoding::SliceProjectionLayout::decode(operands, &mut 0) {
                    Ok(([dst, ..], _)) => {
                        self.byte_views.remove(&dst);
                    }
                    Err(_) => self.byte_views.clear(),
                }
            }
            I::Call { .. } => {}
            _ => self.byte_views.clear(),
        }
    }
}
