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
            verum_vbc::encoding::PackedArrayLayout::for_subopcode(*sub_op)?;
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
