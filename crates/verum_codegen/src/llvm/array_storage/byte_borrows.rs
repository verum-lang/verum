//! Read-only fixed byte views. The formal type constrains the required
//! length. Only sealed call operands can establish a full slice cell.
use super::{ArrayResultFact as Fact, ArrayStorage, ByteView, operands::Operands};
use verum_common::{Map, Maybe, Set};
use verum_vbc::{
    instruction::{Instruction as I, Reg},
    module::ParamDescriptor,
    types::{TypeId, TypeRef},
};

/// No slot alias, capture, write, drop or return of a candidate is allowed.
/// Include the entire body so loops cannot change the entry contract.
pub(super) fn required(body: &[I], parameters: &[ParamDescriptor]) -> Maybe<Map<Reg, u64>> {
    if body.len() > 4096
        || !parameters.iter().any(|p| {
            matches!(&p.type_ref,
        TypeRef::Array { element, .. } if matches!(element.as_ref(), TypeRef::Concrete(TypeId::U8)))
        })
    {
        return None;
    }
    let mut inputs = Set::new();
    let mut counts = Map::new();
    for op in body {
        let I::GetE { arr, .. } = op else { continue };
        let formal = parameters.get(usize::from(arr.0))?;
        // Lowered shared references may have the same TypeRef as a value.
        // A by-value argument cannot satisfy the independent cell proof.
        let TypeRef::Array { element, length } = &formal.type_ref else {
            return None;
        };
        if formal.is_mut || !matches!(element.as_ref(), TypeRef::Concrete(TypeId::U8)) {
            return None;
        }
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
            I::Jmp { .. } | I::Nop | I::RetV
            | I::TryBegin { .. } | I::TryEnd | I::RethrowException => {}
            I::JmpIf { cond, .. } | I::JmpNot { cond, .. } if !inputs.contains(cond) => {}
            I::Ret { value } if !inputs.contains(value) => {}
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
                if preserves_inputs(op, &inputs)? => {}
            _ => return None,
        }
    }
    Some(counts)
}

fn preserves_inputs(op: &I, inputs: &Set<Reg>) -> Maybe<bool> {
    // Some extended instructions describe only their output in the
    // projection analysis. Only use fully decoded operand roles here.
    match op {
        I::CbgrExtended { sub_op, .. }
            if *sub_op != verum_vbc::instruction::CbgrSubOpcode::RefSlice.to_byte() =>
        {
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
    pub(in crate::llvm) fn observe_byte_view(&mut self, dst: Reg, src: Reg, start: Reg, len: Reg) {
        let initializer = self
            .returned_bytes
            .filter(|producer| self.projection.is_none() && producer.destination == src);
        let selected = self
            .projection
            .or_else(|| initializer.map(|_| (src, self.facts.get(src))));
        if let Some((
            base,
            Some(Fact::Packed {
                width: 1,
                float: false,
                count,
            }),
        )) = selected
            && src == base
            && self.facts.get(start) == Some(Fact::Integer(0))
            && let Ok(extent) = i64::try_from(count)
            && self.facts.get(len) == Some(Fact::Integer(extent))
        {
            if self.byte_views.len() < 64 {
                self.byte_views.insert(dst, ByteView { count, initializer });
            }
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
            I::LoadI { dst, .. } | I::LoadSmallI { dst, .. } | I::UnaryI { dst, .. } => {
                self.byte_views.remove(dst);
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
