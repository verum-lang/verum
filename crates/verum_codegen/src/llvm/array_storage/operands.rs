//! Decoded array operand roles shared by native admission and range projection.
use smallvec::{SmallVec, smallvec};
use verum_common::{Maybe, Set};
use verum_vbc::{
    encoding::{
        PackedArrayLayout, SliceProjectionLayout, decode_conversion_registers,
        decode_integer_extension, decode_reg,
    },
    instruction::{ArithSubOpcode, CbgrSubOpcode, Instruction as I, MemSubOpcode, Reg, RegRange},
};

#[derive(Clone, Copy, Default)]
pub(in crate::llvm) enum Assignment {
    #[default]
    None,
    Overwrite(Reg),
    OverwriteRange(RegRange),
    OverwritePair(Reg, Reg),
    Move(Reg, Reg),
    Allocate(Reg),
}

#[derive(Default)]
pub(in crate::llvm) struct Operands {
    pub(in crate::llvm) assignment: Assignment,
    // A release or publication of any alias ends proof for the allocation.
    pub(in crate::llvm) escapes: SmallVec<[Reg; 3]>,
    pub(in crate::llvm) takes_places: bool,
    pub(in crate::llvm) projection: Maybe<Reg>,
    pub(in crate::llvm) packed_base: Maybe<Reg>,
}

impl Operands {
    /// The source is consumed before the destination is overwritten, even
    /// in place. No scalar conversion forwards a storage identity.
    pub(in crate::llvm) fn scalar_conversion(op: &I) -> Maybe<(Reg, Reg)> {
        match *op {
            I::CvtIF { dst, src }
            | I::CvtFI { dst, src, .. }
            | I::CvtIC { dst, src }
            | I::CvtCI { dst, src }
            | I::CvtBI { dst, src }
            | I::CvtToF { dst, src }
            | I::CvtToI { dst, src } => Some((dst, src)),
            I::ArithExtended { sub_op, ref operands } => {
                Self::arithmetic_conversion(ArithSubOpcode::from_byte(sub_op)?, operands)
            }
            _ => None,
        }
    }

    /// A register prefix alone cannot prove a write. Check the entire
    /// conversion before killing an alias, including its width immediates.
    pub(in crate::llvm) fn arithmetic_conversion(
        kind: ArithSubOpcode,
        operands: &[u8],
    ) -> Maybe<(Reg, Reg)> {
        use ArithSubOpcode as A;
        match kind {
            A::SextI | A::ZextI => {
                let (dst, src, _, _) = decode_integer_extension(operands).ok()?;
                Some((dst, src))
            }
            A::IntTrunc => {
                let (dst, src, tail) = decode_conversion_registers(operands).ok()?;
                matches!(tail, [1..=64]).then_some((dst, src))
            }
            A::FptruncF | A::FpextF | A::F32ToBits | A::F32FromBits | A::F64ToBits
            | A::F64FromBits => {
                let (dst, src, tail) = decode_conversion_registers(operands).ok()?;
                tail.is_empty().then_some((dst, src))
            }
            _ => None,
        }
    }

    pub(in crate::llvm) fn float_truncation(op: &I) -> Maybe<(Reg, Reg)> {
        let I::ArithExtended { sub_op, operands } = op else { return None };
        if *sub_op != ArithSubOpcode::FptruncF.to_byte() {
            return None;
        }
        Self::arithmetic_conversion(ArithSubOpcode::FptruncF, operands)
    }

    pub(in crate::llvm) fn preserves_slice_parameters(&self, inputs: &Set<Reg>) -> bool {
        let writes_input = match self.assignment {
            Assignment::None => false,
            Assignment::Overwrite(dst) | Assignment::Allocate(dst) => inputs.contains(&dst),
            Assignment::OverwriteRange(range) => range.iter().any(|dst| inputs.contains(&dst)),
            Assignment::OverwritePair(a, b) => inputs.contains(&a) || inputs.contains(&b),
            Assignment::Move(dst, src) => inputs.contains(&dst) || inputs.contains(&src),
        };
        !writes_input
            && !self.escapes.iter().any(|reg| inputs.contains(reg))
            && !self.projection.is_some_and(|reg| inputs.contains(&reg))
            && !self.packed_base.is_some_and(|reg| inputs.contains(&reg))
    }

    // Text extent and byte-view operations borrow the contents of their input,
    // never its register. Reject an array masquerading as that input, and malformed encodings.
    pub(in crate::llvm) fn for_returned_projection(op: &I) -> Maybe<Self> {
        use verum_vbc::instruction::TextSubOpcode;
        let I::TextExtended { sub_op, operands } = op else {
            return Self::for_packed_result(op);
        };
        match TextSubOpcode::from_byte(*sub_op)? {
            TextSubOpcode::AsBytes
            | TextSubOpcode::ByteLen
            | TextSubOpcode::IsEmpty
            | TextSubOpcode::Capacity => {}
            _ => return None,
        }
        let mut cursor = 0;
        let dst = decode_reg(operands, &mut cursor).ok()?;
        let source = decode_reg(operands, &mut cursor).ok()?;
        (cursor == operands.len()).then(|| Self {
            assignment: Assignment::Overwrite(dst),
            escapes: smallvec![source],
            ..Self::default()
        })
    }

    // The return tracer can distinguish references into unrelated fields
    // from publication of a result alias. Other operand consumers retain
    // their own, more restrictive admission.
    pub(in crate::llvm) fn for_packed_result(op: &I) -> Maybe<Self> {
        // Creating a closure without captures writes only its destination.
        // In particular a map_err callback between two projections cannot
        // publish the backing array. Captured registers still require a
        // separate lifetime proof and remain opaque here.
        if let I::NewClosure { dst, captures, .. } = op
            && captures.is_empty()
        {
            return Some(Self { assignment: Assignment::Overwrite(*dst), ..Self::default() });
        }
        let I::CbgrExtended { sub_op, operands } = op else { return Self::decode(op) };
        let mut result = Self::default();
        let mut cursor = 0;
        result.assignment = match CbgrSubOpcode::from_byte(*sub_op)? {
            CbgrSubOpcode::RefListElement => {
                let ([dst, container, index], _) =
                    verum_vbc::encoding::decode_element_projection(operands, &mut cursor).ok()?;
                if cursor != operands.len() {
                    return None;
                }
                // An element projection exposes its container and index, not the
                // address of the register holding the container.
                result.escapes.push(container);
                result.escapes.push(index);
                Assignment::Overwrite(dst)
            }
            CbgrSubOpcode::RefField => {
                let ([dst, base], _) = verum_vbc::encoding::decode_record_field_projection(
                    operands, &mut cursor,
                ).ok()?;
                if cursor != operands.len() { return None; }
                // A field projection exposes its object, not the
                // address of the register holding the object.
                result.escapes.push(base);
                Assignment::Overwrite(dst)
            }
            CbgrSubOpcode::CapAttenuate => {
                let dst = decode_reg(operands, &mut cursor).ok()?;
                result.escapes.push(decode_reg(operands, &mut cursor).ok()?);
                if cursor + 2 != operands.len() { return None; }
                Assignment::Overwrite(dst)
            }
            _ => return Self::decode(op),
        };
        Some(result)
    }

    pub(in crate::llvm) fn decode(op: &I) -> Maybe<Self> {
        use Assignment::*;
        let mut result = Self::default();
        let mut escapes = SmallVec::new();
        result.assignment = match op {
            I::LoadI { dst, .. }
            | I::LoadSmallI { dst, .. }
            | I::LoadK { dst, .. }
            | I::LoadUnit { dst }
            | I::LoadTrue { dst }
            | I::LoadFalse { dst }
            | I::LoadNil { dst }
            | I::NewList { dst, .. }
            | I::New { dst, .. }
            | I::MakeVariant { dst, .. }
            | I::MakeVariantTyped { dst, .. }
            | I::StaticSlotRef { dst, .. }
            | I::ProgramStaticGet { dst, .. }
            | I::Len { dst, .. } => Overwrite(*dst),
            // The context stack publishes a value, never the address of its
            // register. Popping the binding cannot undo an earlier escape.
            I::CtxEnd => None,
            I::CtxProvide { value, .. } | I::ProgramStaticSet { value, .. } => {
                escapes.push(*value);
                None
            }
            I::AtomicLoad { dst, ptr, .. } => {
                escapes.push(*ptr);
                Overwrite(*dst)
            }
            I::AtomicStore { ptr, val, .. } => {
                escapes = smallvec![*ptr, *val];
                None
            }
            I::AtomicCas { dst, ptr, expected, desired, .. } => {
                escapes = smallvec![*ptr, *expected, *desired];
                Overwrite(*dst)
            }
            I::AtomicFence { .. } => None,
            I::Mov { dst, src } => Move(*dst, *src),
            I::Pack { dst, src_start, count } => {
                // Tuple formation publishes the inputs before replacing dst,
                // even if dst is itself in the source range.
                src_start.0.checked_add(u16::from(count.saturating_sub(1)))?;
                escapes.extend(RegRange::new(*src_start, *count).iter());
                Overwrite(*dst)
            }
            I::Unpack { dst_start, tuple, count } => {
                dst_start.0.checked_add(u16::from(count.saturating_sub(1)))?;
                escapes.push(*tuple);
                OverwriteRange(RegRange::new(*dst_start, *count))
            }
            I::ListPush { list, val } => {
                escapes = smallvec![*list, *val];
                None
            }
            I::Assert { cond, .. } => {
                escapes.push(*cond);
                None
            }
            I::Await { dst, task } => {
                escapes.push(*task);
                Overwrite(*dst)
            }
            I::Exp10 { dst, src, .. }
            | I::ScalarBitcast { dst, src, .. }
            | I::CloneTyped { dst, src, .. }
            | I::UnaryI { dst, src, .. }
            | I::UnaryF { dst, src, .. }
            | I::Not { dst, src }
            | I::IterNew { dst, iterable: src } => {
                escapes.push(*src);
                Overwrite(*dst)
            }
            I::InitMemory { dst, type_ref, .. } => {
                let is_packed = matches!(
                    type_ref,
                    verum_vbc::types::TypeRef::Array { element, .. }
                        if verum_vbc::array_storage::PackedElement::for_element(element).is_some()
                );
                if is_packed {
                    Allocate(*dst)
                } else {
                    Overwrite(*dst)
                }
            }
            // The iterator element and availability flag are separately
            // allocated registers. No interval between them is written.
            I::IterNext { dst, has_next, iter } if dst != has_next => {
                escapes.push(*iter);
                OverwritePair(*dst, *has_next)
            }
            I::LocalStorage { local, .. } => {
                // A stable address-taken cell exposes its own aliases. Other
                // allocations retain their independent producer evidence.
                result.takes_places = true;
                escapes.push(*local);
                None
            }
            I::Ref { dst, src }
            | I::RefMut { dst, src }
            | I::RefLocal { dst, src }
            | I::RefObj { dst, src }
            | I::RefChecked { dst, src, .. }
            | I::RefUnsafe { dst, src, .. } => {
                result.takes_places = true;
                escapes.push(*src);
                Overwrite(*dst)
            }
            I::BoundedInteger { dst, a, b, .. } | I::RemQuo { dst, a, b, .. } | I::BinaryI { dst, a, b, .. }
            | I::BinaryF { dst, a, b, .. }
            | I::CmpI { dst, a, b, .. }
            | I::CmpF { dst, a, b, .. }
            // Native CmpG reads both values and writes one result. Treat either
            // operand as an escape, including when it aliases the destination.
            | I::CmpG { dst, a, b, .. }
            | I::CmpU { dst, a, b, .. }
            | I::Bitwise { dst, a, b, .. } => {
                escapes = smallvec![*a, *b];
                Overwrite(*dst)
            }
            I::GetE { dst, idx, .. } => {
                escapes.push(*idx);
                Overwrite(*dst)
            }
            I::GetF { dst, obj, .. }
            | I::GetFieldNamed { dst, obj, .. }
            | I::GetVariantData { dst, variant: obj, .. }
            | I::GetTag { dst, variant: obj }
            | I::IsVar { dst, value: obj, .. }
            | I::AsVar { dst, value: obj, .. } => {
                escapes.push(*obj);
                Overwrite(*dst)
            }
            I::SetF { obj, value, .. }
            | I::SetFieldNamed { obj, value, .. }
            | I::SetVariantData { variant: obj, value, .. } => {
                escapes = smallvec![*obj, *value];
                None
            }
            I::SetE { idx, value, .. } => {
                escapes = smallvec![*idx, *value];
                None
            }
            I::DropRef { src } | I::DropTyped { src, .. } => {
                escapes.push(*src);
                None
            }
            I::Call { dst, args, .. } | I::CallG { dst, args, .. }
            | I::CallM { dst, args, .. } | I::Spawn { dst, args, .. } => {
                args.start
                    .0
                    .checked_add(u16::from(args.count.saturating_sub(1)))?;
                result.takes_places = true;
                escapes.extend(args.iter());
                if let I::CallM { receiver, .. } = op {
                    escapes.push(*receiver);
                }
                Overwrite(*dst)
            }
            I::MemExtended { sub_op, operands } if *sub_op == MemSubOpcode::X25519ScalarMult.to_byte() => {
                let (dst, _) = verum_vbc::encoding::decode_x25519_operands(operands, &mut 0).ok()?;
                Allocate(dst)
            }
            I::MemExtended { sub_op, operands }
                if matches!(
                    MemSubOpcode::from_byte(*sub_op),
                    Some(MemSubOpcode::StaticMutAddr | MemSubOpcode::StaticMutAddrSized)
                ) =>
            {
                let mut cursor = 0;
                let dst = decode_reg(operands, &mut cursor).ok()?;
                let trailing = if *sub_op == MemSubOpcode::StaticMutAddrSized.to_byte() { 4 } else { 2 };
                if cursor + trailing != operands.len() {
                    return Option::None;
                }
                Overwrite(dst)
            }
            I::MemExtended { sub_op, operands } if *sub_op == MemSubOpcode::NewByteList.to_byte() => {
                let mut cursor = 0;
                let dst = decode_reg(operands, &mut cursor).ok()?;
                let capacity = decode_reg(operands, &mut cursor).ok()?;
                if cursor != operands.len() { return Option::None; }
                escapes.push(capacity);
                Overwrite(dst)
            }
            I::MemExtended { sub_op, operands } => {
                let array = PackedArrayLayout::for_subopcode(*sub_op)?
                    .decode(operands, &mut 0)
                    .ok()?;
                let [a, b, c] = array.regs;
                match MemSubOpcode::from_byte(*sub_op)? {
                    MemSubOpcode::NewByteArray | MemSubOpcode::NewTypedArray => {
                        escapes = smallvec![b, c];
                        Allocate(a)
                    }
                    MemSubOpcode::ByteArrayStore | MemSubOpcode::TypedArrayStore => {
                        result.packed_base = Some(a);
                        escapes = smallvec![b, c];
                        None
                    }
                    MemSubOpcode::ByteArrayLoad | MemSubOpcode::TypedArrayLoad => {
                        result.packed_base = Some(b);
                        escapes.push(c);
                        Overwrite(a)
                    }
                    MemSubOpcode::ByteArrayElementAddr | MemSubOpcode::TypedArrayElementAddr => {
                        escapes = smallvec![b, c];
                        Overwrite(a)
                    }
                    _ => return Option::None,
                }
            }
            I::CbgrExtended { sub_op, operands } => {
                let mut cursor = 0;
                match CbgrSubOpcode::from_byte(*sub_op)? {
                    CbgrSubOpcode::RefSlice => {
                        let ([dst, source, start, len], _) =
                            SliceProjectionLayout::decode(operands, &mut cursor).ok()?;
                        if cursor != operands.len() {
                            return Option::None;
                        }
                        result.projection = Some(source);
                        escapes = smallvec![start, len];
                        Overwrite(dst)
                    }
                    CbgrSubOpcode::SliceLen => {
                        let dst = decode_reg(operands, &mut cursor).ok()?;
                        decode_reg(operands, &mut cursor).ok()?;
                        if cursor != operands.len() {
                            return Option::None;
                        }
                        Overwrite(dst)
                    }
                    _ => return Option::None,
                }
            }
            // Witness selection carries only type descriptors. The following
            // call still exposes all of its actual register arguments.
            I::BindMethodReceiver { .. }
            | I::BindProtocolReceiver { .. }
            | I::SetCallWitness { .. }
            | I::AsyncYield
            | I::Jmp { .. }
            | I::JmpIf { .. }
            | I::JmpNot { .. }
            | I::JmpCmp { .. }
            | I::Panic { .. }
            | I::Ret { .. }
            | I::RetV
            | I::Nop => None,
            _ => {
                let (dst, src) = Self::scalar_conversion(op)?;
                escapes.push(src);
                Overwrite(dst)
            }
        };
        result.escapes = escapes;
        Some(result)
    }
}
