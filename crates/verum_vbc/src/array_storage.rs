//! Emission-derived array storage facts shared by VBC codegen and native lowering.
//! This module describes actual producers, not semantic array types or ownership.
use crate::encoding::decode_reg;
use crate::instruction::{ArithSubOpcode, Instruction, MemSubOpcode, Reg};
use crate::types::TypeRef;
use verum_common::{Map, Maybe, Set};

/// Physical scalar encoding allowed by a fixed array's declared element type.
/// A compatible allocation or producer must still establish the actual layout.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PackedElement {
    /// Bytes in an element in this encoding.
    pub width: usize,
    /// Floating-point bits require a different decoder from equally wide integers.
    pub float: bool,
}

impl PackedElement {
    /// Format carried by NewTypedArray. Width one uses NewByteArray.
    pub(crate) fn format(self) -> u8 {
        self.width as u8 | if self.float { 0x80 } else { 0 }
    }

    /// An inline scalar has no nested ownership and uses a supported VBC width.
    pub fn for_element(element: &TypeRef) -> Maybe<Self> {
        let TypeRef::Concrete(id) = element else { return None; };
        // Packed values use the VBC integer encoding even when T.size on
        // the selected machine is smaller. The producer still proves width.
        let id = id.builtin_scalar_identity()?;
        if !id.is_numeric() {
            return None;
        }
        let width = verum_common::layout::primitive_size_by_name(id.well_known_name()?)?;
        matches!(width, 1 | 2 | 4 | 8).then_some(Self { width: width as usize, float: id.is_float() })
    }
    /// Resolve the declared element for both source allocation and typed copies.
    /// The fast path for builtins requires no descriptor or substitution.
    pub(crate) fn for_declaration<'a>(
        element: &TypeRef,
        lookup: impl FnMut(crate::TypeId) -> Option<&'a crate::types::TypeDescriptor>,
    ) -> Maybe<Self> {
        if let TypeRef::Concrete(id) = element && (id.is_builtin() || id.word_carrier().is_some()) {
            return Self::for_element(element);
        }
        let expanded = element.clone().expand_aliases_while(lookup, |_| true)?;
        Self::for_element(&expanded)
    }

}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
/// Storage or integer constant established by an emitted producer.
pub enum ArrayResultFact {
    /// Growable List object, not a packed payload.
    List,
    /// A rank-one U64 tensor allocated from an initialized integer sequence.
    IndexTensor,
    /// Packed allocation with checked geometry and a known element count.
    Packed {
        /// Bytes per element.
        width: usize,
        /// Elements use IEEE floating-point encoding.
        float: bool,
        /// Exact allocated element count.
        count: u64,
    },
    /// Integer constant used to establish allocation length.
    Integer(i64),
}

/// Conservative straight-line result facts. Unknown producers, calls and control
/// flow discard proof; they never authorize a raw read. Facts follow actual Mov
/// instructions, so block result handoff does not depend on a departed binding.
#[derive(Clone, Debug, Default)]
pub struct ArrayResultFacts {
    values: Map<Reg, ArrayResultFact>,
    // The allocation is still empty across register moves. Writes and escapes
    // invalidate all aliases without changing their physical List layout.
    fresh_lists: Set<Reg>,
}

impl ArrayResultFacts {
    /// The current value in this register has this proven producer.
    pub fn get(&self, register: Reg) -> Maybe<ArrayResultFact> {
        self.values.get(&register).copied()
    }

    /// The value still comes from an empty List allocation and has not escaped.
    #[cfg(any(feature = "codegen", test))]
    pub(crate) fn is_fresh_list(&self, register: Reg) -> bool {
        self.fresh_lists.contains(&register)
    }

    /// Discard proof across an unknown execution boundary.
    pub fn clear(&mut self) {
        self.values.clear();
        self.fresh_lists.clear();
    }

    /// Discard the fact when this register is overwritten.
    pub fn forget(&mut self, register: Reg) {
        self.values.remove(&register);
        self.fresh_lists.remove(&register);
    }

    /// Advance proof using the actual emitted instruction. Returns whether the
    /// instruction has an explicitly supported straight-line transfer. A body
    /// summary must reject every other instruction, even if a later allocation
    /// could establish a new local fact: unknown control flow may skip it.
    pub fn observe(&mut self, instruction: &Instruction) -> bool {
        use Instruction as I;
        match instruction {
            I::Mov { dst, src } => {
                let fact = self.get(*src);
                let fresh = self.fresh_lists.contains(src);
                self.forget(*dst);
                if let Some(fact) = fact {
                    self.values.insert(*dst, fact);
                    if fresh {
                        self.fresh_lists.insert(*dst);
                    }
                }
            }
            I::CloneTyped { dst, src, type_ref: TypeRef::Array { element, length } } => {
                let copied = match self.get(*src) {
                    Some(ArrayResultFact::List) => {
                        // Copying an element can run its retain implementation.
                        // Only the new List is established after arbitrary user code.
                        let immediate = matches!(element.as_ref(), TypeRef::Concrete(owner)
                            if matches!(crate::copy_plan::builtin_copy_node(*owner),
                                Some(crate::copy_plan::CopyNode::Identity)));
                        if !immediate {
                            self.clear();
                        }
                        ArrayResultFact::List
                    }
                    Some(fact @ ArrayResultFact::Packed { width, float, count })
                        if count == *length && PackedElement::for_element(element)
                            == Some(PackedElement { width, float }) => fact,
                    _ => {
                        self.clear();
                        return false;
                    }
                };
                self.record_selected_result(*dst, copied);
            }
            I::CloneTyped { dst, src, type_ref: TypeRef::Concrete(owner) }
                if matches!(crate::copy_plan::builtin_copy_node(*owner), Some(crate::copy_plan::CopyNode::Identity)) =>
            {
                // A completed primitive copy can carry a scalar constant. It
                // cannot certify packed or List storage for its destination.
                let source = self.get(*src);
                self.forget(*dst);
                if let Some(value @ ArrayResultFact::Integer(_)) = source {
                    self.values.insert(*dst, value);
                }
            }
            I::DropTyped { src, type_ref: TypeRef::Concrete(owner) }
                if matches!(crate::drop_plan::builtin_drop_plan(*owner), Some(crate::drop_plan::DropPlan::Ignore)) =>
            {
                self.forget(*src);
            }
            I::LoadI { dst, value } => {
                self.record_selected_result(*dst, ArrayResultFact::Integer(*value));
            }
            I::LoadSmallI { dst, value } => {
                self.record_selected_result(*dst, ArrayResultFact::Integer(i64::from(*value)));
            }
            I::NewList { dst, .. } => {
                self.values.insert(*dst, ArrayResultFact::List);
                self.fresh_lists.insert(*dst);
            }
            I::InitMemory { dst, type_ref: TypeRef::Array { element, length }, .. } => {
                self.forget(*dst);
                if let Some(packed) = PackedElement::for_element(element) {
                    if length
                        .checked_mul(packed.width as u64)
                        .is_some_and(|n| n <= isize::MAX as u64)
                    {
                        self.values.insert(
                            *dst,
                            ArrayResultFact::Packed {
                                width: packed.width,
                                float: packed.float,
                                count: *length,
                            },
                        );
                    }
                } else if !element.is_generic() {
                    self.values.insert(*dst, ArrayResultFact::List);
                }
            }
            I::InitMemory { dst, .. } => {
                self.forget(*dst);
            }
            I::TensorExtended { sub_op, operands }
                if crate::instruction::TensorSubOpcode::from_byte(*sub_op)
                    == Some(crate::instruction::TensorSubOpcode::TensorFromSliceUsize) =>
            {
                let Some((destination, [])) = scalar_register_pair(operands) else {
                    self.clear();
                    return false;
                };
                self.record_selected_result(destination, ArrayResultFact::IndexTensor);
            }
            I::TensorExtended { sub_op, operands }
                if crate::instruction::TensorSubOpcode::from_byte(*sub_op)
                    == Some(crate::instruction::TensorSubOpcode::Where) =>
            {
                let Some(([dst, _, left, right], [])) = register_prefix(operands) else {
                    self.clear();
                    return false;
                };
                // Selection preserves the exact integer encoding and rank only
                // when either choice has that representation. Shape and dtype
                // equality are checked by WHERE before any result is issued.
                let index_tensor = [left, right].into_iter()
                    .all(|reg| self.get(reg) == Some(ArrayResultFact::IndexTensor));
                self.forget(dst);
                if index_tensor {
                    self.record_selected_result(dst, ArrayResultFact::IndexTensor);
                }
            }
            I::MemExtended { sub_op, operands } if *sub_op == MemSubOpcode::X25519ScalarMult.to_byte() => {
                let Ok((dst, _)) = crate::encoding::decode_x25519_operands(operands, &mut 0) else {
                    self.clear();
                    return false;
                };
                self.record_selected_result(dst, ArrayResultFact::Packed { width: 1, float: false, count: 32 });
            }
            I::MemExtended { sub_op, operands } => {
                let Some(layout) = crate::encoding::PackedArrayLayout::for_subopcode(*sub_op) else {
                    self.clear();
                    return false;
                };
                let Ok(array) = layout.decode(operands, &mut 0) else {
                    self.clear();
                    return false;
                };
                let [dst, count_reg, _] = array.regs;
                match MemSubOpcode::from_byte(*sub_op) {
                    Some(MemSubOpcode::ByteArrayStore | MemSubOpcode::TypedArrayStore) => {
                        self.fresh_lists.clear();
                    }
                    Some(MemSubOpcode::ByteArrayLoad | MemSubOpcode::TypedArrayLoad) => {
                        self.forget(dst);
                    }
                    Some(MemSubOpcode::NewByteArray | MemSubOpcode::NewTypedArray) => {
                        let count = match self.get(count_reg) {
                            Some(ArrayResultFact::Integer(n)) => u64::try_from(n).ok(),
                            _ => None,
                        };
                        self.forget(dst);
                        let width = usize::from(array.format & 0x7f);
                        if let Some(count) = count
                            && count.checked_mul(width as u64).is_some_and(|n| n <= isize::MAX as u64)
                        {
                            self.values.insert(dst, ArrayResultFact::Packed {
                                width,
                                float: array.format & 0x80 != 0,
                                count,
                            });
                        }
                    }
                    _ => {
                        self.clear();
                        return false;
                    }
                }
            }
            I::CbgrExtended { sub_op, operands }
                if crate::instruction::CbgrSubOpcode::from_byte(*sub_op)
                    == Some(crate::instruction::CbgrSubOpcode::SliceLen) =>
            {
                let Some((destination, [])) = scalar_register_pair(operands) else {
                    self.clear();
                    return false;
                };
                self.forget(destination);
            }
            I::ArithExtended { sub_op, operands }
                if ArithSubOpcode::from_byte(*sub_op) == Some(ArithSubOpcode::SextI) =>
            {
                let Some((destination, [8 | 16 | 32 | 64, 64])) = scalar_register_pair(operands) else {
                    self.clear();
                    return false;
                };
                self.forget(destination);
            }
            I::LoadK { dst, .. }
            | I::LoadF { dst, .. }
            | I::LoadTrue { dst }
            | I::LoadFalse { dst }
            | I::LoadUnit { dst }
            | I::LoadT { dst, .. }
            | I::BinaryI { dst, .. }
            | I::BinaryF { dst, .. }
            | I::UnaryI { dst, .. }
            | I::UnaryF { dst, .. }
            | I::Bitwise { dst, .. }
            | I::CmpI { dst, .. }
            | I::CmpF { dst, .. }
            | I::CmpU { dst, .. }
            | I::Not { dst, .. }
            | I::CvtIF { dst, .. }
            | I::CvtFI { dst, .. }
            | I::CvtToI { dst, .. }
            | I::GetF { dst, .. }
            | I::GetE { dst, .. }
            | I::Len { dst, .. } => self.forget(*dst),
            // Primitive DropTyped is a compiler no-op with zero user drop glue.
            I::DropTyped {
                type_ref: crate::types::TypeRef::Concrete(id),
                ..
            } if id.is_numeric()
                || matches!(
                    *id,
                    crate::types::TypeId::BOOL
                        | crate::types::TypeId::CHAR
                        | crate::types::TypeId::UNIT
                ) => {}
            // Dropping can invoke user glue, with the same unknown side effects
            // as a call. It is not merely a register overwrite.
            I::DropRef { .. } => {
                self.clear();
                return false;
            }
            I::ListPush { .. } | I::SetE { .. } => self.fresh_lists.clear(),
            I::Nop | I::Assert { .. } => {}
            // Clones, reference accesses and calls need their selected producer
            // contract. Branch/loop joins need a meet, not last-emitted-wins.
            _ => {
                self.clear();
                return false;
            }
        }
        true
    }

    /// Record a result only after its actual selected producer has been proved.
    /// Type declarations and method spelling are not sufficient evidence.
    pub fn record_selected_result(&mut self, register: Reg, fact: ArrayResultFact) {
        self.fresh_lists.remove(&register);
        self.values.insert(register, fact);
    }
}

/// Read the destination and source before an extended scalar operation's immediates.
fn scalar_register_pair(operands: &[u8]) -> Option<(Reg, &[u8])> {
    let ([destination, _], rest) = register_prefix(operands)?;
    Some((destination, rest))
}

fn register_prefix<const N: usize>(operands: &[u8]) -> Option<([Reg; N], &[u8])> {
    let mut cursor = 0;
    let mut registers = [Reg(0); N];
    for register in &mut registers {
        let start = cursor;
        *register = decode_reg(operands, &mut cursor).ok()?;
        let width = if register.0 < 128 { 1 } else { 2 };
        if cursor - start != width { return None; }
    }
    Some((registers, &operands[cursor..]))
}

/// Summarize one completed, straight-line executable body. This establishes the
/// returned storage only; the caller must independently prove that this exact
/// body is selected. Declarations, stubs and signatures supply no storage fact.
///
/// Only a linear successful path supplies a summary. A structured handler that
/// drops locals and rethrows has no return edge. A returning call invalidates
/// earlier facts. A later fresh allocation can establish its own geometry.
/// Other branches, recovery, suspension and unknown instructions have no summary.
pub fn straight_line_array_return(instructions: &[Instruction]) -> Maybe<ArrayResultFact> {
    let mut facts = ArrayResultFacts::default();
    let mut result = None;
    let mut returned = false;
    let mut handlers = verum_common::List::new();
    let mut pc = 0;
    while let Some(instruction) = instructions.get(pc) {
        match instruction {
            Instruction::Nop if returned => {}
            _ if returned => return None,
            Instruction::TryBegin { handler_offset } => {
                let handler = pc.checked_add_signed(*handler_offset as isize)?;
                if handler <= pc || handler >= instructions.len()
                    || handlers.last().is_some_and(|outer| handler >= *outer) { return None; }
                handlers.push(handler);
            }
            Instruction::TryEnd => {
                // The normal edge jumps over this scope's complete handler.
                // A handler that can resume, return, or enter another region
                // may produce a different value and needs a control-flow join.
                let handler = handlers.pop()?;
                let jump = pc.checked_add(1)?;
                if handler != jump.checked_add(1)? { return None; }
                let Instruction::Jmp { offset } = instructions.get(jump)? else { return None; };
                let resume = jump.checked_add_signed(*offset as isize)?;
                let (last, drops) = instructions.get(handler..resume)?.split_last()?;
                if !matches!(last, Instruction::RethrowException) || drops.is_empty()
                    || !drops.iter().all(|op| matches!(op, Instruction::DropTyped { .. })) { return None; }
                pc = resume;
                continue;
            }
            Instruction::Ret { value } => {
                if !handlers.is_empty() { return None; }
                returned = true;
                result = match facts.get(*value) {
                    Some(fact @ (ArrayResultFact::List | ArrayResultFact::Packed { .. })) => {
                        Some(fact)
                    }
                    _ => None,
                };
            }
            Instruction::RetV => return None,
            Instruction::Call { .. } | Instruction::CallG { .. } | Instruction::CallM { .. } => {
                facts.clear();
            }
            _ if !facts.observe(instruction) => return None,
            _ => {}
        }
        pc += 1;
    }
    result
}

#[cfg(test)]
#[path = "../tests/codegen/array_result_facts.rs"]
mod tests;
