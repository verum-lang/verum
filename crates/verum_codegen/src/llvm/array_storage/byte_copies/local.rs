//! A local initializer is a producer only while its allocation stays private.
//! Check both exits of the protected copy before exporting its payload.
use super::{ArrayResultFact, ByteCopy, CopySource, payload_matches};
use verum_common::Maybe;
use verum_vbc::{
    array_storage::ArrayResultFacts,
    encoding::PackedArrayLayout,
    instruction::{Instruction as I, MemSubOpcode, Reg},
    module::{FunctionDescriptor, VbcModule},
    types::{TypeId, TypeRef},
};

pub(in crate::llvm::array_storage) fn private_bytes(
    prefix: &[I],
    registers: u16,
    root: Reg,
    length: u64,
) -> Maybe<()> {
    let mut facts = ArrayResultFacts::default();
    let mut allocated = false;
    let expected = ArrayResultFact::Packed {
        width: 1,
        float: false,
        count: length,
    };
    for op in prefix {
        let valid = |reg: Reg| reg.0 < registers;
        let integer = |reg| match facts.get(reg) {
            Some(ArrayResultFact::Integer(value)) => Some(value),
            _ => None,
        };
        match op {
            I::LoadI { dst, .. } | I::LoadSmallI { dst, .. } if valid(*dst) => {}
            I::Mov { dst, src } if valid(*dst) && valid(*src) && facts.get(*src).is_some() => {}
            I::MemExtended { sub_op, operands } => {
                let layout = PackedArrayLayout::for_subopcode(*sub_op)?;
                let [array, index, value] = layout.decode(operands, &mut 0).ok()?.regs;
                if ![array, index, value].into_iter().all(valid) {
                    return None;
                }
                let n = u64::try_from(integer(index)?).ok()?;
                integer(value)?;
                match MemSubOpcode::from_byte(*sub_op)? {
                    MemSubOpcode::NewByteArray if n == length && !allocated => allocated = true,
                    MemSubOpcode::ByteArrayStore
                        if n < length && facts.get(array) == Some(expected) => {}
                    _ => return None,
                }
            }
            _ => return None,
        }
        if !facts.observe(op) {
            return None;
        }
    }
    (allocated && facts.get(root) == Some(expected)).then_some(())
}

pub(super) fn selected(module: &VbcModule, f: &FunctionDescriptor, body: &[I]) -> Maybe<ByteCopy> {
    let [
        prefix @ ..,
        I::TryBegin { handler_offset },
        I::MakeVariantTyped {
            dst: shell,
            type_id,
            tag,
            field_count: 1,
        },
        I::CloneTyped { dst, src, type_ref },
        I::SetVariantData {
            variant,
            field: 0,
            value,
        },
        I::Mov {
            dst: result,
            src: from,
        },
        normal,
        I::TryEnd,
        I::Jmp { offset },
        cleanup,
        I::RethrowException,
        I::Ret { value: returned },
    ] = body
    else {
        return None;
    };
    let TypeRef::Array { element, length } = type_ref else {
        return None;
    };
    let release = |op: &I| {
        matches!(op, I::DropTyped { src: reg, type_ref: ty }
        if reg == src && ty == type_ref)
    };
    // Offsets are relative to the branch itself. The exceptional path
    // releases exactly the same owner and cannot resume at the return.
    let handler = prefix.len() + 8;
    if prefix.len().checked_add_signed(*handler_offset as isize)? != handler
        || (handler - 1).checked_add_signed(*offset as isize)? != body.len() - 1
        || !release(normal)
        || !release(cleanup)
        || **element != TypeRef::Concrete(TypeId::U8)
        || *length == 0
        || shell != variant
        || shell != from
        || value != dst
        || result != returned
        || shell == src
        || shell == dst
        || src == dst
        || result == src
        || [shell, dst, src, result]
            .iter()
            .any(|reg| reg.0 >= f.register_count)
    {
        return None;
    }
    let owner = TypeId(*type_id);
    payload_matches(module, &f.return_type, owner, *tag, type_ref)?;
    private_bytes(prefix, f.register_count, *src, *length)?;
    Some(ByteCopy {
        source: CopySource::Local,
        source_pc: prefix.len() + 1,
        count: *length,
        target: f.id,
        guarded: false,
        raw: *src,
        output: *dst,
        variant: Some((owner, *tag)),
    })
}
