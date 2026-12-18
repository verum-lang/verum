//! A never-returning primitive can have a synthetic normal epilogue.
//! Prove its sole RetV unreachable without admitting arbitrary unit returns.
use verum_ast::{FunctionDecl, ty::TypeKind};
use verum_vbc::{FunctionDescriptor, Instruction, TypeId, TypeRef, bytecode::decode_instruction};

pub(super) fn dead_unit_return(
    f: &FunctionDescriptor,
    source: &FunctionDecl,
    bytes: &[u8],
    body: &[Instruction],
) -> Option<usize> {
    use Instruction::*;
    // The first operation after installing the handler cannot fall through
    // in either tier. No branch or hidden call can enter the normal cleanup.
    let [TryBegin { handler_offset }, trap, ..] = body else {
        return None;
    };
    // Both instructions raise synchronously in the VM. Native lowering
    // terminates the block after raising. A constant panic or an arbitrary
    // non-returning call does not prove either operand/cleanup contract.
    let operands: &[(verum_vbc::instruction::Reg, TypeId)] = match trap {
        PanicValue { message } => &[(*message, TypeId::TEXT)],
        PanicAt {
            message,
            file,
            line,
            column,
        } => &[
            (*message, TypeId::TEXT),
            (*file, TypeId::TEXT),
            (*line, TypeId::INT),
            (*column, TypeId::INT),
        ],
        _ => return None,
    };
    if f.return_type != TypeRef::Concrete(TypeId::NEVER)
        || f.semantic_return.as_ref() != Some(&f.return_type)
        || !matches!(source.return_type.as_ref()?.kind, TypeKind::Never)
        || !source.generics.is_empty()
        || f.is_generic
        || f.source_receiver.is_some()
        || source.params.len() != operands.len()
        || f.params.len() != operands.len()
        || usize::from(f.register_count) < operands.len()
    {
        return None;
    }
    let params = f.semantic_parameter_types()?;
    for (index, &(operand, ty)) in operands.iter().enumerate() {
        if usize::from(operand.0) != index
            || f.params[index].type_ref != TypeRef::Concrete(ty)
            || params[index].as_ref() != Some(&f.params[index].type_ref)
        {
            return None;
        }
    }

    // The producer owns each input exactly once. The normal path emits all
    // parameter drops. Only Text has nontrivial cleanup on the unwind path.
    let is_drop = |pc: usize, index: usize| {
        matches!(body.get(pc), Some(DropTyped {src, type_ref})
        if usize::from(src.0) == index && Some(type_ref) == params[index].as_ref())
    };
    let mut pc = 2;
    for index in (0..params.len()).rev() {
        if !is_drop(pc, index) {
            return None;
        }
        pc += 1;
    }
    if !matches!(body.get(pc..), Some([TryEnd, RetV, ..])) {
        return None;
    }
    let dead_return = pc + 1;
    pc += 2;
    // Displacements are byte offsets from the end of TryBegin. Decode the
    // actual bytes, so a landing in the middle of an instruction cannot pass.
    let mut offset = 0;
    decode_instruction(bytes, &mut offset).ok()?;
    let handler = offset.checked_add_signed(*handler_offset as isize)?;
    for _ in 1..pc {
        decode_instruction(bytes, &mut offset).ok()?;
    }
    if handler != offset {
        return None;
    }
    for index in (0..params.len()).rev() {
        if params[index] != Some(TypeRef::Concrete(TypeId::TEXT)) {
            continue;
        }
        if !is_drop(pc, index) {
            return None;
        }
        pc += 1;
    }
    matches!(body.get(pc..), Some([RethrowException])).then_some(dead_return)
}
