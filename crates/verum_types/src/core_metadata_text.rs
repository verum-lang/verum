use verum_ast::FunctionDecl;
use verum_vbc::{FunctionDescriptor, Instruction, TypeId, TypeRef, instruction::TextSubOpcode};

/// The VM and LLVM implementations perform these operations without
/// dispatching to a user method. Generic Len is different, even with a
/// Text hint: the VM can invoke a wrapper's deref during receiver peeling.
pub(super) fn local_query(sub_op: u8) -> bool {
    matches!(
        TextSubOpcode::from_byte(sub_op),
        Some(TextSubOpcode::IntToText | TextSubOpcode::AsBytes | TextSubOpcode::ByteLen)
    )
}

/// Check the complete source and wire shape before the local instruction
/// classification can be used. Other instructions still need their own proof.
pub(super) fn valid_operand_shape(
    function: &FunctionDescriptor,
    source: &FunctionDecl,
    op: &Instruction,
) -> bool {
    let limit = function.register_count;
    match op {
        Instruction::RetV => {
            function.return_type == TypeRef::Concrete(TypeId::UNIT)
                && source
                    .return_type
                    .as_ref()
                    .is_none_or(|ty| matches!(ty.kind, verum_ast::ty::TypeKind::Unit))
        }
        Instruction::Concat { dst, a, b } => [dst, a, b].iter().all(|r| r.0 < limit),
        Instruction::TextExtended { sub_op, operands } if local_query(*sub_op) => {
            let mut cursor = 0;
            for _ in 0..2 {
                let Ok(reg) = verum_vbc::encoding::decode_reg(operands, &mut cursor) else {
                    return false;
                };
                if reg.0 >= limit {
                    return false;
                }
            }
            cursor == operands.len()
        }
        _ => true,
    }
}
