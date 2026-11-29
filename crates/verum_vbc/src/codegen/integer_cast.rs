use super::VbcCodegen;
use crate::instruction::{
    ArithSubOpcode, BinaryIntOp, BitwiseOp, CompareOp, Instruction, LayoutProperty, Reg,
};
use crate::types::TypeRef;
use verum_common::well_known_types::MACHINE_INTEGER_PROTOCOL;

impl VbcCodegen {
    pub(super) fn has_machine_integer_bound(&self, target: &TypeRef) -> bool {
        let Some(owner) = self.nominal_type_id(MACHINE_INTEGER_PROTOCOL) else {
            return false;
        };
        let Some(premises) = self.current_protocol_bounds.get(target) else {
            return false;
        };
        let integer = TypeRef::Concrete(owner);
        premises.iter().any(|bound| bound.application == integer)
            || self
                .protocol_hierarchy(premises.clone(), Some(target))
                .is_some_and(|ancestors| ancestors.iter().any(|bound| bound.application == integer))
    }

    pub(super) fn truncate_wide_integer(&mut self, src: Reg) -> Reg {
        let dst = self.ctx.alloc_temp();
        let mut operands = Vec::new();
        Self::write_reg(&mut operands, dst.0);
        Self::write_reg(&mut operands, src.0);
        operands.push(64);
        self.ctx.emit(Instruction::ArithExtended {
            sub_op: ArithSubOpcode::IntTrunc.to_byte(),
            operands,
        });
        dst
    }

    /// A wide value also carries signedness in the VM. The typed left
    /// operand supplies the target representation while OR preserves all bits.
    pub(super) fn copy_wide_integer_bits(&mut self, dst: Reg, src: Reg, signed: bool) {
        let zero = self.ctx.add_const_i128(0, signed);
        self.ctx.emit(Instruction::LoadK {
            dst,
            const_id: zero.0,
        });
        self.ctx.emit(Instruction::Bitwise {
            op: BitwiseOp::Or,
            dst,
            a: dst,
            b: src,
        });
    }

    /// The same serialized body can return an ordinary word or a wide integer.
    /// Its caller supplies the target's width and signedness through the frame.
    pub(super) fn cast_wide_to_integer_parameter(&mut self, src: Reg, target: &TypeRef) -> Reg {
        let dst = self.ctx.alloc_temp();
        let width = self.ctx.alloc_temp();
        let limit = self.ctx.alloc_temp();
        let condition = self.ctx.alloc_temp();
        let narrow = self.ctx.new_label("cast_integer_word");
        let wide_unsigned = self.ctx.new_label("cast_unsigned_wide");
        let unsigned = self.ctx.new_label("cast_unsigned_word");
        let done = self.ctx.new_label("cast_integer_done");
        self.ctx.emit(Instruction::TypeLayout {
            dst: width,
            type_ref: target.clone(),
            property: LayoutProperty::Bits,
        });
        self.ctx.emit(Instruction::LoadI {
            dst: limit,
            value: 64,
        });
        self.ctx.emit(Instruction::CmpI {
            op: CompareOp::Le,
            dst: condition,
            a: width,
            b: limit,
        });
        self.ctx
            .emit_forward_jump(&narrow, |offset| Instruction::JmpIf {
                cond: condition,
                offset,
            });
        self.ctx.emit(Instruction::TypeLayout {
            dst: condition,
            type_ref: target.clone(),
            property: LayoutProperty::IsSigned,
        });
        self.ctx
            .emit_forward_jump(&wide_unsigned, |offset| Instruction::JmpNot {
                cond: condition,
                offset,
            });
        self.copy_wide_integer_bits(dst, src, true);
        self.ctx
            .emit_forward_jump(&done, |offset| Instruction::Jmp { offset });
        self.ctx.define_label(&wide_unsigned);
        self.copy_wide_integer_bits(dst, src, false);
        self.ctx
            .emit_forward_jump(&done, |offset| Instruction::Jmp { offset });

        self.ctx.define_label(&narrow);
        let word = self.truncate_wide_integer(src);
        let excess = self.ctx.alloc_temp();
        let aligned = self.ctx.alloc_temp();
        self.ctx.emit(Instruction::BinaryI {
            op: BinaryIntOp::Sub,
            dst: excess,
            a: limit,
            b: width,
        });
        self.ctx.emit(Instruction::Bitwise {
            op: BitwiseOp::Shl,
            dst: aligned,
            a: word,
            b: excess,
        });
        self.ctx.emit(Instruction::TypeLayout {
            dst: condition,
            type_ref: target.clone(),
            property: LayoutProperty::IsSigned,
        });
        self.ctx
            .emit_forward_jump(&unsigned, |offset| Instruction::JmpNot {
                cond: condition,
                offset,
            });
        self.ctx.emit(Instruction::Bitwise {
            op: BitwiseOp::Shr,
            dst,
            a: aligned,
            b: excess,
        });
        self.ctx
            .emit_forward_jump(&done, |offset| Instruction::Jmp { offset });
        self.ctx.define_label(&unsigned);
        self.ctx.emit(Instruction::Bitwise {
            op: BitwiseOp::Ushr,
            dst,
            a: aligned,
            b: excess,
        });
        self.ctx.define_label(&done);
        for register in [aligned, excess, word, condition, limit, width] {
            self.ctx.free_temp(register);
        }
        dst
    }
}
