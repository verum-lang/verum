//! A volatile access uses one native read or write at the declared scalar width.
use super::{CodegenError, CodegenResult, VbcCodegen};
use crate::encoding::encode_reg;
use crate::instruction::{
    ArithSubOpcode, CompareOp, Instruction, LayoutProperty, MemSubOpcode, MemoryOrdering, Reg,
};
use crate::intrinsics::registry::InlineSequenceId;
use crate::types::{CbgrTier, Mutability, TypeId, TypeRef};
use verum_common::List;

#[derive(Clone, Copy)]
pub(super) enum VolatileAccess {
    Read,
    Write,
    ReadAcquire,
    WriteRelease,
    RawRead,
    RawWrite,
    Copy,
    Set,
}

impl VolatileAccess {
    pub(super) fn from_registry(operation: InlineSequenceId) -> Option<Self> {
        Some(match operation {
            InlineSequenceId::VolatileLoad => Self::Read,
            InlineSequenceId::VolatileStore => Self::Write,
            InlineSequenceId::VolatileLoadAcquire => Self::ReadAcquire,
            InlineSequenceId::VolatileStoreRelease => Self::WriteRelease,
            InlineSequenceId::PtrReadVolatile => Self::RawRead,
            InlineSequenceId::PtrWriteVolatile => Self::RawWrite,
            InlineSequenceId::VolatileCopy => Self::Copy,
            InlineSequenceId::VolatileSet => Self::Set,
            _ => return None,
        })
    }

    pub(super) fn block(self) -> bool {
        matches!(self, Self::Copy | Self::Set)
    }

    pub(super) fn writes(self) -> bool {
        self.block() || matches!(self, Self::Write | Self::WriteRelease | Self::RawWrite)
    }
}

#[derive(Clone, Copy)]
enum Scalar {
    Integer(u8),
    Float32,
    Float64,
    Bool,
    Char,
}

impl Scalar {
    const PACKED: [(u8, Self); 6] = [
        (1, Self::Integer(1)),
        (2, Self::Integer(2)),
        (4, Self::Integer(4)),
        (8, Self::Integer(8)),
        (0x84, Self::Float32),
        (0x88, Self::Float64),
    ];
    const OTHER: [(TypeId, Self); 2] = [(TypeId::BOOL, Self::Bool), (TypeId::CHAR, Self::Char)];

    fn width(self) -> u8 {
        match self {
            Self::Integer(width) => width,
            Self::Float32 | Self::Char => 4,
            Self::Float64 => 8,
            Self::Bool => 1,
        }
    }
}

impl VbcCodegen {
    pub(super) fn emit_declared_volatile(
        &mut self,
        access: VolatileAccess,
        args: &[Reg],
        dst: Reg,
        declarations: &[Option<TypeRef>],
        template: bool,
    ) -> CodegenResult<()> {
        let pointer = declarations.first().cloned().flatten();
        let Some(TypeRef::Reference {
            inner,
            tier: CbgrTier::Tier2,
            mutability,
        }) = pointer
        else {
            return Err(CodegenError::unsupported_expr(
                "volatile access requires a declared raw pointee",
            ));
        };
        if access.writes()
            && !matches!(access, VolatileAccess::Copy)
            && mutability != Mutability::Mutable
        {
            return Err(CodegenError::unsupported_expr(
                "volatile write requires a mutable raw pointer",
            ));
        }
        if access.block() {
            let [_, second, count] = declarations else {
                return Err(CodegenError::unsupported_expr(
                    "volatile block operation requires declared operands",
                ));
            };
            let resolve = |ty: &TypeRef| {
                self.expand_declared_alias(ty.clone()).ok_or_else(|| {
                    CodegenError::unsupported_expr("unresolved volatile block operand")
                })
            };
            // Contextual operand selection also returns None for a known
            // declaration that contradicts its expected type.
            if count.as_ref().map(resolve).transpose()? != Some(TypeRef::Concrete(TypeId::U64)) {
                return Err(CodegenError::unsupported_expr(
                    "volatile block count must be USize",
                ));
            }
            let element = resolve(&inner)?;
            // Only the registered generic definition can dispatch on its
            // type argument. A use site must prove the concrete scalar now.
            if element.is_generic() && !(template && matches!(element, TypeRef::Generic(_))) {
                return Err(CodegenError::unsupported_expr(
                    "volatile block operation requires a concrete scalar at the call site",
                ));
            }
            let mismatch = || {
                CodegenError::unsupported_expr("volatile block element types must match")
            };
            let other = match (access, resolve(second.as_ref().ok_or_else(mismatch)?)?) {
                (
                    VolatileAccess::Copy,
                    TypeRef::Reference {
                        tier: CbgrTier::Tier2,
                        mutability: Mutability::Mutable,
                        inner,
                    },
                ) => resolve(&inner)?,
                (VolatileAccess::Set, value) => value,
                _ => {
                    return Err(CodegenError::unsupported_expr(
                        "volatile copy requires a mutable raw destination",
                    ));
                }
            };
            if element != other {
                return Err(mismatch());
            }
        }
        self.emit_volatile_access(access, args, dst, &inner)
    }

    fn emit_volatile_access(
        &mut self,
        access: VolatileAccess,
        args: &[Reg],
        dst: Reg,
        pointee: &TypeRef,
    ) -> CodegenResult<()> {
        let (address, value, block) = match (access, args) {
            (VolatileAccess::Copy, [src, dst, count]) => {
                (*dst, Some(*src), Some((MemSubOpcode::VolatileCopy, *count)))
            }
            (VolatileAccess::Set, [dst, value, count]) => (
                *dst,
                Some(*value),
                Some((MemSubOpcode::VolatileSet, *count)),
            ),
            (_, [address]) if !access.writes() => (*address, None, None),
            (_, [address, value]) if access.writes() && !access.block() => {
                (*address, Some(*value), None)
            }
            _ => return Err(CodegenError::internal("invalid volatile memory operands")),
        };
        if matches!(access, VolatileAccess::WriteRelease) {
            self.ctx.emit(Instruction::AtomicFence {
                ordering: MemoryOrdering::Release as u8,
            });
        }
        let pointee = self
            .expand_declared_alias(pointee.clone())
            .ok_or_else(|| CodegenError::unsupported_expr("unresolved volatile pointee"))?;
        if pointee.is_generic() {
            self.emit_generic_volatile(access, dst, address, value, &pointee, block)?;
        } else {
            let packed =
                crate::type_layout::query_with(&pointee, LayoutProperty::PackedArrayFormat, |id| {
                    self.type_by_id(id)
                });
            let scalar = Scalar::PACKED
                .iter()
                .find(|(format, _)| Some(u64::from(*format)) == packed)
                .map(|(_, scalar)| *scalar)
                .or_else(|| {
                    Scalar::OTHER
                        .iter()
                        .find(|(id, _)| pointee == TypeRef::Concrete(*id))
                        .map(|(_, scalar)| *scalar)
                });
            if let Some(scalar) = scalar {
                self.emit_volatile_scalar(dst, address, value, &pointee, scalar, block)?;
            } else {
                self.emit_volatile_non_scalar(access, dst, address, value, false)?;
            }
        }
        if matches!(access, VolatileAccess::ReadAcquire) {
            self.ctx.emit(Instruction::AtomicFence {
                ordering: MemoryOrdering::Acquire as u8,
            });
        }
        if access.writes() {
            self.ctx.emit(Instruction::LoadUnit { dst });
        }
        Ok(())
    }

    fn emit_generic_volatile(
        &mut self,
        access: VolatileAccess,
        dst: Reg,
        address: Reg,
        value: Option<Reg>,
        pointee: &TypeRef,
        block: Option<(MemSubOpcode, Reg)>,
    ) -> CodegenResult<()> {
        let format = self.ctx.alloc_temp();
        let candidate = self.ctx.alloc_temp();
        let matched = self.ctx.alloc_temp();
        let done = self.ctx.new_label("volatile_complete");
        self.ctx.emit(Instruction::TypeLayout {
            dst: format,
            type_ref: pointee.clone(),
            property: LayoutProperty::PackedArrayFormat,
        });
        for (code, scalar) in Scalar::PACKED {
            self.ctx.emit(Instruction::LoadI {
                dst: candidate,
                value: i64::from(code),
            });
            let next = self.ctx.new_label("volatile_next_format");
            self.ctx.emit(Instruction::CmpI {
                op: CompareOp::Eq,
                dst: matched,
                a: format,
                b: candidate,
            });
            self.ctx
                .emit_forward_jump(&next, |offset| Instruction::JmpNot {
                    cond: matched,
                    offset,
                });
            self.emit_volatile_scalar(dst, address, value, pointee, scalar, block)?;
            self.ctx
                .emit_forward_jump(&done, |offset| Instruction::Jmp { offset });
            self.ctx.define_label(&next);
        }
        // Bool and Char have distinct language carriers and no packed numeric format.
        self.ctx.emit(Instruction::TypeIdentity {
            dst: format,
            type_ref: pointee.clone(),
        });
        for (id, scalar) in Scalar::OTHER {
            let next = self.ctx.new_label("volatile_next_type");
            self.ctx.emit(Instruction::TypeIdentity {
                dst: candidate,
                type_ref: TypeRef::Concrete(id),
            });
            self.ctx.emit(Instruction::CmpI {
                op: CompareOp::Eq,
                dst: matched,
                a: format,
                b: candidate,
            });
            self.ctx
                .emit_forward_jump(&next, |offset| Instruction::JmpNot {
                    cond: matched,
                    offset,
                });
            self.emit_volatile_scalar(dst, address, value, pointee, scalar, block)?;
            self.ctx
                .emit_forward_jump(&done, |offset| Instruction::Jmp { offset });
            self.ctx.define_label(&next);
        }
        self.emit_volatile_non_scalar(access, dst, address, value, true)?;
        self.ctx.define_label(&done);
        for reg in [matched, candidate, format] {
            self.ctx.free_temp(reg);
        }
        Ok(())
    }

    fn emit_volatile_non_scalar(
        &mut self,
        access: VolatileAccess,
        dst: Reg,
        address: Reg,
        value: Option<Reg>,
        generic: bool,
    ) -> CodegenResult<()> {
        if matches!(access, VolatileAccess::RawRead | VolatileAccess::RawWrite) {
            // The raw ownership primitives also transfer a complete language Value slot.
            self.emit_volatile_memory(dst, address, value, 8);
            return Ok(());
        }
        let message = if access.block() {
            "volatile block operation requires native scalar elements without ownership"
        } else {
            "MMIO requires a register with a supported native scalar representation"
        };
        if !generic {
            return Err(CodegenError::unsupported_expr(message));
        }
        let message_id = self.intern_string(message);
        self.ctx.emit(Instruction::Panic { message_id });
        Ok(())
    }

    fn emit_volatile_scalar(
        &mut self,
        dst: Reg,
        address: Reg,
        value: Option<Reg>,
        pointee: &TypeRef,
        scalar: Scalar,
        block: Option<(MemSubOpcode, Reg)>,
    ) -> CodegenResult<()> {
        let width = scalar.width();
        if let Some(value) = value {
            let source = match scalar {
                // A copy transfers the native bits directly, including NaN payloads.
                _ if matches!(block, Some((MemSubOpcode::VolatileCopy, _))) => value,
                Scalar::Integer(_) => value,
                Scalar::Float32 | Scalar::Float64 => {
                    let op = if matches!(scalar, Scalar::Float32) {
                        ArithSubOpcode::F32ToBits
                    } else {
                        ArithSubOpcode::F64ToBits
                    };
                    self.emit_arith_extended_reg2(op, dst, value);
                    dst
                }
                Scalar::Bool => {
                    self.ctx.emit(Instruction::CvtBI { dst, src: value });
                    dst
                }
                Scalar::Char => {
                    self.ctx.emit(Instruction::CvtCI { dst, src: value });
                    dst
                }
            };
            if let Some((op, count)) = block {
                let (first, second) = if op == MemSubOpcode::VolatileCopy {
                    (source, address)
                } else {
                    (address, source)
                };
                let mut operands = List::with_capacity(7).into();
                for reg in [first, second, count] {
                    encode_reg(reg, &mut operands);
                }
                operands.push(width);
                self.ctx.emit(Instruction::MemExtended {
                    sub_op: op.to_byte(),
                    operands,
                });
            } else {
                self.emit_volatile_memory(dst, address, Some(source), width);
            }
            return Ok(());
        }
        self.emit_volatile_memory(dst, address, None, width);
        match scalar {
            Scalar::Float32 => self.emit_arith_extended_reg2(ArithSubOpcode::F32FromBits, dst, dst),
            Scalar::Float64 => self.emit_arith_extended_reg2(ArithSubOpcode::F64FromBits, dst, dst),
            Scalar::Char => self.ctx.emit(Instruction::CvtIC { dst, src: dst }),
            Scalar::Bool => {
                let zero = self.ctx.alloc_temp();
                self.ctx.emit(Instruction::LoadI {
                    dst: zero,
                    value: 0,
                });
                self.ctx.emit(Instruction::CmpI {
                    op: CompareOp::Ne,
                    dst,
                    a: dst,
                    b: zero,
                });
                self.ctx.free_temp(zero);
            }
            Scalar::Integer(width) if width < 8 => {
                let signed =
                    crate::type_layout::query_with(pointee, LayoutProperty::IsSigned, |id| {
                        self.type_by_id(id)
                    });
                if signed == Some(0) {
                    return Ok(());
                }
                let done = self.ctx.new_label("volatile_integer_loaded");
                if signed.is_none() {
                    let check = self.ctx.alloc_temp();
                    self.ctx.emit(Instruction::TypeLayout {
                        dst: check,
                        type_ref: pointee.clone(),
                        property: LayoutProperty::IsSigned,
                    });
                    self.ctx
                        .emit_forward_jump(&done, |offset| Instruction::JmpNot {
                            cond: check,
                            offset,
                        });
                    self.ctx.free_temp(check);
                }
                let extended = self.emit_truncate_to_width(dst, u32::from(width) * 8, true)?;
                self.ctx.emit(Instruction::Mov { dst, src: extended });
                self.ctx.free_temp(extended);
                self.ctx.define_label(&done);
            }
            Scalar::Integer(_) => {}
        }
        Ok(())
    }

    fn emit_volatile_memory(&mut self, dst: Reg, address: Reg, value: Option<Reg>, width: u8) {
        let (op, first, second) = match value {
            Some(source) => (MemSubOpcode::PtrWriteVolatile, address, source),
            None => (MemSubOpcode::PtrReadVolatile, dst, address),
        };
        let mut operands = List::with_capacity(5).into();
        encode_reg(first, &mut operands);
        encode_reg(second, &mut operands);
        operands.push(width);
        self.ctx.emit(Instruction::MemExtended {
            sub_op: op.to_byte(),
            operands,
        });
    }
}
