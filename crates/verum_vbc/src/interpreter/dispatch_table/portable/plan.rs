//! Bind one verified loop to portable operations. No bytecode decoding, guest
//! pointers or verifier dataflow tables are retained in the executable plan.
use super::blocks::Blocks;
use crate::{
    copy_plan::{self, CopyNode},
    drop_plan,
    instruction::{
        BinaryFloatOp, BinaryIntOp, CompareOp, Instruction as I, MathSubOpcode, Opcode, Reg,
        UnaryFloatOp, UnaryIntOp,
    },
    jit::verify::{
        MAX_JIT_REGISTERS, MAX_JIT_VIEWS, ScalarSlotKind as K, VerifiedArrayViewParam,
        VerifiedInstruction, VerifiedOsrLoop, ViewKind, decode_pure_unary_math_f64,
        rep_to_slot_kind,
    },
    module::{ConstId, Constant, FunctionId, VbcModule},
    types::{TypeId, TypeRef},
    value::{MAX_SMALL_INT, MIN_SMALL_INT, Value},
};
use verum_common::{List, Maybe};

#[derive(Debug)]
pub(super) struct Plan {
    pub(super) function: FunctionId,
    pub(super) registers: u16,
    pub(super) entry_pc: u32,
    pub(super) blocks: Blocks,
    pub(super) steps: Box<[Op]>,
    // Indexed only when resuming the ordinary dispatcher. A store or a
    // branch never has to load a bytecode PC to advance the live cursor.
    pub(super) resume: Box<[u32]>,
    pub(super) literals: Box<[Literal]>,
    pub(super) views: List<VerifiedArrayViewParam>,
    pub(super) live: List<(u16, K)>,
}

/// Keep the full value and optional module index off the arithmetic path.
#[derive(Debug, Clone, Copy)]
pub(super) struct Literal {
    pub(super) value: Value,
    pub(super) const_id: Maybe<u32>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(transparent)]
pub(super) struct Scalar(u8);

impl Scalar {
    #[inline]
    pub(super) fn id(self) -> TypeId {
        TypeId(u32::from(self.0))
    }
}

#[inline]
pub(super) fn fits(word: Value, ty: TypeId) -> bool {
    match ty {
        TypeId::INT => word.is_inline_int(),
        TypeId::FLOAT => word.is_float(),
        TypeId::BOOL => word.is_bool(),
        TypeId::UNIT => word.is_unit(),
        _ => false,
    }
}

/// A scalar operand, checked once against the frame and pinned owners.
/// The representation makes a window index valid without narrowing at use.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Slot(pub(super) u8);

impl Slot {
    pub(super) fn reg(self) -> Reg {
        Reg(u16::from(self.0))
    }
}

#[derive(Debug, Clone, Copy)]
#[repr(u8)]
pub(super) enum Op {
    /// A dispatcher continuation at an unpaid PC, including an interior return.
    Exit,
    Nop,
    Mov {
        dst: Slot,
        src: Slot,
    },
    Load {
        dst: Slot,
        literal: u16,
    },
    BinaryI {
        op: Opcode,
        dst: Slot,
        a: Slot,
        b: Slot,
    },
    BinaryF {
        op: Opcode,
        dst: Slot,
        a: Slot,
        b: Slot,
    },
    UnaryI {
        op: Opcode,
        dst: Slot,
        src: Slot,
    },
    AbsF {
        dst: Slot,
        src: Slot,
    },
    CmpF {
        op: CompareOp,
        dst: Slot,
        a: Slot,
        b: Slot,
    },
    SqrtF64 {
        dst: Slot,
        src: Slot,
    },
    CmpI {
        op: Opcode,
        dst: Slot,
        a: Slot,
        b: Slot,
    },
    Jump {
        target: u16,
    },
    Branch {
        when: bool,
        cond: Slot,
        target: u16,
    },
    JmpCmp {
        op: Opcode,
        a: Slot,
        b: Slot,
        target: u16,
    },
    // A projection carries the actual field word to every resumable exit.
    // Its backing loan lives only for this execution of the region.
    Project {
        view: u8,
        dst: Slot,
        obj: Reg,
    },
    ReadProjected {
        view: u8,
        dst: Slot,
        arr: Slot,
        idx: Slot,
    },
    GetE {
        view: u8,
        dst: Slot,
        arr: Reg,
        idx: Slot,
    },
    SetE {
        view: u8,
        arr: Reg,
        idx: Slot,
        value: Slot,
    },
    CloneTyped {
        ty: Scalar,
        dst: Slot,
        src: Slot,
    },
    DropTyped {
        ty: Scalar,
        src: Slot,
    },
}

impl Plan {
    /// Consume only the verifier's result for this image. The cache owner
    /// invalidates it with the image, even when bytecode digests coincide.
    pub(super) fn lower(module: &VbcModule, input: &VerifiedOsrLoop) -> Maybe<Self> {
        let region = &input.region;
        let function = region.func_id;
        let f = module.get_function(function)?;
        let registers = region.register_count;
        let code = &region.instructions;
        let body = code.len().checked_sub(input.exit_pcs.len())?;
        if f.id != function
            || f.register_count != registers
            || !(1..=MAX_JIT_REGISTERS).contains(&registers)
            || f.bytecode_length as usize != region.bytecode_len
            || module.typed_facts.get(function)?.bytecode_digest != region.bytecode_digest
            || !region.has_backedge
            || region.has_calls
            || body == 0
            || u16::try_from(code.len()).is_err()
            || input.exit_pcs.is_empty()
            || code.first()?.pc != input.entry_pc
            || region.view_params.len() > MAX_JIT_VIEWS
        {
            return None;
        }
        let mut pinned = [false; MAX_JIT_REGISTERS as usize];
        let views = region.view_params.as_slice();
        let mut records = false;
        for (i, view) in views.iter().enumerate() {
            if usize::from(view.view_idx) != i || view.param_idx >= registers {
                return None;
            }
            // Child projections share their parent's parameter. Only roots
            // occupy a fixed frame register. A projected result is versioned.
            match view.kind {
                ViewKind::DynamicArray { .. } => {}
                ViewKind::Record { .. } => records = true,
                ViewKind::RecordFieldArray {
                    owner_view_idx,
                    field_idx,
                    ..
                } => {
                    let parent = views.get(..i)?.get(usize::from(owner_view_idx))?;
                    if parent.param_idx != view.param_idx
                        || !matches!(parent.kind, ViewKind::Record { field_count, .. } if field_idx < field_count)
                    {
                        return None;
                    }
                    continue;
                }
                _ => return None,
            }
            if std::mem::replace(&mut pinned[usize::from(view.param_idx)], true) {
                return None;
            }
        }
        if records && views.iter().any(|v| v.writable) {
            return None;
        }
        if input
            .live_in_scalars
            .iter()
            .any(|&(r, kind)| r >= registers || pinned[usize::from(r)] || !kind.is_live_value())
        {
            return None;
        }
        let slot = |reg: Reg| {
            if reg.0 >= registers || pinned[usize::from(reg.0)] {
                return None;
            }
            Some(Slot(u8::try_from(reg.0).ok()?))
        };
        let mut steps = List::with_capacity(code.len());
        let mut resume = List::with_capacity(code.len());
        let mut literals = List::new();
        for (i, item) in code.iter().enumerate() {
            let pc = item.pc;
            let next_pc = item.next_pc;
            // No operation metadata can accompany a dispatcher continuation.
            // Both interior and synthetic exits name one original PC.
            if item.deopt_to_tier0
                && (pc >= f.bytecode_length
                    || region.pc_to_index.get(&pc).copied()? != i
                    || item.branch_target.is_some()
                    || item.const_bits.is_some()
                    || item.native_callee.is_some()
                    || item.call_view_map.is_some()
                    || item.resolved_field_kind.is_some())
            {
                return None;
            }
            let op = if i < body && item.deopt_to_tier0 {
                // Only the original Ret can terminate an interior path. Validate
                // the wire operand and its exact interval before allowing the
                // following instruction to be non-contiguous in this plan.
                let I::Ret { value } = item.instr else {
                    return None;
                };
                slot(value)?;
                let kind = rep_to_slot_kind(module.typed_facts.get(function)?.return_rep);
                let start = f.bytecode_offset as usize;
                let bytes = module
                    .bytecode
                    .get(start.checked_add(pc as usize)?..start.checked_add(next_pc as usize)?)?;
                let mut cursor = 1;
                if !kind.is_live_value()
                    || item.in_slot_kinds.get(usize::from(value.0))? != &kind
                    || next_pc > f.bytecode_length
                    || next_pc > code.get(i + 1)?.pc
                    || bytes.first().copied()? != Opcode::Ret.to_byte()
                    || crate::encoding::decode_reg(bytes, &mut cursor).ok()? != value
                    || cursor != bytes.len()
                    || cursor != 1 + crate::encoding::reg_size(value)
                {
                    return None;
                }
                Op::Exit
            } else if i < body {
                if next_pc <= pc
                    || (!matches!(item.instr, I::Jmp { .. }) && code.get(i + 1)?.pc != next_pc)
                {
                    return None;
                }
                Op::lower(module, input, item, &mut literals, slot)?
            } else {
                if !item.deopt_to_tier0
                    || !matches!(item.instr, I::Nop)
                    || pc != next_pc
                    || input.exit_pcs[i - body] != pc
                {
                    return None;
                }
                Op::Exit
            };
            steps.push(op);
            resume.push(pc);
        }
        Some(Self {
            function,
            registers,
            entry_pc: input.entry_pc,
            blocks: Blocks::lower(
                steps.as_slice(),
                literals.as_slice(),
                region.view_params.as_slice(),
            )?,
            steps: steps.into_boxed_slice(),
            resume: resume.into_boxed_slice(),
            literals: literals.into_boxed_slice(),
            live: input.live_in_scalars.clone(),
            views: region.view_params.clone(),
        })
    }
}

impl Op {
    // Native OSR treats a trivial Drop as a no-op. Tier 0 retires the slot,
    // so the same destination checks must cover that write as well.
    pub(super) fn destination(self) -> Maybe<Reg> {
        match self {
            Self::Mov { dst, .. }
            | Self::Load { dst, .. }
            | Self::BinaryI { dst, .. }
            | Self::BinaryF { dst, .. }
            | Self::UnaryI { dst, .. }
            | Self::AbsF { dst, .. }
            | Self::CmpF { dst, .. }
            | Self::SqrtF64 { dst, .. }
            | Self::CmpI { dst, .. }
            | Self::Project { dst, .. }
            | Self::ReadProjected { dst, .. }
            | Self::GetE { dst, .. }
            | Self::CloneTyped { dst, .. }
            | Self::DropTyped { src: dst, .. } => Some(dst.reg()),
            Self::Nop
            | Self::Exit
            | Self::Branch { .. }
            | Self::Jump { .. }
            | Self::JmpCmp { .. }
            | Self::SetE { .. } => None,
        }
    }

    // Validate the verifier's per-instruction fact against the exact view
    // table entry, not just the scalar element type of the result.
    fn projection(views: &[VerifiedArrayViewParam], kind: K) -> Maybe<(u8, u8, u16)> {
        let K::ArrayView {
            view_idx,
            param_idx,
            source_field: Some((root, field)),
            elem,
            writable: false,
        } = kind
        else {
            return None;
        };
        let child = views.get(usize::from(view_idx))?;
        if child.param_idx == param_idx
            && matches!(child.kind,
            ViewKind::RecordFieldArray { owner_view_idx, field_idx, elem: item, .. }
            if owner_view_idx == root && field_idx == field && item == elem)
        {
            Some((view_idx, root, field))
        } else {
            None
        }
    }

    fn lower(
        module: &VbcModule,
        input: &VerifiedOsrLoop,
        item: &VerifiedInstruction,
        literals: &mut List<Literal>,
        slot: impl Fn(Reg) -> Maybe<Slot>,
    ) -> Maybe<Self> {
        let kind = |r: Reg| item.in_slot_kinds.get(usize::from(r.0)).copied();
        let target = |offset: i32| {
            let (index, pc, _) = item.branch_target?;
            let target = u16::try_from(index).ok()?;
            (input.region.instructions.get(index)?.pc == pc
                && i64::from(pc) == i64::from(item.next_pc) + i64::from(offset))
            .then_some(target)
        };
        let mut load = |dst, value, const_id| {
            let literal = u16::try_from(literals.len()).ok()?;
            literals.push(Literal { value, const_id });
            Some(Self::Load {
                dst: slot(dst)?,
                literal,
            })
        };
        let view = |r: Reg, store: bool| {
            let K::ArrayView {
                view_idx,
                param_idx,
                source_field: None,
                elem,
                writable,
            } = kind(r)?
            else {
                return None;
            };
            let p = input.region.view_params.get(usize::from(view_idx))?;
            (param_idx == r.0
                && p.param_idx == r.0
                && p.writable == writable
                && (!store || writable)
                && p.kind == ViewKind::DynamicArray { elem })
            .then_some(view_idx)
        };
        Some(match item.instr {
            I::Nop => Self::Nop,
            I::Mov { dst, src } if kind(src)?.is_live_value() => Self::Mov {
                dst: slot(dst)?,
                src: slot(src)?,
            },
            I::LoadI { dst, value } => load(dst, immediate(value)?, None)?,
            I::LoadSmallI { dst, value } => load(dst, Value::from_i64(value.into()), None)?,
            I::LoadF { dst, value } => load(dst, Value::try_from_f64_bits(value.to_bits())?, None)?,
            I::LoadUnit { dst } => load(dst, Value::unit(), None)?,
            I::LoadTrue { dst } => load(dst, Value::from_bool(true), None)?,
            I::LoadFalse { dst } => load(dst, Value::from_bool(false), None)?,
            I::LoadK { dst, const_id } => {
                let bits = item.const_bits?;
                let value = match module.get_constant(ConstId(const_id))? {
                    Constant::Int(n) if *n == bits => immediate(bits)?,
                    Constant::Float(x) if x.to_bits() == bits as u64 => {
                        Value::try_from_f64_bits(bits as u64)?
                    }
                    _ => return None,
                };
                load(dst, value, Some(const_id))?
            }
            I::BinaryI { op, dst, a, b } => {
                let op = match op {
                    BinaryIntOp::Add => Opcode::AddI,
                    BinaryIntOp::Sub => Opcode::SubI,
                    BinaryIntOp::Mul => Opcode::MulI,
                    _ => return None,
                };
                Self::BinaryI {
                    op,
                    dst: slot(dst)?,
                    a: slot(a)?,
                    b: slot(b)?,
                }
            }
            I::BinaryF { op, dst, a, b } => {
                let op = match op {
                    BinaryFloatOp::Add => Opcode::AddF,
                    BinaryFloatOp::Sub => Opcode::SubF,
                    BinaryFloatOp::Mul => Opcode::MulF,
                    _ => return None,
                };
                Self::BinaryF {
                    op,
                    dst: slot(dst)?,
                    a: slot(a)?,
                    b: slot(b)?,
                }
            }
            I::UnaryF {
                op: UnaryFloatOp::Abs,
                dst,
                src,
            } if kind(src)? == K::Float => Self::AbsF {
                dst: slot(dst)?,
                src: slot(src)?,
            },
            I::CmpF { op, dst, a, b } if kind(a)? == K::Float && kind(b)? == K::Float => {
                Self::CmpF {
                    op,
                    dst: slot(dst)?,
                    a: slot(a)?,
                    b: slot(b)?,
                }
            }
            I::MathExtended {
                sub_op,
                ref operands,
            } => {
                let (MathSubOpcode::SqrtF64, dst, src) =
                    decode_pure_unary_math_f64(sub_op, operands)?
                else {
                    return None;
                };
                // Exactly two canonical registers and a one-byte payload length.
                // The bytecode verifier already checked the enclosing graph.
                if operands.len() != crate::encoding::reg_size(dst) + crate::encoding::reg_size(src)
                    || item.next_pc.checked_sub(item.pc)? != 3 + operands.len() as u32
                    || kind(src)? != K::Float
                {
                    return None;
                }
                Self::SqrtF64 {
                    dst: slot(dst)?,
                    src: slot(src)?,
                }
            }
            I::UnaryI { op, dst, src } => {
                let op = match op {
                    UnaryIntOp::Inc => Opcode::Inc,
                    UnaryIntOp::Dec => Opcode::Dec,
                    _ => return None,
                };
                Self::UnaryI {
                    op,
                    dst: slot(dst)?,
                    src: slot(src)?,
                }
            }
            I::CmpI { op, dst, a, b } => Self::CmpI {
                op: comparison(op),
                dst: slot(dst)?,
                a: slot(a)?,
                b: slot(b)?,
            },
            I::Jmp { offset } => Self::Jump {
                target: target(offset)?,
            },
            I::JmpIf { cond, offset } | I::JmpNot { cond, offset } => Self::Branch {
                cond: slot(cond)?,
                when: matches!(item.instr, I::JmpIf { .. }),
                target: target(offset)?,
            },
            I::JmpCmp { op, a, b, offset } => Self::JmpCmp {
                op: comparison(op),
                a: slot(a)?,
                b: slot(b)?,
                target: target(offset)?,
            },
            I::GetF {
                dst,
                obj,
                field_idx,
            } => {
                let views = input.region.view_params.as_slice();
                let (view, root, field) = Self::projection(views, item.resolved_field_kind?)?;
                let parent = views.get(usize::from(root))?;
                let ViewKind::Record {
                    type_id,
                    field_count,
                } = parent.kind
                else {
                    return None;
                };
                let expected = K::RecordView {
                    view_idx: root,
                    param_idx: obj.0,
                    type_id,
                    field_count,
                    writable: false,
                };
                if parent.param_idx != obj.0
                    || field_idx != u32::from(field)
                    || kind(obj)? != expected
                {
                    return None;
                }
                Self::Project {
                    dst: slot(dst)?,
                    obj,
                    view,
                }
            }
            I::GetE { dst, arr, idx }
                if matches!(
                    kind(arr)?,
                    K::ArrayView {
                        source_field: Some(_),
                        ..
                    }
                ) =>
            {
                let (view, _, _) =
                    Self::projection(input.region.view_params.as_slice(), kind(arr)?)?;
                Self::ReadProjected {
                    dst: slot(dst)?,
                    arr: slot(arr)?,
                    idx: slot(idx)?,
                    view,
                }
            }
            I::GetE { dst, arr, idx } => Self::GetE {
                dst: slot(dst)?,
                arr,
                idx: slot(idx)?,
                view: view(arr, false)?,
            },
            I::SetE { arr, idx, value } => Self::SetE {
                arr,
                idx: slot(idx)?,
                value: slot(value)?,
                view: view(arr, true)?,
            },
            I::CloneTyped {
                dst,
                src,
                ref type_ref,
            } if matches!(copy_plan::direct_node(type_ref), Some(CopyNode::Identity)) => {
                Self::CloneTyped {
                    dst: slot(dst)?,
                    src: slot(src)?,
                    ty: scalar_type(type_ref)?,
                }
            }
            I::DropTyped { src, ref type_ref } if drop_plan::has_trivial_cleanup(type_ref) => {
                Self::DropTyped {
                    src: slot(src)?,
                    ty: scalar_type(type_ref)?,
                }
            }
            _ => return None,
        })
    }
}

fn comparison(op: CompareOp) -> Opcode {
    match op {
        CompareOp::Eq => Opcode::EqI,
        CompareOp::Ne => Opcode::NeI,
        CompareOp::Lt => Opcode::LtI,
        CompareOp::Le => Opcode::LeI,
        CompareOp::Gt => Opcode::GtI,
        CompareOp::Ge => Opcode::GeI,
    }
}

fn scalar_type(ty: &TypeRef) -> Maybe<Scalar> {
    match *ty {
        TypeRef::Concrete(id @ (TypeId::UNIT | TypeId::BOOL | TypeId::INT | TypeId::FLOAT)) => {
            Some(Scalar(u8::try_from(id.0).ok()?))
        }
        _ => None,
    }
}

// A cached plan may outlive the boxed-integer table of a particular VM.
fn immediate(n: i64) -> Maybe<Value> {
    (MIN_SMALL_INT..=MAX_SMALL_INT)
        .contains(&n)
        .then(|| Value::from_i64(n))
}

#[cfg(test)]
#[path = "../../../../tests/interpreter/portable_plan.rs"]
pub(super) mod tests;

#[cfg(test)]
#[path = "../../../../tests/interpreter/portable_record_loop.rs"]
pub(super) mod record_tests;
