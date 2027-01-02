//! Check the selected lookup's normal return for the Text/scalar witnesses.
//! For each hash class and probe outcome follow a separate forward trace,
//! retaining provenance through register reuse and control-flow joins.
//! A hit must return the word from the tested bucket in a fresh Some. A
//! miss must return None. This does not attest the hash method's own body.

use super::{
    CANONICAL_SLOT_HASH_OFF, CANONICAL_SLOT_KEY_OFF, CANONICAL_SLOT_SIZE, CANONICAL_SLOT_VALUE_OFF,
    decode_map_probe_key, decode_map_slot_value,
};
use crate::instruction::{
    BitwiseOp, CompareOp, Instruction as I, MemSubOpcode, Reg, TextSubOpcode, UnaryIntOp,
};
use crate::module::{ConstId, Constant, FunctionDescriptor, VbcModule};
use crate::types::{TypeId, TypeRef};
use verum_common::well_known_types::{maybe_none_tag, maybe_success_tag};

const REGISTERS: usize = 64;
const BODY_BYTES: u32 = 1024;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Origin {
    Unknown,
    KeyRef,
    Entries,
    Capacity,
    Hash,
    Mask,
    PositiveHash,
    Zero,
    One,
    MinusOne,
    Bucket,
    Test(bool),
    Word,
    Building,
    Found,
    Absent,
}

impl Origin {
    fn integer(n: i64) -> Option<Self> {
        Some(match n {
            -1 => Self::MinusOne,
            0 => Self::Zero,
            1 => Self::One,
            i64::MAX => Self::Mask,
            _ => return None,
        })
    }

    // The hit class includes zero, so, for example, testing that a
    // bucket is nonzero requires a split we don't currently perform.
    fn range(self) -> Option<(i64, i64)> {
        Some(match self {
            Self::Zero => (0, 0),
            Self::One => (1, 1),
            Self::MinusOne => (-1, -1),
            Self::Bucket => (0, i64::MAX),
            Self::PositiveHash => (1, i64::MAX),
            _ => return None,
        })
    }

    fn compare(self, op: CompareOp, rhs: Self) -> Option<bool> {
        let (lo, hi) = self.range()?;
        let (min, max) = rhs.range()?;
        match op {
            CompareOp::Eq | CompareOp::Ne if hi < min || max < lo => Some(op == CompareOp::Ne),
            CompareOp::Eq | CompareOp::Ne if lo == hi && min == max => Some(op == CompareOp::Eq),
            CompareOp::Lt | CompareOp::Ge if hi < min || lo >= max => {
                Some((op == CompareOp::Lt) == (hi < min))
            }
            CompareOp::Gt | CompareOp::Le if lo > max || hi <= min => {
                Some((op == CompareOp::Gt) == (lo > max))
            }
            _ => None,
        }
    }
}

struct Lookup<'a> {
    module: &'a VbcModule,
    key: TypeRef,
    element: TypeRef,
    maybe: TypeId,
    registers: u16,
}

impl Lookup<'_> {
    fn trace(&self, ops: &[I], zero_hash: bool, hit: bool) -> Option<()> {
        use Origin::*;
        let mut regs = [Unknown; REGISTERS];
        let mut protected = false;
        let mut key_live = true;
        let mut created = false;
        let mut bound_key = false;
        let mut hashed = false;
        let mut probed = false;
        let mut loaded = false;
        let mut pc = 0;
        loop {
            let op = ops.get(pc)?;
            let at = pc;
            pc += 1;
            let forward = |offset: i32| {
                at.checked_add(usize::try_from(offset).ok()?)
                    .filter(|&n| n > at)
            };
            let read = |r: Reg| {
                regs.get(usize::from(r.0))
                    .copied()
                    .filter(|v| *v != Unknown)
            };
            let (dst, value) = match *op {
                I::Nop => continue,
                I::TryBegin { handler_offset } if at == 0 => {
                    // A handler that can intercept a failure and synthesize a
                    // different result is outside this normal-return proof.
                    let handler = ops.get(forward(handler_offset)?..)?;
                    if !matches!(handler, [I::DropTyped {src: Reg(1), type_ref}, I::RethrowException]
                        if *type_ref == self.key)
                    {
                        return None;
                    }
                    protected = true;
                    continue;
                }
                I::TryEnd if protected && !key_live => {
                    protected = false;
                    continue;
                }
                I::LocalStorage {
                    local: Reg(1),
                    ref type_ref,
                } if key_live && *type_ref == self.key => continue,
                I::Ref { dst, src: Reg(1) } if key_live => (dst, KeyRef),
                I::BindMethodReceiver { ref type_ref }
                    if !hashed && !bound_key && *type_ref == self.key =>
                {
                    bound_key = true;
                    continue;
                }
                I::CallM {
                    dst,
                    receiver: Reg(1),
                    method_id,
                    args,
                } if !hashed
                    && bound_key
                    && args.count == 0
                    && self.module.get_string(crate::StringId(method_id))?
                        == "dyn:core.base.protocols.Hash.hash_value" =>
                {
                    bound_key = false;
                    hashed = true;
                    (dst, Hash)
                }
                I::TextExtended {
                    sub_op,
                    ref operands,
                } if !hashed && !bound_key && sub_op == TextSubOpcode::FxHash as u8 => {
                    let [dst, key] =
                        crate::encoding::decode_text_binary(operands, "Text.FxHash").ok()?;
                    if read(key)? != KeyRef {
                        return None;
                    }
                    hashed = true;
                    (dst, Hash)
                }
                I::LoadK { dst, const_id } => {
                    let Constant::Int(n) = self.module.get_constant(ConstId(const_id))? else {
                        return None;
                    };
                    (dst, Origin::integer(*n)?)
                }
                I::LoadI { dst, value } => (dst, Origin::integer(value)?),
                I::LoadSmallI { dst, value } => (dst, Origin::integer(i64::from(value))?),
                I::Bitwise {
                    op: BitwiseOp::And,
                    dst,
                    a,
                    b,
                } if read(a)? == Hash && read(b)? == Mask => {
                    (dst, if zero_hash { Zero } else { PositiveHash })
                }
                I::UnaryI {
                    op: UnaryIntOp::Neg,
                    dst,
                    src,
                } if read(src)? == One => (dst, MinusOne),
                I::Mov { dst, src } if read(src)? != Building => (dst, read(src)?),
                I::CmpI { dst, op, a, b } => (dst, Test(read(a)?.compare(op, read(b)?)?)),
                I::Jmp { offset } => {
                    pc = forward(offset)?;
                    continue;
                }
                I::JmpIf { cond, offset } | I::JmpNot { cond, offset } => {
                    let Test(taken) = read(cond)? else {
                        return None;
                    };
                    if taken == matches!(op, I::JmpIf { .. }) {
                        pc = forward(offset)?;
                    }
                    continue;
                }
                I::JmpCmp { op, a, b, offset } => {
                    if read(a)?.compare(op, read(b)?)? {
                        pc = forward(offset)?;
                    }
                    continue;
                }
                I::GetF {
                    dst,
                    obj: Reg(0),
                    field_idx: 2,
                } => (dst, Entries),
                I::GetF {
                    dst,
                    obj: Reg(0),
                    field_idx: 1,
                } => (dst, Capacity),
                I::MemExtended {
                    sub_op,
                    ref operands,
                } if !probed && hashed && sub_op == MemSubOpcode::MapProbeKey as u8 => {
                    let (
                        [dst, entries, cap, start, hash, key],
                        CANONICAL_SLOT_SIZE,
                        CANONICAL_SLOT_HASH_OFF,
                        CANONICAL_SLOT_KEY_OFF,
                        ty,
                    ) = decode_map_probe_key(operands, 0, |_| {}).ok()?
                    else {
                        return None;
                    };
                    let target = if zero_hash { One } else { PositiveHash };
                    if ty != self.key
                        || read(entries)? != Entries
                        || read(cap)? != Capacity
                        || read(start)? != Zero
                        || read(hash)? != target
                        || read(key)? != KeyRef
                    {
                        return None;
                    }
                    // The direct caller supplies K=Text. Built-in Text equality
                    // cannot return the <= -2 user-defined Eq continuation.
                    probed = true;
                    (dst, if hit { Bucket } else { MinusOne })
                }
                I::MemExtended {
                    sub_op,
                    ref operands,
                } if !loaded && sub_op == MemSubOpcode::MapReadValue as u8 => {
                    let ([dst, entries, cap, index], CANONICAL_SLOT_SIZE, CANONICAL_SLOT_VALUE_OFF) =
                        decode_map_slot_value::<4>(operands, 0, "MapReadValue", |_| {}).ok()?
                    else {
                        return None;
                    };
                    if read(entries)? != Entries || read(cap)? != Capacity || read(index)? != Bucket
                    {
                        return None;
                    }
                    loaded = true;
                    (dst, Word)
                }
                I::CloneTyped {
                    dst,
                    src,
                    ref type_ref,
                } if *type_ref == self.element && read(src)? == Word => (dst, Word),
                I::MakeVariantTyped {
                    dst,
                    type_id,
                    tag,
                    field_count,
                } if probed && !created && type_id == self.maybe.0 => {
                    created = true;
                    if hit && tag == maybe_success_tag() && field_count == 1 {
                        (dst, Building)
                    } else if !hit && tag == maybe_none_tag() && field_count == 0 {
                        (dst, Absent)
                    } else {
                        return None;
                    }
                }
                I::SetVariantData {
                    variant,
                    field: 0,
                    value,
                } if read(variant)? == Building && read(value)? == Word => (variant, Found),
                I::DropTyped {
                    src: Reg(1),
                    ref type_ref,
                } if key_live && probed && *type_ref == self.key => {
                    key_live = false;
                    continue;
                }
                I::DropTyped {
                    src,
                    type_ref: TypeRef::Concrete(TypeId::INT),
                } if matches!(
                    read(src)?,
                    Zero | One | MinusOne | Bucket | Hash | Mask | PositiveHash
                ) =>
                {
                    (src, Unknown)
                }
                I::Ret { value } if !protected && !key_live && probed && loaded == hit => {
                    return (read(value)? == if hit { Found } else { Absent }).then_some(());
                }
                _ => return None,
            };
            if dst.0 < 2 || dst.0 >= self.registers {
                return None;
            }
            *regs.get_mut(usize::from(dst.0))? = value;
        }
    }
}

pub(super) fn proves_result(module: &VbcModule, f: &FunctionDescriptor, maybe: TypeId) -> bool {
    if !(1..=BODY_BYTES).contains(&f.bytecode_length)
        || !(2..=REGISTERS).contains(&usize::from(f.register_count))
        || f.params.len() != 2
        || f.type_params.len() != 2
        || !f.contexts.is_empty()
        || f.is_generator
        || f.closure_capture_count.unwrap_or(0) != 0
        || module.header.version_minor < crate::format::MAP_DIRECT_OPS_VERSION
    {
        return false;
    }
    let lookup = Lookup {
        module,
        maybe,
        registers: f.register_count,
        key: TypeRef::Generic(f.type_params[0].id),
        element: TypeRef::Generic(f.type_params[1].id),
    };
    let TypeRef::Reference { inner, .. } = &f.params[0].type_ref else {
        return false;
    };
    if !matches!(inner.as_ref(), TypeRef::Instantiated { base, args }
        if Some(*base) == f.parent_type && matches!(args.as_slice(), [k,v] if *k == lookup.key && *v == lookup.element))
        || lookup.key == lookup.element
        || f.params[1].type_ref != lookup.key
        || !matches!(&f.return_type,TypeRef::Instantiated{args,..} if args.as_slice() == std::slice::from_ref(&lookup.element))
    {
        return false;
    }
    let start = f.bytecode_offset as usize;
    let Some(end) = start.checked_add(f.bytecode_length as usize) else {
        return false;
    };
    let Some(body) = module.bytecode.get(start..end) else {
        return false;
    };
    let Ok(ops) = crate::bytecode::decode_relocatable(body) else {
        return false;
    };
    [false, true].into_iter().all(|zero| {
        [false, true]
            .into_iter()
            .all(|hit| lookup.trace(&ops, zero, hit).is_some())
    })
}
