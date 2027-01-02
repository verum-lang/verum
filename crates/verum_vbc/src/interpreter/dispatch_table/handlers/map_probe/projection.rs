//! Prove the result of a consuming variant projection in the linked body.
//! The two scalar cases each determine one trace. Walk instruction boundaries
//! once, keeping their register origins separate at joins. A missing body,
//! unknown operation or unreachable target leaves dispatch to the VM.

use crate::instruction::{Instruction as I, Reg};
use crate::module::{FunctionDescriptor, VbcModule};
use crate::types::{TypeId, TypeParamId, TypeRef};
use verum_common::well_known_types::{maybe_none_tag, maybe_success_tag};

// These are admission limits, not restrictions on valid VBC.
const REGISTERS: usize = 64;
const BODY_BYTES: u32 = 1024;
const ELEMENT: TypeRef = TypeRef::Generic(TypeParamId(0));

#[derive(Clone, Copy, PartialEq, Eq)]
enum Origin {
    Unknown,
    Payload,
    Default,
    Unit,
    Test(bool),
}

struct Path {
    pc: Option<usize>,
    regs: [Origin; REGISTERS],
    some: bool,
    owner_live: bool,
    payload_live: bool,
    default_live: bool,
    protected: bool,
}

impl Path {
    fn new(some: bool, has_default: bool) -> Self {
        let mut regs = [Origin::Unknown; REGISTERS];
        if has_default {
            regs[1] = Origin::Default;
        }
        Self {
            pc: Some(0),
            regs,
            some,
            owner_live: true,
            payload_live: some,
            default_live: has_default,
            protected: false,
        }
    }

    fn step(&mut self, f: &FunctionDescriptor, op: &I, at: usize, next: usize) -> Option<()> {
        let read = |reg: Reg| {
            self.regs
                .get(usize::from(reg.0))
                .copied()
                .filter(|v| *v != Origin::Unknown)
        };
        let jump = |offset: i32| next.checked_add(usize::try_from(offset).ok()?);
        let mut dest = None;
        self.pc = Some(next);
        match *op {
            I::Nop => {}
            // Nothing admitted in the protected region can throw for
            // the checked scalar operands accepted by the consumer.
            I::TryBegin { .. } if at == 0 => self.protected = true,
            I::TryEnd if self.protected => self.protected = false,
            I::IsVar {
                dst,
                value: Reg(0),
                tag,
            } if self.owner_live => {
                let active = if self.some {
                    maybe_success_tag()
                } else {
                    maybe_none_tag()
                };
                dest = Some((dst, Origin::Test(tag == active)));
            }
            I::Jmp { offset } => self.pc = Some(jump(offset)?),
            I::JmpIf { cond, offset } | I::JmpNot { cond, offset } => {
                let Origin::Test(value) = read(cond)? else {
                    return None;
                };
                if value == matches!(op, I::JmpIf { .. }) {
                    self.pc = Some(jump(offset)?);
                }
            }
            I::GetVariantData {
                dst,
                variant: Reg(0),
                field: 0,
            } if self.payload_live && self.owner_live => {
                dest = Some((dst, Origin::Payload));
            }
            I::SetVariantData {
                variant: Reg(0),
                field: 0,
                value,
            } if self.owner_live && self.payload_live && read(value)? == Origin::Unit => {
                self.payload_live = false;
            }
            I::LoadUnit { dst } => dest = Some((dst, Origin::Unit)),
            I::Mov { dst, src } => dest = Some((dst, read(src)?)),
            I::CloneTyped {
                dst,
                src,
                ref type_ref,
            } if *type_ref == ELEMENT => {
                let source = read(src)?;
                if !matches!(source, Origin::Payload | Origin::Default) {
                    return None;
                }
                dest = Some((dst, source));
            }
            I::DropTyped {
                src: Reg(1),
                ref type_ref,
            } if self.default_live && *type_ref == ELEMENT => {
                self.default_live = false;
                self.regs[1] = Origin::Unknown;
            }
            I::DropTyped {
                src: Reg(0),
                ref type_ref,
            } if self.owner_live && *type_ref == f.params[0].type_ref => {
                self.owner_live = false;
            }
            I::Ret { value } if !self.owner_live && !self.default_live && !self.protected => {
                let expected = if self.some {
                    Origin::Payload
                } else {
                    Origin::Default
                };
                if read(value)? != expected {
                    return None;
                }
                self.pc = None;
            }
            _ => return None,
        }
        if let Some((reg, origin)) = dest {
            if usize::from(reg.0) < f.params.len() || reg.0 >= f.register_count {
                return None;
            }
            self.regs[usize::from(reg.0)] = origin;
        }
        Some(())
    }
}

/// Called only on a classification miss. The runtime still checks the
/// instantiation, exclusive owner and active tag on every invocation.
/// A missing payload in unwrap() always enters the ordinary method body.
pub(super) fn proves_projection(
    module: &VbcModule,
    f: &FunctionDescriptor,
    owner: TypeId,
    has_default: bool,
) -> bool {
    if !(1..=BODY_BYTES).contains(&f.bytecode_length)
        || f.params.len() != 1 + usize::from(has_default)
        || !(f.params.len()..=REGISTERS).contains(&usize::from(f.register_count))
        || !f.contexts.is_empty()
        || f.is_generator
        || f.return_type != ELEMENT
        || (has_default && f.params[1].type_ref != ELEMENT)
        || !matches!(&f.params[0].type_ref, TypeRef::Instantiated {base, args} if *base == owner && args.as_slice() == [ELEMENT])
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
    let mut cases = [Path::new(true, has_default), Path::new(false, true)];
    let cases = &mut cases[..f.params.len()];
    let mut next = 0;
    while next < body.len() {
        let at = next;
        let Ok(op) = crate::bytecode::decode_instruction(body, &mut next) else {
            return false;
        };
        for case in cases.iter_mut() {
            if let Some(pc) = case.pc {
                if pc < at || (pc == at && case.step(f, &op, at, next).is_none()) {
                    return false;
                }
            }
        }
        if cases.iter().all(|path| path.pc.is_none()) {
            return true;
        }
    }
    false
}
