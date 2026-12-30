//! Lower the closed scalar tail of an already proved descriptor graph.
//! View copies name the original issue, even after its Text slot is
//! overwritten. The ordinary Ret and every branch keep their wire PCs.

use super::{Body, Fact, I, List, MAX_SLOTS, Maybe, Reg, Row, Transfer, WIDTH};
use crate::{
    bytecode::decode_instruction,
    instruction::{BinaryIntOp, CompareOp},
    value::{MAX_SMALL_INT, MIN_SMALL_INT, Value},
};

pub(in crate::interpreter) const SLOT_COUNT: usize = WIDTH;
pub(in crate::interpreter) type Registers = [Value; SLOT_COUNT];

#[derive(Clone, Copy)]
pub(in crate::interpreter) struct Range {
    pub owner: u8,
    pub start: Reg,
    pub len: Reg,
}

#[derive(Clone, Copy)]
pub(in crate::interpreter) enum Op {
    Borrow(Reg, Reg),
    Load(Reg, Value),
    Copy(Reg, Reg),
    Index(Reg, u8, Reg),
    Find(Reg, Range, Reg),
    Compare(Reg, Range, Range),
    Sub(Reg, Reg, Reg),
    Equal(Reg, Reg, Reg),
    Clear(Reg),
}

pub(in crate::interpreter) struct Program {
    pub first_operand: u32,
    pub ret: u32,
    pub ops: List<Op>,
    pub inputs: u64,
    pub writes: u64,
    pub drops: u64,
}

impl Program {
    pub(super) fn lower(body: &Body, ops: &[(Transfer, u16)], rows: &[Maybe<Row>]) -> Maybe<Self> {
        let start = ops
            .iter()
            .position(|(op, _)| matches!(op, Transfer::Bytes))?;
        // A backward edge may enter after a lexically later producer.
        // The whole set of live loans must start within this program.
        if rows[start].as_ref()?.iter().any(|fact| fact.owned()) {
            return None;
        }
        let mut program = Self {
            first_operand: u32::try_from(body.steps[start].pc + 1).ok()?,
            ret: 0,
            ops: List::new(),
            inputs: 0,
            writes: 0,
            drops: 0,
        };
        let mut sites = [0u16; MAX_SLOTS];
        let mut issued = 0;
        let mut span = false;
        for index in start..ops.len() {
            let (transfer, end) = ops[index];
            let row = rows[index].as_ref()?;
            let step = &body.steps[index];
            let src = |i: usize| step.reads[i];
            let fact = |i| Some(row[src(i)?.0 as usize]);
            let owner = |i| {
                let Fact::View(pc) = fact(i)? else {
                    return None;
                };
                sites[..issued]
                    .iter()
                    .position(|&site| site == pc)
                    .map(|n| n as u8)
            };
            let range = |i: usize| {
                Some(Range {
                    owner: owner(i)?,
                    start: src(i + 1)?,
                    len: src(i + 2)?,
                })
            };
            for r in step.reads.iter().flatten() {
                program.inputs |= (1u64 << r.0) & !program.writes;
            }
            let dst = step.writes;
            if let Some(r) = dst {
                program.writes |= 1u64 << r.0;
            }
            let op = match transfer {
                Transfer::Bytes => {
                    *sites.get_mut(issued)? = end;
                    issued += 1;
                    // All descriptor destinations are cleared at the proved
                    // exit. No Value with a fabricated pointer ever exists.
                    Op::Borrow(dst?, src(0)?)
                }
                Transfer::Copy if matches!(fact(0)?, Fact::View(_)) => {
                    owner(0)?;
                    Op::Clear(dst?)
                }
                Transfer::Copy => Op::Copy(dst?, src(0)?),
                Transfer::Index => Op::Index(dst?, owner(0)?, src(1)?),
                Transfer::ByteSpan(4) => {
                    span = true;
                    Op::Find(dst?, range(0)?, src(3)?)
                }
                Transfer::ByteSpan(6) => {
                    span = true;
                    Op::Compare(dst?, range(0)?, range(3)?)
                }
                Transfer::DropView | Transfer::DropInt => {
                    let r = src(0)?;
                    let bit = 1u64 << r.0;
                    if program.drops & bit != 0 {
                        return None;
                    }
                    program.drops |= bit;
                    program.writes |= bit;
                    Op::Clear(r)
                }
                Transfer::Constant(_) | Transfer::Arithmetic | Transfer::Comparison => {
                    let mut pc = step.pc;
                    match decode_instruction(body.wire, &mut pc).ok()? {
                        I::LoadI { dst, value }
                            if (MIN_SMALL_INT..=MAX_SMALL_INT).contains(&i64::from(value)) =>
                        {
                            Op::Load(dst, Value::from_i64(i64::from(value)))
                        }
                        I::BinaryI {
                            op: BinaryIntOp::Sub,
                            dst,
                            a,
                            b,
                        } => Op::Sub(dst, a, b),
                        I::CmpI {
                            op: CompareOp::Eq,
                            dst,
                            a,
                            b,
                        } => Op::Equal(dst, a, b),
                        _ => return None,
                    }
                }
                Transfer::Return if span && matches!(fact(0)?, Fact::Int | Fact::Bool) => {
                    program.ret = u32::try_from(step.pc).ok()?;
                    return Some(program);
                }
                _ => return None,
            };
            program.ops.push(op);
        }
        None
    }
}
