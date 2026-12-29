//! Forward-only comparisons and renames selecting an original Float argument.
//! Each leaf carries its own exact instruction count through the common Ret.
use super::{I, INPUTS, List, Maybe, Opcode, Reg, SLOTS, STEPS, Value, decode_instruction};
use crate::instruction::CompareOp;

enum Node {
    Test {
        op: CompareOp,
        a: u8,
        b: u8,
        arms: [u8; 2],
    },
    Return {
        argument: u8,
        steps: u8,
    },
}

pub(super) struct Tree(List<Node>);

#[derive(Clone, Copy)]
struct Path {
    pc: usize,
    slots: [Maybe<u8>; SLOTS],
    cost: u8,
}

impl Path {
    fn argument(&self, reg: Reg) -> Maybe<u8> {
        *self.slots.get(usize::from(reg.0))?
    }
}

pub(super) fn candidate(byte: u8) -> bool {
    matches!(
        Opcode::from_byte(byte),
        Some(Opcode::EqF | Opcode::NeF | Opcode::LtF | Opcode::LeF | Opcode::GtF | Opcode::GeF)
    )
}

impl Tree {
    pub(super) fn build(code: &[u8], inputs: u8, width: u16) -> Maybe<(Self, u32)> {
        // Prove all targets against one linear decode, including skipped
        // ranges. Only a single, final Ret may leave the private frame.
        let mut ops = List::new();
        let mut pc = 0;
        while pc < code.len() {
            let at = pc;
            let byte = code[pc];
            if ops.len() == STEPS
                || !(candidate(byte)
                    || matches!(
                        Opcode::from_byte(byte)?,
                        Opcode::Mov | Opcode::Jmp | Opcode::JmpIf | Opcode::JmpNot | Opcode::Ret
                    ))
            {
                return None;
            }
            let op = decode_instruction(code, &mut pc).ok()?;
            if matches!(op, I::Ret { .. }) != (pc == code.len()) {
                return None;
            }
            ops.push((at, pc, op));
        }
        let target = |end: usize, offset: i32| {
            let dest = end.checked_add(usize::try_from(offset).ok()?)?;
            ops.iter().position(|(at, ..)| *at == dest)
        };
        let mut path = Path {
            pc: 0,
            slots: [None; SLOTS],
            cost: 0,
        };
        for i in 0..inputs {
            path.slots[usize::from(i)] = Some(i);
        }
        // Expand only bounded paths. Multiple paths may reach the same
        // suffix with different register versions or branch costs.
        let mut work = List::new();
        let mut nodes = List::new();
        work.push(path);
        let mut budget = STEPS * 4;
        while nodes.len() < work.len() {
            let mut p = work[nodes.len()];
            loop {
                budget = budget.checked_sub(1)?;
                let &(_, end, ref op) = ops.get(p.pc)?;
                p.pc += 1;
                p.cost += 1;
                match *op {
                    I::Mov { dst, src } if dst.0 < width => {
                        p.slots[usize::from(dst.0)] = Some(p.argument(src)?);
                    }
                    I::Jmp { offset } => p.pc = target(end, offset)?,
                    I::CmpF { op, dst, a, b } if dst.0 < width => {
                        let (a, b) = (p.argument(a)?, p.argument(b)?);
                        p.slots[usize::from(dst.0)] = None;
                        let &(_, end, ref branch) = ops.get(p.pc)?;
                        let (offset, taken) = match *branch {
                            I::JmpIf { cond, offset } if cond == dst => (offset, 1),
                            I::JmpNot { cond, offset } if cond == dst => (offset, 0),
                            _ => return None,
                        };
                        p.pc += 1;
                        p.cost += 1;
                        if work.len() + 2 > STEPS {
                            return None;
                        }
                        let child = work.len() as u8;
                        let mut arms = [child, child + 1];
                        if taken == 0 {
                            arms.swap(0, 1);
                        }
                        work.push(p);
                        work.push(Path {
                            pc: target(end, offset)?,
                            ..p
                        });
                        nodes.push(Node::Test { op, a, b, arms });
                        break;
                    }
                    I::Ret { value } => {
                        nodes.push(Node::Return {
                            argument: p.argument(value)?,
                            steps: p.cost,
                        });
                        break;
                    }
                    _ => return None,
                }
            }
        }
        Some((Self(nodes), ops.last()?.0.try_into().ok()?))
    }

    pub(super) fn select(&self, inputs: u8, read: impl Fn(u16) -> Value) -> Maybe<(Value, u8)> {
        let mut args = [Value::unit(); INPUTS];
        for i in 0..inputs {
            let v = read(u16::from(i));
            v.try_as_f64()?;
            args[usize::from(i)] = v;
        }
        let mut next = 0;
        loop {
            match self.0[next] {
                Node::Return { argument, steps } => {
                    return Some((args[usize::from(argument)], steps));
                }
                Node::Test { op, a, b, arms } => {
                    let x = args[usize::from(a)].as_f64();
                    let y = args[usize::from(b)].as_f64();
                    let test = match op {
                        CompareOp::Eq => x == y,
                        CompareOp::Ne => x != y,
                        CompareOp::Lt => x < y,
                        CompareOp::Le => x <= y,
                        CompareOp::Gt => x > y,
                        CompareOp::Ge => x >= y,
                    };
                    next = usize::from(arms[usize::from(test)]);
                }
            }
        }
    }
}
