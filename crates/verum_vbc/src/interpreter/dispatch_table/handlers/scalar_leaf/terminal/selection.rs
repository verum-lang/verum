//! A bounded forward CFG. One register environment per instruction, even
//! when both predecessors have different definitions for the same slot.
use super::{
    ConstId, Constant, FloatOp, I, InterpreterState, List, Maybe, Opcode, Reg,
    SLOTS, STEPS, TypeId, TypeRef, Value, decode_instruction,
};
use super::super::super::scalar_run::MethodSite;
use crate::instruction::CompareOp;

const _: () = assert!(SLOTS <= 32 && STEPS <= 64);

pub(super) fn control(op: Opcode) -> bool {
    matches!(
        op,
        Opcode::EqF | Opcode::NeF | Opcode::LtF | Opcode::LeF | Opcode::GtF | Opcode::GeF
            | Opcode::Jmp | Opcode::JmpIf | Opcode::JmpNot
    )
}

// Operand indices address the active path's private register bank.
// Method sites are separate so ordinary nodes retain their compact operands.
enum Node {
    Copy(u8, u8),
    Compute(u8, FloatOp),
    Compare(u8, CompareOp, u8, u8),
    Method(u8, u8, u8),
    Drop(u8),
    Test(u8, [u8; 2]),
    Jump(u8),
    Return(u8),
}

pub(super) struct Graph {
    nodes: List<Node>,
    methods: List<MethodSite>,
}

#[derive(Clone, Copy)]
struct Types {
    floats: u32,
    predicates: u32,
}

impl Types {
    fn merge(self, target: &mut Maybe<Self>) {
        if let Some(other) = target {
            // A missing or incompatible reaching definition is unreadable
            // until a write dominates the next use.
            other.floats &= self.floats;
            other.predicates &= self.predicates;
        } else {
            *target = Some(self);
        }
    }

    fn write(&mut self, dst: u8, float: bool) {
        let bit = 1u32 << dst;
        self.floats &= !bit;
        self.predicates &= !bit;
        if float {
            self.floats |= bit;
        } else {
            self.predicates |= bit;
        }
    }
}

impl Graph {
    pub(super) fn is_leaf(&self) -> bool {
        self.methods.is_empty()
    }

    pub(super) fn build(
        state: &InterpreterState,
        code: &[u8],
        plan: &mut super::Plan,
    ) -> Maybe<Self> {
        // Check all instruction boundaries before resolving a successor.
        // Extended operands use the bounded, non-recursive leaf decoder.
        let mut wire = List::new();
        let mut pc = 0;
        while pc < code.len() {
            if wire.len() >= STEPS {
                return None;
            }
            let start = pc;
            let opcode = Opcode::from_byte(code[pc])?;
            let op = match opcode {
                Opcode::Mov | Opcode::Ret | Opcode::Extended => super::super::decode(code, &mut pc)?.1,
                Opcode::LoadK | Opcode::AddF | Opcode::SubF | Opcode::MulF | Opcode::DivF
                | Opcode::NegF | Opcode::AbsF | Opcode::CallM => decode_instruction(code, &mut pc).ok()?,
                // This private bank has only single-byte registers. Bound the
                // envelope before decoding, then reuse the same SSA input and
                // result checks as an ordinary UnaryF.
                Opcode::MathExtended if code.get(pc + 2) == Some(&2) => {
                    let I::MathExtended { sub_op, operands } =
                        decode_instruction(code, &mut pc).ok()?
                    else {
                        return None;
                    };
                    let (_, dst, src) =
                        crate::jit::verify::decode_pure_unary_math_f64(sub_op, &operands)?;
                    let op = super::closed::unary(sub_op)?;
                    I::UnaryF { op, dst, src }
                }
                _ if control(opcode) => decode_instruction(code, &mut pc).ok()?,
                _ => return None,
            };
            if matches!(op, I::Ret { .. }) != (pc == code.len()) {
                return None;
            }
            wire.push((start, pc, opcode, op));
        }
        let mut incoming = [None; STEPS];
        incoming[0] = Some(Types { floats: (1u32 << plan.inputs) - 1, predicates: 0 });
        let mut nodes = List::new();
        let mut methods = List::new();
        let width = plan.width;
        let slot = |reg: Reg| (reg.0 < width).then_some(reg.0 as u8);
        for (index, &(start, end, opcode, ref op)) in wire.iter().enumerate() {
            let mut types = incoming[index]?;
            let read = |reg: Reg, mask: u32| -> Maybe<u8> {
                let id = slot(reg)?;
                (mask & (1u32 << id) != 0).then_some(id)
            };
            let target = |offset: i32| {
                let dest = end.checked_add(usize::try_from(offset).ok()?)?;
                let n = wire.as_slice().binary_search_by_key(&dest, |row| row.0).ok()?;
                u8::try_from(n).ok()
            };
            let node = match *op {
                I::Mov { dst, src } => {
                    let src = read(src, types.floats | types.predicates)?;
                    let dst = slot(dst)?;
                    types.write(dst, types.floats & (1 << src) != 0);
                    Node::Copy(dst, src)
                }
                I::LoadK { dst, const_id } => {
                    let id = ConstId(const_id);
                    if !matches!(state.module.get_constant(id)?, Constant::Float(_)) {
                        return None;
                    }
                    let dst = slot(dst)?;
                    types.write(dst, true);
                    Node::Compute(dst, FloatOp::Constant(id))
                }
                I::BinaryF { dst, a, b, .. } => {
                    let (a, b) = (read(a, types.floats)?, read(b, types.floats)?);
                    let dst = slot(dst)?;
                    types.write(dst, true);
                    Node::Compute(dst, FloatOp::Binary(opcode, a, b))
                }
                I::UnaryF { dst, op, src } => {
                    let src = read(src, types.floats)?;
                    let dst = slot(dst)?;
                    types.write(dst, true);
                    Node::Compute(dst, FloatOp::Unary(op, src))
                }
                I::CallM { receiver, dst, .. } => {
                    // Only the shape is static. A cold, evicted or changed
                    // receipt must not become a permanent build rejection.
                    let src = read(receiver, types.floats)?;
                    let dst = slot(dst)?;
                    let index = methods.len() as u8;
                    methods.push(MethodSite::numeric(start, end, op, width)?);
                    types.write(dst, true);
                    Node::Method(dst, src, index)
                }
                I::CmpF { op, dst, a, b } => {
                    let (a, b) = (read(a, types.floats)?, read(b, types.floats)?);
                    let dst = slot(dst)?;
                    types.write(dst, false);
                    Node::Compare(dst, op, a, b)
                }
                I::DropTyped { src, ref type_ref }
                    if *type_ref == TypeRef::Concrete(TypeId::FLOAT)
                        && crate::drop_plan::has_trivial_cleanup(type_ref) =>
                {
                    let id = read(src, types.floats)?;
                    types.floats &= !(1 << id);
                    let drop = plan.drops.len() as u8;
                    plan.drops.push(src);
                    Node::Drop(drop)
                }
                I::Jmp { offset } => {
                    let to = target(offset)?;
                    types.merge(&mut incoming[usize::from(to)]);
                    nodes.push(Node::Jump(to));
                    continue;
                }
                I::JmpIf { cond, offset } | I::JmpNot { cond, offset } => {
                    let test = read(cond, types.predicates)?;
                    let to = target(offset)?;
                    let next = (index + 1) as u8;
                    types.merge(&mut incoming[usize::from(to)]);
                    Node::Test(test, if opcode == Opcode::JmpIf { [next, to] } else { [to, next] })
                }
                I::Ret { value } => {
                    plan.return_pc = start as u32;
                    plan.end = end as u32;
                    nodes.push(Node::Return(read(value, types.floats)?));
                    continue;
                }
                _ => return None,
            };
            types.merge(incoming.get_mut(index + 1)?);
            nodes.push(node);
        }
        matches!(nodes.last(), Some(Node::Return(_))).then_some(Self { nodes, methods })
    }

    pub(super) fn select(
        &self,
        state: &InterpreterState,
        caller: super::FunctionId,
        outer: &super::Plan,
        retirement: &mut super::Retirement,
        read: impl Fn(u16) -> Value,
    ) -> Maybe<(Value, u8)> {
        let mut slots = [Value::unit(); SLOTS];
        for i in 0..outer.inputs {
            let v = read(u16::from(i));
            v.try_as_f64()?;
            slots[usize::from(i)] = v;
        }
        let mut pc = 0;
        let mut steps = 0;
        while steps < STEPS {
            let node = &self.nodes[pc];
            steps += 1;
            pc += 1;
            match *node {
                Node::Copy(dst, src) => slots[usize::from(dst)] = slots[usize::from(src)],
                Node::Compute(dst, op) => {
                    let v = op.evaluate(state, |i| Some(slots[usize::from(i)]))?;
                    slots[usize::from(dst)] = v;
                }
                Node::Method(dst, src, index) => {
                    let site = self.methods[usize::from(index)];
                    let target = site.projected_target(state, caller, outer.width)?;
                    let child = super::method_plan(state, caller, target)?;
                    steps += usize::from(child.steps);
                    if steps > STEPS || !child.targets_match(state, target) {
                        return None;
                    }
                    // No recursive dispatch. Its closed Call/CallG children
                    // are already flattened into this straight-line plan.
                    let receiver = slots[usize::from(src)];
                    if !receiver.is_float() {
                        return None;
                    }
                    let result = child.evaluate(state, |_| receiver)?;
                    retirement.for_frame(outer).record(outer.width, child)?;
                    slots[usize::from(dst)] = result;
                }
                Node::Compare(dst, op, a, b) => {
                    let x = slots[usize::from(a)].as_f64();
                    let y = slots[usize::from(b)].as_f64();
                    slots[usize::from(dst)] = Value::from_bool(match op {
                        CompareOp::Eq => x == y,
                        CompareOp::Ne => x != y,
                        CompareOp::Lt => x < y,
                        CompareOp::Le => x <= y,
                        CompareOp::Gt => x > y,
                        CompareOp::Ge => x >= y,
                    });
                }
                // The type pass killed the definition. Retire this instance
                // at commit, even if its slot is later reused on this path.
                Node::Drop(index) => {
                    let dst = outer.drops[usize::from(index)];
                    let path = retirement.for_frame(outer);
                    path.drops |= 1u64 << index;
                    path.increments[usize::from(dst.0)] += 1;
                }
                Node::Test(test, arms) => {
                    let taken = slots[usize::from(test)].is_truthy();
                    pc = usize::from(arms[usize::from(taken)]);
                }
                Node::Jump(to) => pc = usize::from(to),
                Node::Return(reg) => return Some((slots[usize::from(reg)], steps as u8)),
            }
        }
        None
    }
}
