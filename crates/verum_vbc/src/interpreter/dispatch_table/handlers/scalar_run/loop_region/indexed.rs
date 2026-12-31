//! Link the read-only prefix of an indexed traversal to its fallthrough
//! operations. The collection loan ends at GetE. The following steps run
//! against the actual registers, even when a copy allocates or throws.
use super::super::super::{
    copy_typed, data_movement, exceptions, list_storage::DirectList, text_extended,
};
use super::{
    ExtendedSubOpcode, InterpreterState, LIMIT, Opcode, POLL_MASK, Reg, TypeId, TypeRef, Value,
    cbgr, encoding, inline_int_i64, small, transient,
};
use crate::{
    instruction::TextSubOpcode,
    interpreter::{dispatch_table::DispatchResult, error::InterpreterResult},
};
use verum_common::{List, Maybe, Shared};

type Exit = (usize, Opcode, InterpreterResult<DispatchResult>);

/// Only wire facts survive a visit. Both the owner and the index are
/// live-ins up to GetE, which may itself overwrite either register.
pub(super) struct Plan {
    owner: Reg,
    index: Reg,
    length: Reg,
    comparison: Opcode,
    length_first: bool,
    condition: Reg,
    retire: Maybe<Reg>,
    branch: Opcode,
    exit: u32,
    element: Reg,
    resume: u32,
    tail: List<Node>,
}

struct Node {
    pc: u32,
    end: u32,
    action: Action,
}

enum Action {
    CopyText(Reg, Reg),
    Move(Reg, Reg),
    Literal(Reg, Value),
    Retire(Reg),
    Compare(Opcode, Reg, Reg, Reg),
    Branch(Opcode, Reg, u32),
    Begin(u32),
    TextQuery(TextSubOpcode, Reg, Reg),
    Trim(text_extended::IndexedTrim),
}

struct Decode<'a> {
    bytes: &'a [u8],
    pc: usize,
    slots: u16,
}

impl Decode<'_> {
    fn byte(&mut self) -> Maybe<u8> {
        let byte = *self.bytes.get(self.pc)?;
        self.pc += 1;
        Some(byte)
    }

    fn reg(&mut self) -> Maybe<Reg> {
        let r = encoding::decode_reg(self.bytes, &mut self.pc).ok()?;
        (r.0 < self.slots).then_some(r)
    }

    fn target(&mut self) -> Maybe<u32> {
        let off = crate::bytecode::decode_branch_offset(self.bytes, &mut self.pc).ok()?;
        let target = self.pc.checked_add_signed(off as isize)?;
        (target < self.bytes.len()).then_some(target as u32)
    }

    fn node(&mut self) -> Maybe<Node> {
        let pc = self.pc as u32;
        let action = match Opcode::from_byte(self.byte()?)? {
            Opcode::Mov => Action::Move(self.reg()?, self.reg()?),
            Opcode::LoadSmallI => {
                let dst = self.reg()?;
                // Unlike LoadI, this operand is one signed byte on the wire.
                Action::Literal(dst, Value::from_i64(i64::from(self.byte()? as i8)))
            }
            Opcode::LoadI => {
                let dst = self.reg()?;
                let n = encoding::decode_signed_varint(self.bytes, &mut self.pc).ok()?;
                Action::Literal(dst, small(n)?)
            }
            Opcode::Extended => {
                let sub = super::scalar_extension(self.byte()?)?;
                let dst = if sub == ExtendedSubOpcode::CloneTyped {
                    Some(self.reg()?)
                } else {
                    None
                };
                let src = self.reg()?;
                if self.byte()? != crate::bytecode::CONCRETE_TYPE_TAG {
                    return None;
                }
                let id = self.byte()?;
                if id >= 128 {
                    return None;
                }
                let ty = TypeId(id.into());
                match dst {
                    Some(dst) if ty == TypeId::TEXT => Action::CopyText(dst, src),
                    None if crate::drop_plan::has_trivial_cleanup(&TypeRef::Concrete(ty)) => {
                        Action::Retire(src)
                    }
                    _ => return None,
                }
            }
            op @ (Opcode::LtI | Opcode::LeI | Opcode::GtI | Opcode::GeI) => {
                Action::Compare(op, self.reg()?, self.reg()?, self.reg()?)
            }
            op @ (Opcode::JmpIf | Opcode::JmpNot) => {
                Action::Branch(op, self.reg()?, self.target()?)
            }
            Opcode::TryBegin => Action::Begin(self.target()?),
            Opcode::TextExtended => {
                let sub = TextSubOpcode::from_byte(self.byte()?)?;
                let range = encoding::decode_payload_range(self.bytes, &mut self.pc).ok()?;
                let bytes = &self.bytes[range];
                match sub {
                    TextSubOpcode::Trim => {
                        Action::Trim(text_extended::IndexedTrim::decode(bytes, self.slots)?)
                    }
                    TextSubOpcode::ByteLen | TextSubOpcode::IsEmpty | TextSubOpcode::Capacity => {
                        let [dst, src] = encoding::decode_text_binary(bytes, "Text query").ok()?;
                        if dst.0 >= self.slots || src.0 >= self.slots {
                            return None;
                        }
                        Action::TextQuery(sub, dst, src)
                    }
                    _ => return None,
                }
            }
            _ => return None,
        };
        Some(Node {
            pc,
            end: self.pc as u32,
            action,
        })
    }
}

#[cold]
fn prepare(bytes: &[u8], pc: usize, slots: u16) -> Maybe<Shared<Plan>> {
    let mut d = Decode { bytes, pc, slots };
    if d.byte()? != Opcode::Len as u8 {
        return None;
    }
    let length = d.reg()?;
    let owner = d.reg()?;
    d.byte()?; // The VM uses the actual storage, independent of the native hint.
    let Action::Compare(comparison, condition, a, b) = d.node()?.action else {
        return None;
    };
    let length_first = a == length;
    let index = if length_first {
        b
    } else if b == length {
        a
    } else {
        return None;
    };
    let mut guard = d.node()?;
    let retire = if let Action::Retire(src) = guard.action {
        guard = d.node()?;
        Some(src)
    } else {
        None
    };
    let Action::Branch(branch, test, exit) = guard.action else {
        return None;
    };
    if test != condition
        || [owner, index]
            .iter()
            .any(|&r| r == length || r == condition || Some(r) == retire)
        || retire == Some(condition)
    {
        return None;
    }
    if d.byte()? != Opcode::GetE as u8 {
        return None;
    }
    let element = d.reg()?;
    if d.reg()? != owner || d.reg()? != index {
        return None;
    }
    let resume = d.pc as u32;
    let mut tail = List::new();
    for _ in 5..LIMIT {
        let Some(node) = d.node() else { break };
        let terminal = matches!(node.action, Action::Trim(_));
        tail.push(node);
        if terminal {
            break;
        }
    }
    Some(Shared::new(Plan {
        owner,
        index,
        length,
        comparison,
        length_first,
        condition,
        retire,
        branch,
        exit,
        element,
        resume,
        tail,
    }))
}

impl Plan {
    fn execute(&self, state: &mut InterpreterState, pc: usize) -> Maybe<Exit> {
        let count = state.global_instruction_count;
        let mut remaining = POLL_MASK - (count & POLL_MASK);
        if state.config.max_instructions != 0 {
            remaining = remaining.min(state.config.max_instructions.saturating_sub(count));
        }
        // Len is already charged. Evaluate comparison, optional retirement
        // and branch before borrowing an element. No speculative heap copy.
        let guard_cost = 2 + u64::from(self.retire.is_some());
        if remaining < guard_cost {
            return None;
        }
        let list = DirectList::borrow(state, state.get_reg(self.owner))?;
        let len = small(i64::try_from(list.len()).ok()?)?;
        let index = state.get_reg(self.index);
        let (a, b) = if self.length_first {
            (len, index)
        } else {
            (index, len)
        };
        let condition = super::super::binary(self.comparison, a, b)?;
        let taken = condition.is_truthy() == (self.branch == Opcode::JmpIf);
        let element = if taken {
            None
        } else {
            if remaining == guard_cost {
                return None;
            }
            Some(list.get(inline_int_i64(index))?)
        };
        // The immutable storage lease has ended. Publish the entire guard
        // in wire order, including generation changes and dead temporaries.
        state.set_reg(self.length, len);
        state.set_reg(self.condition, condition);
        if let Some(src) = self.retire {
            cbgr::retire_typed_slot(state, src);
        }
        state.global_instruction_count += guard_cost;
        #[cfg(feature = "dispatch_samples")]
        crate::interpreter::samples::region("indexed_header");
        let Some(element) = element else {
            state.set_pc(self.exit);
            return Some((pc, Opcode::Len, Ok(DispatchResult::Continue)));
        };
        state.set_reg(self.element, element);
        state.global_instruction_count += 1;
        state.set_pc(self.resume);
        #[cfg(feature = "heap_census")]
        if let Some(frame) = state.call_stack.current() {
            let caller = frame.function;
            state
                .heap
                .census_iteration_probe(caller, pc as u32, caller, "graph_indexed_load");
        }
        remaining -= guard_cost + 1;

        // A side exit leaves the first unsupported node to dispatch.
        // Fallible nodes own their charges and can never be replayed.
        for node in self.tail.iter().take(remaining as usize) {
            let end = node.end;
            match node.action {
                Action::Compare(op, dst, a, b) => {
                    let Some(result) = super::super::binary(op, state.get_reg(a), state.get_reg(b))
                    else {
                        break;
                    };
                    state.set_reg(dst, result);
                }
                Action::Branch(op, condition, target) => {
                    if state.get_reg(condition).is_truthy() == (op == Opcode::JmpIf) {
                        state.set_pc(target);
                        state.global_instruction_count += 1;
                        break;
                    }
                }
                Action::Retire(src) => cbgr::retire_typed_slot(state, src),
                Action::Literal(dst, value) => data_movement::set_constant(state, dst, value),
                Action::Move(dst, src) => data_movement::move_register(state, dst, src),
                Action::CopyText(dst, src) => {
                    #[cfg(feature = "heap_census")]
                    state.heap.census_dispatch(&state.call_stack);
                    state.set_pc(end);
                    state.global_instruction_count += 1;
                    let value = state.get_reg(src);
                    let result =
                        copy_typed::copy_declared(state, value, &TypeRef::Concrete(TypeId::TEXT));
                    match result {
                        Ok(copy) => copy_typed::publish_copy(state, dst, src, copy),
                        Err(error) => {
                            return Some((node.pc as usize, Opcode::Extended, Err(error)));
                        }
                    }
                    continue;
                }
                Action::Trim(trim) => {
                    if state.module.header.version_minor < crate::format::TEXT_SLICE_OPS_VERSION {
                        break;
                    }
                    // The indexed prefix already published GetE and any mode
                    // write. Never carry its list loan or a speculative byte
                    // address into Trim. Its own plan can consume a branch,
                    // so even a successful Trim must end this region.
                    #[cfg(feature = "heap_census")]
                    state.heap.census_dispatch(&state.call_stack);
                    state.set_pc(node.pc + 1);
                    state.global_instruction_count += 1;
                    return Some((node.pc as usize, Opcode::TextExtended, trim.execute(state, end)));
                }
                Action::Begin(target) => {
                    // push_handler observes the cursor after the signed offset.
                    state.set_pc(end);
                    state.global_instruction_count += 1;
                    exceptions::push_handler(state, target as usize);
                    continue;
                }
                Action::TextQuery(query, dst, src) => {
                    // The image-bound plan validated the whole envelope
                    // and both registers. No operand read or nested dispatch
                    // remains, including on the failing receiver path.
                    state.set_pc(end);
                    state.global_instruction_count += 1;
                    if let Err(error) = text_extended::write_extent(state, query, dst, src) {
                        return Some((node.pc as usize, Opcode::TextExtended, Err(error)));
                    }
                    continue;
                }
            }
            state.set_pc(end);
            state.global_instruction_count += 1;
        }
        Some((pc, Opcode::Len, Ok(DispatchResult::Continue)))
    }
}

/// The dispatch loop has charged exactly Len at the current wire PC.
pub(in crate::interpreter::dispatch_table) fn run(
    state: &mut InterpreterState,
    code: &[u8],
    pc: usize,
) -> Maybe<Exit> {
    let frame = state.call_stack.current()?;
    let id = frame.function;
    if !frame.parameter_convention_checked
        || frame.operand_end != u32::MAX
        || state.config.count_instructions
        || state.config.typed_copy_limits.max_work == 0
        || state.transient.observes_branch()
        || state.task_may_suspend
        || state.turn_yielded
        || state.hessian_input.is_some()
        || !transient::verified_entry(state, id)
        || frame.pc as usize != pc
    {
        return None;
    }
    let body = state.module.get_function(id)?;
    let start = body.bytecode_offset as usize;
    if frame.reg_count != body.register_count
        || !std::ptr::eq(
            code,
            state
                .module
                .bytecode
                .get(start..start.checked_add(body.bytecode_length as usize)?)?,
        )
    {
        return None;
    }
    let plan = state
        .transient
        .numeric_loops
        .indexed
        .find(id, pc, || prepare(code, pc, frame.reg_count))?
        .clone();
    plan.execute(state, pc)
}

#[cfg(test)]
#[path = "../../../../../../tests/interpreter/indexed_decode.rs"]
mod tests;
