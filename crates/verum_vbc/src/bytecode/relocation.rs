//! Keep the source body immutable. A relocation refers to a control operand in
//! the emitted buffer and two instruction boundaries. Neither an instruction
//! clone nor the machine representation of a pointer belongs in this table.

use super::{Instruction, encode_one, map_control_offsets};
use crate::encoding::{encode_signed_varint, signed_varint_size};
use verum_common::List;

struct Branch {
    pc: usize,
    at: usize,
    target: usize,
    offset: i32,
}

#[derive(Default)]
pub(crate) struct Layout {
    ends: List<usize>,
    branches: List<Branch>,
    invalid: bool,
    growth: List<usize>,
}

impl Layout {
    // The end sentinel is a legal target. Record malformed indices too so
    // unchecked builders preserve the operand while strict consumers reject it.
    pub(super) fn record(&mut self, relative: i32, output: &mut Vec<u8>) {
        let pc = self.ends.len() - 1;
        let target = pc.wrapping_add_signed(relative as isize);
        self.branches.push(Branch {
            pc,
            at: output.len(),
            target,
            offset: 0,
        });
        output.push(0);
    }

    fn plan(&mut self, body: &[Instruction], output: &mut Vec<u8>) {
        self.branches.clear();
        self.ends.clear();
        self.invalid = false;
        self.ends.push(output.len());
        for op in body {
            encode_one(op, output, Some(self));
            self.ends.push(output.len());
        }
        if self.branches.is_empty() {
            return;
        }

        // Every valid displacement starts with width one. Widening can
        // only increase the distance between a pair of boundaries. Each
        // i32 needs at most five bytes. No opcode is re-encoded here.
        let growth = &mut self.growth;
        growth.clear();
        loop {
            let mut changed = false;
            for b in &mut self.branches {
                let next = if let Some(&target) = self.ends.get(b.target) {
                    let distance = target as i64 - self.ends[b.pc + 1] as i64;
                    i32::try_from(distance).unwrap_or_else(|_| {
                        self.invalid = true;
                        if distance < 0 { i32::MIN } else { i32::MAX }
                    })
                } else {
                    self.invalid = true;
                    b.target.wrapping_sub(b.pc) as i32
                };
                let extra =
                    signed_varint_size(i64::from(next)) - signed_varint_size(i64::from(b.offset));
                if extra != 0 {
                    if growth.is_empty() {
                        growth.resize(self.ends.len(), 0usize);
                    }
                    growth[b.pc + 1] += extra;
                    changed = true;
                }
                b.offset = next;
            }
            if !changed {
                break;
            }
            let mut added = 0;
            for (end, delta) in self.ends.iter_mut().zip(growth.iter_mut()) {
                added += std::mem::take(delta);
                *end += added;
            }
        }
    }

    /// Emit each non-control operand once. Expand the reserved sites in
    /// reverse order, so unread bytes never need a second body buffer.
    pub(crate) fn append(&mut self, body: &[Instruction], output: &mut Vec<u8>) -> bool {
        self.plan(body, output);
        if self.branches.is_empty() {
            return true;
        }
        let mut read = output.len();
        let mut write = *self.ends.last().expect("end sentinel");
        let end = write;
        // Use at most five trailing bytes of the destination as the varint
        // encoder's scratch, outside both live ranges.
        output.reserve(end - read + 5);
        output.resize(end, 0);
        for b in self.branches.iter().rev() {
            let len = read - (b.at + 1);
            write -= len;
            if len != 0 && write != b.at + 1 {
                output.copy_within(b.at + 1..read, write);
            }
            write -= encode_signed_varint(i64::from(b.offset), output);
            output.copy_within(end.., write);
            output.truncate(end);
            read = b.at;
        }
        debug_assert_eq!(read, write);
        !self.invalid
    }
}

pub(super) fn apply(body: &mut [Instruction]) {
    let mut layout = Layout::default();
    layout.plan(body, &mut Vec::new());
    let mut branches = layout.branches.iter().peekable();
    for (pc, op) in body.iter_mut().enumerate() {
        if branches.peek().is_none_or(|next| next.pc != pc) {
            continue;
        }
        map_control_offsets(op, |_| branches.next().expect("recorded branch").offset);
        assert!(
            branches.peek().is_none_or(|next| next.pc > pc),
            "control operand visitor missed a relocation"
        );
    }
}
