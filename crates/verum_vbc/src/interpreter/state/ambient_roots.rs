//! A static initializer can leave a graph of owned records behind even for a
//! zero-argument entry. A blanket ban on those roots excludes the entire
//! program. Instead, validate their current contents at entry and revalidate
//! against the proposed allocation ranges at the point of retirement.
//!
//! No permission survives this check. Unknown roots, external handles,
//! reference carriers and incomplete walks all keep the original owner.
use super::{InterpreterState, Value};
use crate::interpreter::heap::{OBJECT_HEADER_SIZE, ObjectFlags};
use verum_common::{List, Set};

const ROOTS: usize = 128;
const OBJECTS: usize = 1024;
const WORDS: usize = 8192;

impl InterpreterState {
    pub(in crate::interpreter) fn ambient_roots_disjoint(
        &self,
        permits: impl Fn(usize) -> bool,
    ) -> bool {
        if !self.user_tls_slots.is_empty()
            || !self.static_mut_wide_cells.is_empty()
            || !self.host_globals.is_empty()
            || self.host_call_ctx.is_some()
            || !self.context_stack.entries.is_empty()
            || !self.escape_cells.is_empty()
            || !self.arg_stack.is_empty()
            || !self.pending_drops.is_empty()
            || self.pending_deref_receiver.is_some()
            || self.last_generic_eq.is_some()
            || !self.tasks.is_empty()
            || !self.generators.is_empty()
        {
            return false;
        }
        let roots = self
            .program_slots
            .len()
            .saturating_add(self.tls_slots.len());
        if roots != self.static_mut_cells.len()
            || roots > ROOTS
            || !self.static_scalars.words_permitted(ROOTS - roots, &permits)
        {
            return false;
        }
        if roots == 0 {
            return true;
        }
        self.check_static_graph(permits)
    }

    #[inline(never)]
    fn check_static_graph(&self, permits: impl Fn(usize) -> bool) -> bool {
        let mut work = List::new();
        let mut seen = Set::new();
        // Iterate mirrors so a second, unused cell or a duplicate slot
        // cannot be covered by visiting the same logical root twice.
        for (&slot, mirror) in &self.static_mut_cells {
            let v = match (
                self.program_slots.get(&slot),
                self.tls_slots.get(&usize::from(slot)),
            ) {
                (Some(c), None) | (None, Some(c)) => c.get(),
                _ => return false,
            };
            let expected = if v.is_regular_ptr() {
                v.as_ptr::<u8>().addr() as u64
            } else if v.is_inline_int() {
                v.as_i64() as u64
            } else {
                return false;
            };
            // SAFETY: each mirror owns an initialized aligned u64. Like
            // NativeScalarCell::read this is a synchronous VM access, with
            // no dispatch or host callback during the entire inspection.
            let raw = unsafe { mirror.get().read() };
            if raw != expected || !permits(raw as usize) {
                return false;
            }
            work.push(v);
        }

        let mut remaining = WORDS;
        while let Some(v) = work.pop() {
            if !permits(v.bits() as usize) {
                return false;
            }
            if v.is_int() {
                if !v.try_as_i64().is_some_and(|n| permits(n as usize)) {
                    return false;
                }
                continue;
            }
            if v.is_bool() || v.is_float() || v.is_unit() || v.is_small_string() {
                continue;
            }
            if !v.is_regular_ptr() {
                return false;
            }
            let ptr = v.as_ptr::<u8>();
            if !permits(ptr.addr()) {
                return false;
            }
            if !seen.insert(ptr.addr()) {
                continue;
            }
            if seen.len() > OBJECTS {
                return false;
            }
            // get_object validates exact heap membership before reading a
            // header. Do not chase arbitrary words as untagged pointers.
            let Some(obj) = self.heap.get_object(ptr.wrapping_add(OBJECT_HEADER_SIZE)) else {
                return false;
            };
            let len = obj.size() as usize;
            if !(obj.header().is_plain_storage() || obj.header().flags == ObjectFlags::VARIANT)
                || !len.is_multiple_of(size_of::<Value>())
                || len / size_of::<Value>() > remaining
                || self.heap.has_projections(ptr.addr())
            {
                return false;
            }
            remaining -= len / size_of::<Value>();
            for chunk in obj.data_slice().chunks_exact(8) {
                work.push(Value::from_bits(u64::from_ne_bytes(
                    chunk.try_into().unwrap(),
                )));
            }
        }
        true
    }
}

#[cfg(test)]
#[path = "../../../tests/interpreter/ambient_roots.rs"]
mod tests;
