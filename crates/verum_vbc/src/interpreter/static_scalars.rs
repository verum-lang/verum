//! Storage class and representation of scalar source declarations in one VM.
use super::registers::{NativeScalarCell, NativeScalarLayout};
use crate::VbcModule;
use verum_common::Map;

#[derive(Debug)]
pub(super) struct ScalarStatic {
    pub cell: NativeScalarCell,
    thread_local: bool,
    pub published: bool,
}

#[derive(Debug, Default)]
pub(super) struct StaticScalars {
    slots: Map<u16, ScalarStatic>,
    addresses: Map<usize, u16>,
    legacy_mirrors: Map<crate::FunctionId, u32>,
    pub error: Option<verum_common::Text>,
}

impl StaticScalars {
    /// Only a compiler-declared initializer supplies both the semantic type and
    /// its relocated slot. The byte stream is authoritative after serialization.
    pub fn from_module(module: &VbcModule) -> Self {
        let mut result = Self::default();
        let declarations = match module.source_static_declarations() {
            Ok(declarations) => declarations,
            Err(error) => {
                result.error = Some(error);
                return result;
            }
        };
        for declaration in declarations {
            let Some(layout) = declaration.scalar.and_then(NativeScalarLayout::declared) else {
                continue;
            };
            let slot = declaration.slot;
            if let Some(end) = declaration.legacy_mirror_end {
                result.legacy_mirrors.insert(declaration.constructor, end);
            }
            let cell = NativeScalarCell::zeroed(layout);
            if let Some(old) = result.slots.insert(
                slot,
                ScalarStatic {
                    cell,
                    thread_local: declaration.thread_local,
                    published: false,
                },
            ) {
                result.addresses.remove(&(old.cell.address() as usize));
            }
            result
                .addresses
                .insert(result.slots[&slot].cell.address() as usize, slot);
        }
        result
    }

    pub(super) fn revoke_projections(&self, heap: &mut super::heap::Heap) {
        for &address in self.addresses.keys() {
            heap.revoke_projections(address);
        }
    }

    pub fn get(&self, slot: usize, thread_local: bool) -> Option<&ScalarStatic> {
        self.slots
            .get(&u16::try_from(slot).ok()?)
            .filter(|entry| entry.thread_local == thread_local)
    }

    pub fn get_mut(&mut self, slot: usize, thread_local: bool) -> Option<&mut ScalarStatic> {
        self.slots
            .get_mut(&u16::try_from(slot).ok()?)
            .filter(|entry| entry.thread_local == thread_local)
    }

    pub fn address(&self, slot: u16) -> Option<*mut u8> {
        self.slots.get(&slot).map(|entry| entry.cell.address())
    }

    /// Inspect physical scalar words without boxing integer addresses.
    pub(super) fn words_permitted(&self, budget: usize, permits: &impl Fn(usize) -> bool) -> bool {
        self.error.is_none()
            && self.slots.len() <= budget
            && self.slots.values().all(|slot| {
                // SAFETY: native scalar storage is an initialized, 8-aligned
                // eight-byte cell even for a narrow scalar. VM accesses are
                // serialized and the inspection does not reenter execution.
                let raw = unsafe { slot.cell.address().cast::<u64>().read() };
                permits(raw as usize)
            })
    }

    pub fn is_legacy_mirror(&self, ctor: crate::FunctionId, pc: u32) -> bool {
        self.legacy_mirrors.get(&ctor) == Some(&pc)
    }

    pub fn at_address(&self, pointer: *const u8) -> Option<&NativeScalarCell> {
        self.addresses
            .get(&(pointer as usize))
            .and_then(|slot| self.slots.get(slot))
            .map(|entry| &entry.cell)
    }

    /// Visit the raw 64-bit word stored in every static scalar cell (T6606).
    pub(super) fn visit_raw_words(&self, mut f: impl FnMut(u64)) {
        for slot in self.slots.values() {
            // SAFETY: native scalar storage is an initialized, 8-aligned u64 cell.
            let raw = unsafe { slot.cell.address().cast::<u64>().read() };
            f(raw);
        }
    }
}
