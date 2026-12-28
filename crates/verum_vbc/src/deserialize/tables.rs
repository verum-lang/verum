//! Two independent streams in a linked image. Each keeps a private cursor,
//! the normal type limits and its own declaration dictionary. Publication
//! and cross-table validation remain sequential.

use super::{
    ArchiveMemberBatch, Deserializer, FunctionDescriptor, StringTable, VbcError, VbcHeader,
    VbcResult,
};
use crate::module::TypeTable;
use std::sync::atomic::{AtomicBool, Ordering};
use verum_common::{List, Maybe};

pub(super) enum Input<'a> {
    Module,
    Archive(&'a ArchiveMemberBatch<'a>),
    Interpreter,
}

struct WorkerPermit;
static BUSY: AtomicBool = AtomicBool::new(false);

impl WorkerPermit {
    fn acquire() -> Maybe<Self> {
        BUSY.compare_exchange(false, true, Ordering::Relaxed, Ordering::Relaxed)
            .ok()
            .map(|_| Self)
    }
}

impl Drop for WorkerPermit {
    fn drop(&mut self) {
        BUSY.store(false, Ordering::Relaxed);
    }
}

// Start a single extra reader only when both tables carry substantial
// work. Offsets are untrusted hints for scheduling, never slice bounds
// or substitutes for decoding. Avoid speculative work on extreme counts.
fn can_overlap(header: &VbcHeader, bytes: usize) -> bool {
    const MIN_BYTES: u32 = 512 * 1024;
    (128..=32_768).contains(&header.type_table_count)
        && (512..=65_536).contains(&header.function_table_count)
        && header
            .function_table_offset
            .saturating_sub(header.type_table_offset)
            >= MIN_BYTES
        && header
            .constant_pool_offset
            .saturating_sub(header.function_table_offset)
            >= MIN_BYTES
        && (header.constant_pool_offset as usize) <= bytes
}

type Tables = (TypeTable, List<FunctionDescriptor>);

/// Choose the first block by halving the target instead of repeatedly
/// doubling a fixed seed beyond the end of a large descriptor table. Only
/// the first block can be allocated before any rows have been decoded.
fn speculative_seed(count: usize) -> usize {
    const LIMIT: usize = 512;
    let blocks = count.div_ceil(LIMIT).next_power_of_two();
    count.div_ceil(blocks)
}

#[cfg(test)]
#[path = "../../tests/format/independent_tables.rs"]
mod tests;

impl Deserializer<'_> {
    pub(super) fn read_tables(
        &mut self,
        header: &VbcHeader,
        name: &str,
        strings: &StringTable,
        input: Input<'_>,
    ) -> VbcResult<Tables> {
        let batch = match input {
            Input::Archive(batch) if batch.compatible(header) => Some(batch),
            _ => None,
        };
        if matches!(input, Input::Interpreter)
            && can_overlap(header, self.data.len())
            && let Some(_permit) = WorkerPermit::acquire()
            && std::thread::available_parallelism().is_ok_and(|n| n.get() > 1)
            && let Some(result) = self.overlap_tables(header, name, strings)
        {
            return result;
        }
        let types = self.type_rows(header, name, strings, batch)?;
        let functions = self.function_rows(header, None)?;
        Ok((types, functions))
    }

    fn overlap_tables(
        &mut self,
        header: &VbcHeader,
        name: &str,
        strings: &StringTable,
    ) -> Maybe<VbcResult<Tables>> {
        let mut reader = Deserializer::new(self.data);
        reader.header = Some(header.clone());
        reader.declarations = self.declarations;
        let cancel = AtomicBool::new(false);
        std::thread::scope(|scope| {
            // Failure to allocate the worker leaves the main cursor untouched.
            let handle = std::thread::Builder::new()
                .spawn_scoped(scope, || reader.function_rows(header, Some(&cancel)))
                .ok()?;
            let types = self.type_rows(header, name, strings, None);
            if types.is_err() {
                cancel.store(true, Ordering::Relaxed);
            }
            let functions = handle
                .join()
                .unwrap_or_else(|payload| std::panic::resume_unwind(payload));
            // A rejected type always precedes a rejected function, regardless
            // of completion order. Cancelled output cannot reach the caller.
            Some(types.and_then(|types| functions.map(|functions| (types, functions))))
        })
    }

    fn type_rows(
        &mut self,
        header: &VbcHeader,
        name: &str,
        strings: &StringTable,
        batch: Maybe<&ArchiveMemberBatch<'_>>,
    ) -> VbcResult<TypeTable> {
        self.offset = header.type_table_offset as usize;
        let mut types = TypeTable::default();
        types.reserve_exact(header.type_table_count as usize);
        let mut index = super::implementation::Index::default();
        for _ in 0..header.type_table_count {
            let mut syntax = match self.declarations {
                crate::source_signature_codec::Format::Executable => {
                    super::implementation::Reader::Executable(&types, &mut index)
                }
                crate::source_signature_codec::Format::Module => super::implementation::Reader::Isolated,
            };
            let descriptor = self.parse_type_descriptor(name, strings, batch, &mut syntax)?;
            crate::source_declaration_integrity::validate_decoded_type_descriptor(
                &descriptor,
                strings,
            )
            .map_err(|message| VbcError::Deserialization(message.to_string()))?;
            types.push(descriptor.0);
        }
        Ok(types)
    }

    fn function_rows(
        &mut self,
        header: &VbcHeader,
        cancel: Maybe<&AtomicBool>,
    ) -> VbcResult<List<FunctionDescriptor>> {
        self.offset = header.function_table_offset as usize;
        // A speculative reader must not allocate an entire table on the
        // strength of an unverified count (up to 107 MiB on arm64). Grow
        // only after successfully decoding rows. The serial path has
        // already admitted the types and keeps its exact reservation.
        let count = header.function_table_count as usize;
        let initial = match cancel {
            Some(flag) if flag.load(Ordering::Relaxed) => return Ok(List::new()),
            Some(_) => speculative_seed(count),
            None => count,
        };
        let mut functions = List::new();
        let reserve_error =
            |_| VbcError::Deserialization("function table allocation failed".into());
        functions
            .try_reserve_exact(initial)
            .map_err(reserve_error)?;
        let mut signatures = crate::source_signature_codec::table::Reader::new(self.declarations);
        for _ in 0..header.function_table_count {
            if cancel.is_some_and(|flag| flag.load(Ordering::Relaxed)) {
                break;
            }
            let descriptor = self.parse_function_descriptor(&mut signatures)?;
            let len = functions.len();
            if len == functions.capacity() {
                // A refill requires a decoded row. Never ask for more than
                // the verified prefix again or more than the remaining rows.
                functions
                    .try_reserve_exact(len.min(count - len))
                    .map_err(reserve_error)?;
            }
            functions.push(descriptor);
        }
        Ok(functions)
    }
}
