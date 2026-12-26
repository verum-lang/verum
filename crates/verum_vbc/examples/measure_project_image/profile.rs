//! Untimed debug dispatch. Logical steps without a hook are left unassigned.
use super::{HeapSnapshot, Payload, Result, entry_point, successful};
use std::{
    fs::File,
    io::{self, Write},
    path::Path,
    sync::Arc,
};
use verum_common::{List, Text};
use verum_vbc::{
    VbcModule,
    bytecode::decode_instruction,
    instruction::{Opcode, Reg},
    interpreter::{DebugControl, DebugRunOutcome, InterpreterState, dispatch_loop_debug},
    module::FunctionId,
};

// Independent caps for the sparse directory, per-byte counters, and output.
// Only functions actually entered need counters. A site can run at most
// MAX_INSTRUCTIONS times, but every increment is checked independently.
const FUNCTIONS: usize = 262_144;
const COUNTERS: usize = 16 * 1024 * 1024;
const REPORT_BYTES: usize = 64 * 1024 * 1024;
const FIELD_BYTES: usize = 64 * 1024;

struct Counts {
    rows: List<List<u32>>,
    room: usize,
}

impl Counts {
    fn new(image: &VbcModule) -> Result<Self> {
        let n = image.functions.len();
        if n > FUNCTIONS {
            return Err("site profile function budget exceeded".into());
        }
        let mut rows = List::new();
        rows.try_reserve_exact(n)?;
        rows.resize_with(n, List::new);
        Ok(Self {
            rows,
            room: COUNTERS,
        })
    }

    fn hit(
        &mut self,
        image: &VbcModule,
        id: FunctionId,
        pc: u32,
    ) -> std::result::Result<(), &'static str> {
        let row = self
            .rows
            .get_mut(id.0 as usize)
            .ok_or("invalid function index")?;
        if row.is_empty() {
            let f = image.get_function(id).ok_or("missing function")?;
            let size = f.bytecode_length as usize;
            if f.id != id
                || size == 0
                || (f.bytecode_offset as usize)
                    .checked_add(size)
                    .is_none_or(|end| end > image.bytecode.len())
            {
                return Err("invalid body identity or extent");
            }
            self.room = self
                .room
                .checked_sub(size)
                .ok_or("site counter budget exceeded")?;
            row.try_reserve_exact(size)
                .map_err(|_| "cannot allocate site counters")?;
            row.resize(size, 0);
        }
        let count = row.get_mut(pc as usize).ok_or("site PC outside body")?;
        *count = count.checked_add(1).ok_or("site counter overflow")?;
        Ok(())
    }

    fn report(&self, image: &VbcModule, steps: u64) -> Result<Report> {
        let mut report = Report::default();
        for (index, row) in self.rows.iter().enumerate() {
            if row.is_empty() {
                continue;
            }
            let id = FunctionId(u32::try_from(index)?);
            let f = image.get_function(id).ok_or("missing profiled function")?;
            let name = image.get_string(f.name).ok_or("missing function name")?;
            if name.len() > FIELD_BYTES || f.id != id || f.bytecode_length as usize != row.len() {
                return Err("invalid profile row identity, length or name".into());
            }
            let offset = f.bytecode_offset as usize;
            let end = offset.checked_add(row.len()).ok_or("body overflow")?;
            let body = image
                .bytecode
                .get(offset..end)
                .ok_or("invalid profile body")?;
            report.functions += 1;
            // Walk from the start of the checked body. An operand may happen to
            // look like a valid opcode, but must never appear as its own site.
            let mut cursor = 0;
            while cursor < body.len() {
                let pc = cursor;
                let op = Opcode::from_byte(body[pc]).ok_or("invalid site opcode")?;
                let instruction = decode_instruction(body, &mut cursor)?;
                let operands = row
                    .as_slice()
                    .get(pc + 1..cursor)
                    .ok_or("invalid instruction extent")?;
                if operands.iter().any(|&n| n != 0) {
                    return Err("profile PC inside an instruction".into());
                }
                let hits = row[pc];
                if hits == 0 {
                    continue;
                }
                let mut desc = Description(Text::new());
                std::fmt::write(&mut desc, format_args!("{instruction:?}"))
                    .map_err(|_| "decoded instruction exceeds profile budget")?;
                let fields = (
                    index,
                    name,
                    f.register_count,
                    pc,
                    hits,
                    format!("{op:?}"),
                    desc.0.as_str(),
                );
                serde_json::to_writer(&mut report, &fields)?;
                report.write_all(b"\n")?;
                report.sites += 1;
                report.hooked = report
                    .hooked
                    .checked_add(u64::from(hits))
                    .ok_or("profile total overflow")?;
            }
        }
        if report.hooked == 0 || report.hooked > steps {
            return Err("empty or inconsistent site profile".into());
        }
        Ok(report)
    }
}

struct Description(Text);
impl std::fmt::Write for Description {
    fn write_str(&mut self, s: &str) -> std::fmt::Result {
        if s.len() > FIELD_BYTES - self.0.len() {
            return Err(std::fmt::Error);
        }
        self.0.push_str(s);
        Ok(())
    }
}

#[derive(Default)]
struct Report {
    bytes: List<u8>,
    hooked: u64,
    functions: usize,
    sites: usize,
}

impl Write for Report {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        if bytes.len() > REPORT_BYTES - self.bytes.len() {
            return Err(io::Error::other("site file budget exceeded"));
        }
        self.bytes
            .try_reserve(bytes.len())
            .map_err(io::Error::other)?;
        self.bytes.extend_from_slice(bytes);
        Ok(bytes.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

pub(super) fn record(
    state: &mut InterpreterState,
    image: &Arc<VbcModule>,
    name: &str,
    payload: &Payload,
    ctor_heap: &HeapSnapshot,
    output: &Path,
) -> Result<serde_json::Value> {
    // The debug dispatcher expects a prepared frame. Only the same checked,
    // interpretable, zero-argument entry may be invoked on a clean VM.
    if !image.header.flags.is_interpretable()
        || !Arc::ptr_eq(image, &state.module)
        || state.call_stack.depth() != 0
        || state.registers.top() != 0
    {
        return Err("profiling requires the original interpretable image and a clean stack".into());
    }
    let entry = entry_point(image, name)?;
    let regs = image
        .get_function(entry)
        .ok_or("missing application entry")?
        .register_count;
    let mut counts = Counts::new(image)?;
    let ctor_steps = state.global_instruction_count;
    let base = state.call_stack.push_frame(entry, regs, 0, Reg(0))?;
    if state.registers.try_push_frame(regs) != Ok(base) {
        return Err("entry register window unavailable".into());
    }
    let mut error = None;
    let outcome = dispatch_loop_debug(state, |s, id, pc| {
        let result = if Arc::ptr_eq(image, &s.module) {
            counts.hit(image, id, pc)
        } else {
            Err("site hook entered another module")
        };
        match result {
            Ok(()) => DebugControl::Continue,
            Err(reason) => {
                error = Some(reason);
                DebugControl::Stop
            }
        }
    })?;
    let DebugRunOutcome::Terminated(value) = outcome else {
        return Err(error
            .unwrap_or("site hook stopped before completion")
            .into());
    };
    if !Arc::ptr_eq(image, &state.module)
        || state.call_stack.depth() != 0
        || state.registers.top() != 0
    {
        return Err("site execution changed image, suspended or retained frames".into());
    }
    if !successful(value) {
        return Err("application must return unit or integer zero".into());
    }
    let steps = state
        .global_instruction_count
        .checked_sub(ctor_steps)
        .ok_or("instruction counter reset")?;
    let report = counts.report(image, steps)?;
    let summary = serde_json::json!({
        "mode": "profile-sites",
        "payload_blake3": payload.digest.to_hex().as_str(),
        "vbc_len": payload.stored,
        "decoded_len": payload.decoded,
        "entry": name,
        "entry_index": entry.0,
        "max_instructions": state.config.max_instructions,
        "timeout_ms_per_invocation": state.config.timeout_ms,
        "ctor_instructions": ctor_steps,
        "entry_instructions": steps,
        "hooked": report.hooked,
        "unobserved": steps - report.hooked,
        "active_functions": report.functions,
        "active_sites": report.sites,
        "sites_blake3": blake3::hash(&report.bytes).to_hex().as_str(),
        "vm_heap": {
            "after_ctors": ctor_heap.json(),
            "after_entry": HeapSnapshot::capture(&state.heap).json(),
        },
    });
    // The earlier existence check is only a convenience. create_new protects
    // the destination atomically even if it appeared during execution.
    let mut file = File::create_new(output)?;
    file.write_all(&report.bytes)?;
    file.flush()?;
    Ok(summary)
}

#[cfg(test)]
#[path = "../../tests/examples/profile_sites.rs"]
mod tests;
