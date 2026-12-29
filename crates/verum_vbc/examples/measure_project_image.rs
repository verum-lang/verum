//! Replay one trusted local project or script cache image in a fresh interpreter.
//!
//! `cargo run --release -p verum_vbc --no-default-features --features compression,table_dispatch --example measure_project_image -- COG.vbc BLAKE3_HEX VBC_LEN DECODED_LEN QUALIFIED_MAIN`
//!
//! Pin the payload digest and lengths from the original cache metadata.
//! For the script cache use `@script` instead of a qualified main. This
//! selects the script entry or bare main by the ordinary compiler rule.
//! Project entry points still require an explicit qualified name.
//! Run in the project's working directory and compare stdout byte for byte
//! with a reference run. The last stderr line on success is a JSON record.
//! Loading includes cache validation, dispatch preparation and VM setup.
//! Constructor and entry timings
//! are separate. Each phase reports elapsed time and, when available, CPU
//! time used by all threads in this process. Neither compiler work nor the
//! process lifecycle is timed.
//!
//! Enable the additional Cargo feature `heap_census` for allocation
//! attribution. Each invocation then includes the live groups following
//! construction and execution. Compare counts and byte deltas only for
//! complete snapshots. The diagnostic ledger affects timing and RSS.
//! `cbgr_user_census` reports raw bridge payloads separately from the
//! managed heap. Compare only complete snapshots and check rejected
//! release attempts separately. Neither header nor alignment bytes count.
//! Use the ordinary build for performance comparisons.
//!
//! For physical CPU sampling add the Cargo feature `dispatch_samples` and
//! prepend `--sample-dispatch 1024 26718` before `--entries 12` or the
//! payload arguments. These are the physical sampling period and initial
//! seed. The invocation index advances the seed. This uses the ordinary
//! dispatcher, excluding constructors, debug dispatch and other threads.
//! Sampled runs are diagnostic only. CPU totals in `dispatch_samples.rows`
//! are raw per-site sums, not normalized by opcode count. Preserve zeroes
//! and compare overflow, clock errors and empty clock-pair cost before
//! interpreting differences. Image zero identifies the pinned payload.
//! Later image IDs are local to one observation. Failures also emit a report.
//!
//! Alternatively prepend `--sample-windows 64 256 26718 bounds` for a
//! jittered window of 64 physical steps per block of 256 windows. Repeat
//! with `composition` to gauge the cost of recording visible runs. Within
//! each invocation compare `windows.entry_thread_ns` against period times
//! the sum of (thread_ns - segments * clock_pair_mean_ns) over all records,
//! including partial windows. Check counts, boundaries, faults and losses
//! before comparing timings. A window has one duration. Never assign it to
//! its initial PC or divide it over the visible runs or published regions.
//!
//! The same `heap_census` build also walks the live allocation registry
//! after constructors and each ordinary entry. Each row holds a type ID,
//! payload bytes and object count. Add `header_bytes` per object to recover
//! charged live bytes. No addresses or guest payloads are exported. This
//! reports current registrations only, without any provenance or evidence of
//! eligibility for reclamation. At most 16,384 distinct shapes are admitted.
//! Keep these diagnostic runs out of timing and RSS comparisons.
//!
//! Use `--discard-image-facts` for a paired control. Both modes decode and
//! strictly validate the same bytes. The control gives the VM just the same
//! module, without the derived context slots or verified function prefix.
//! It isolates the effect of retaining these facts, not the cost of compiling
//! from source. Compare output, logical steps and budgets before timing.
//!
//! For a separate diagnostic run prepend `--profile-sites NEW_FILE` to the
//! five arguments. Each JSONL row is [function index, name, register count,
//! local byte PC, hits, wire opcode, decoded instruction]. The debug hook
//! observes entry execution only. Nested ordinary dispatch can add logical
//! steps without hooks. The summary reports the gap and **no timings**.
//! Compare stdout and entry/constructor counts with the normal replay before
//! using a profile. The file may contain names and operands from the project.
//! `vm_heap` records the interpreter heap after constructors and after entry,
//! before teardown. `allocated` counts live object headers and payload bytes.
//! Counters and peak bytes are cumulative. Logical totals include elided
//! alloc/free pairs. Published objects exclude them. Neither counts host
//! allocator calls. Use `--entries N` (1 through 256) to invoke the same
//! entry repeatedly without resetting the VM or rerunning constructors.
//! Each successful invocation emits a JSON line with its own execution
//! interval and steps, the shared load/ctor measurements and cumulative
//! heap snapshots. A later failure exits nonzero. CBGR counts cover validations
//! recorded by this heap. Host allocator overhead and VM tables are excluded.
//! `thread_value_tables` measures the four per-thread indexed value stores
//! separately. Compare entry counts and reserved bytes across invocations.
//! Counts include unreachable handles. Reserved bytes are not resident size.
//!
//! Use `--entry-dirs DIR DIR ...` with absolute fixture directories for
//! changing inputs in a single VM. Run from the constructor's working
//! directory. Only use applications with synchronous file access and no
//! background workers, since the current directory is process-wide.
//! Directory selection is outside execution time. Each result identifies
//! the zero-based first occurrence of its directory, without logging paths.
//!
//! This is a measurement tool, not a sandbox. VM deadlines are cooperative
//! per invocation. Use an external process timeout, including for host I/O.

use std::fs::File;
use std::io::Read;
use std::path::Path;
use std::process::ExitCode;
use std::time::{Duration, Instant};
use verum_common::List;
#[cfg(feature = "dispatch_samples")]
use verum_vbc::interpreter::samples::{self, WindowMode};
use verum_vbc::{
    Value, VbcModule, compression,
    format::CompressionAlgorithm,
    interpreter::{Heap, HeapStats, InterpreterConfig, InterpreterImage},
    module::{EntryMain, FunctionId},
};

#[path = "measure_project_image/profile.rs"]
mod profile;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
const USAGE: &str = "usage: measure_project_image [--profile-sites NEW_FILE | --discard-image-facts | --entries N | --entry-dirs ABS_DIR ABS_DIR ...] COG.vbc BLAKE3_HEX VBC_LEN DECODED_LEN (QUALIFIED_MAIN | @script)";
const MAX_BYTES: u32 = 64 * 1024 * 1024;
const MAX_INSTRUCTIONS: u64 = 1_000_000_000;
const TIMEOUT_MS: u64 = 300_000;

// Read at phase boundaries only. In particular, sampling must never change
// dispatch, guest clocks, instruction budgets or the timer inside a call.
#[cfg(any(
    target_os = "linux",
    target_os = "android",
    target_vendor = "apple",
    target_os = "freebsd"
))]
fn process_cpu() -> Option<Duration> {
    let mut ts = std::mem::MaybeUninit::<libc::timespec>::uninit();
    // SAFETY: the output pointer addresses one writable timespec.
    if unsafe { libc::clock_gettime(libc::CLOCK_PROCESS_CPUTIME_ID, ts.as_mut_ptr()) } != 0 {
        return None;
    }
    // SAFETY: clock_gettime initialized the output on success.
    let ts = unsafe { ts.assume_init() };
    Some(Duration::new(
        ts.tv_sec.try_into().ok()?,
        ts.tv_nsec.try_into().ok()?,
    ))
}

#[cfg(windows)]
fn process_cpu() -> Option<Duration> {
    use windows_sys::Win32::{
        Foundation::FILETIME,
        System::Threading::{GetCurrentProcess, GetProcessTimes},
    };
    let mut times = [FILETIME {
        dwLowDateTime: 0,
        dwHighDateTime: 0,
    }; 4];
    let [created, exited, kernel, user] = &mut times;
    // SAFETY: the pseudo-handle belongs to this process and each output
    // points to a distinct writable FILETIME.
    if unsafe { GetProcessTimes(GetCurrentProcess(), created, exited, kernel, user) } == 0 {
        return None;
    }
    let ticks = |t: &FILETIME| (u64::from(t.dwHighDateTime) << 32) | u64::from(t.dwLowDateTime);
    Some(Duration::from_nanos(
        ticks(kernel).checked_add(ticks(user))?.checked_mul(100)?,
    ))
}

#[cfg(not(any(
    windows,
    target_os = "linux",
    target_os = "android",
    target_vendor = "apple",
    target_os = "freebsd"
)))]
fn process_cpu() -> Option<Duration> {
    None
}

fn cpu_ns(start: Option<Duration>, end: Option<Duration>) -> Option<u128> {
    Some(end?.checked_sub(start?)?.as_nanos())
}

#[derive(Clone, Copy)]
struct Mark {
    wall: Instant,
    cpu: Option<Duration>,
}

impl Mark {
    fn now() -> Self {
        Self {
            wall: Instant::now(),
            cpu: process_cpu(),
        }
    }

    fn interval(self, end: Self) -> serde_json::Value {
        serde_json::json!({
            "elapsed_ns": end.wall.duration_since(self.wall).as_nanos(),
            "cpu_ns": cpu_ns(self.cpu, end.cpu),
        })
    }
}

// Copy only counters at the existing phase boundary. Allocate JSON after timing.
struct HeapSnapshot {
    allocated: usize,
    object_count: usize,
    stats: HeapStats,
}

impl HeapSnapshot {
    fn capture(heap: &Heap) -> Self {
        Self {
            allocated: heap.allocated(),
            object_count: heap.object_count(),
            stats: heap.stats().clone(),
        }
    }

    fn json(&self) -> serde_json::Value {
        serde_json::json!({
            "allocated": self.allocated,
            "object_count": self.object_count,
            "total_allocs": self.stats.total_allocs,
            "elided_allocs": self.stats.elided_allocs,
            "elided_bytes": self.stats.elided_bytes,
            "published_allocs": self.stats.total_allocs - self.stats.elided_allocs,
            "published_bytes": self.stats.total_bytes - self.stats.elided_bytes,
            "total_frees": self.stats.total_frees,
            "total_bytes": self.stats.total_bytes,
            "peak_bytes": self.stats.peak_bytes,
            "collections": self.stats.collections,
            "cbgr_validations": self.stats.cbgr_validations,
            "cbgr_failures": self.stats.cbgr_failures,
            "generation_mismatches": self.stats.generation_mismatches,
            "epoch_violations": self.stats.epoch_violations,
        })
    }
}

struct DecodedPayload {
    image: InterpreterImage,
    verified: Mark,
    unpacked: Mark,
}

impl DecodedPayload {
    fn prepare(mut self, discard_image_facts: bool) -> (InterpreterImage, Mark) {
        // Keep the CLI ordering. Discarding facts first changes which
        // wrappers are synthesized and no longer controls for just the facts.
        self.image.prepare_dispatch();
        let prepared = Mark::now();
        let image = if discard_image_facts {
            InterpreterImage::from(self.image.module().clone())
        } else {
            self.image
        };
        (image, prepared)
    }
}

struct Payload {
    digest: blake3::Hash,
    stored: u32,
    decoded: u32,
}

impl Payload {
    fn read(&self, mut input: impl Read) -> Result<DecodedPayload> {
        if !(5..=MAX_BYTES).contains(&self.stored) || !(1..=MAX_BYTES).contains(&self.decoded) {
            return Err("image lengths outside the allowed range (64 MiB maximum)".into());
        }
        let mut bytes = List::from_elem(0_u8, self.stored as usize);
        input
            .read_exact(bytes.as_mut_slice())
            .map_err(|e| format!("reading image: {e}"))?;
        if input.read(&mut [0])? != 0 {
            return Err("image is longer than vbc_len".into());
        }
        if blake3::hash(bytes.as_slice()) != self.digest {
            return Err("image BLAKE3 digest mismatch".into());
        }
        // LZ4 allocates from its own prefix before checking the decoded size.
        if !bytes.starts_with(&self.decoded.to_le_bytes()) {
            return Err("LZ4 prefix does not match decoded_len".into());
        }
        let verified = Mark::now();
        let data =
            compression::decompress(bytes.as_slice(), CompressionAlgorithm::Lz4, self.decoded)?;
        let unpacked = Mark::now();
        Ok(DecodedPayload {
            image: InterpreterImage::decode_cache(&data)?,
            verified,
            unpacked,
        })
    }
}

fn entry_point(image: &VbcModule, name: &str) -> Result<FunctionId> {
    // An explicit selector also permits ordinary callables in the library.
    // This experiment is confined to the project's named application main.
    let script = name == "@script";
    if !script && (!name.ends_with(".main") || name.split('.').any(str::is_empty)) {
        return Err("expected a fully qualified name ending in .main".into());
    }
    let EntryMain::Unique { index } = image.entry_main_for((!script).then_some(name)) else {
        return Err(format!("missing or ambiguous entry {name:?}").into());
    };
    let id = FunctionId(u32::try_from(index)?);
    let entry = &image.functions[index];
    if script {
        let actual = image
            .get_string(entry.name)
            .ok_or("missing script entry name")?;
        if actual != "main"
            && actual != "__verum_script_main"
            && !actual.ends_with(".__verum_script_main")
        {
            return Err("supply a qualified entry for a project image".into());
        }
    }
    if entry.id != id || entry.arity() != 0 {
        return Err(format!("expected a zero-argument entry at function #{index}").into());
    }
    Ok(id)
}

fn successful(value: Value) -> bool {
    // try_as_i64 checks that the slot exists but narrows boxed wide integers.
    // Use the full register bits to distinguish zero from e.g. 2^64.
    value.is_unit() || (value.try_as_i64().is_some() && value.as_i128_raw() == 0)
}

struct Replay<'a> {
    profile: Option<&'a Path>,
    dirs: &'a [std::ffi::OsString],
    discard_image_facts: bool,
    entries: u16,
    payload: &'a [std::ffi::OsString],
}

fn arguments(args: &[std::ffi::OsString]) -> Result<Replay<'_>> {
    let (options, payload) = args.split_at(args.len().checked_sub(5).ok_or(USAGE)?);
    if payload[0] == "--entry-dirs"
        || payload[0] == "--entries"
        || payload[0] == "--profile-sites"
        || payload[0] == "--discard-image-facts"
    {
        return Err(USAGE.into());
    }
    let mut dirs = &options[..0];
    let (profile, entries, discard_image_facts) = match options {
        [flag, paths @ ..] if flag == "--entry-dirs" => {
            if !(2..=256).contains(&paths.len())
                || paths.iter().any(|p| !Path::new(p).is_absolute())
            {
                return Err(USAGE.into());
            }
            dirs = paths;
            (None, paths.len() as u16, false)
        }
        [] => (None, 1, false),
        [flag] if flag == "--discard-image-facts" => (None, 1, true),
        [flag, file] if flag == "--profile-sites" && !file.is_empty() => {
            (Some(Path::new(file)), 1, false)
        }
        [flag, count] if flag == "--entries" => {
            let n = count
                .to_str()
                .and_then(|s| s.parse::<u16>().ok())
                .filter(|n| (1..=256).contains(n))
                .ok_or(USAGE)?;
            (None, n, false)
        }
        _ => return Err(USAGE.into()),
    };
    Ok(Replay {
        profile,
        dirs,
        discard_image_facts,
        entries,
        payload,
    })
}

// The VM fuel counter and polling cadence are cumulative. Give each entry
// exactly the same budget as a single replay (including the cost of ctors).
// Never zero the instruction counter or carry unused fuel across entries.
fn entry_limit(ctor_steps: u64, previous: u64) -> Result<u64> {
    let remaining = MAX_INSTRUCTIONS
        .checked_sub(ctor_steps)
        .ok_or("constructor instruction limit exceeded")?;
    previous
        .checked_add(remaining)
        .filter(|limit| previous >= ctor_steps && *limit != 0)
        .ok_or_else(|| "invalid cumulative instruction count".into())
}

fn measure() -> Result<()> {
    let args: List<_> = std::env::args_os().skip(1).collect();
    #[cfg(feature = "dispatch_samples")]
    let (args, sampling) = match args.as_slice() {
        [flag, period, seed, rest @ ..] if flag == "--sample-dispatch" => {
            let period = period.to_str().ok_or(USAGE)?.parse::<u32>()?;
            let seed = seed.to_str().ok_or(USAGE)?.parse::<u64>()?;
            (rest, Some((period, seed, None)))
        }
        [flag, width, period, seed, mode, rest @ ..] if flag == "--sample-windows" => {
            let width = width.to_str().ok_or(USAGE)?.parse::<u16>()?;
            let period = period.to_str().ok_or(USAGE)?.parse::<u32>()?;
            let seed = seed.to_str().ok_or(USAGE)?.parse::<u64>()?;
            let mode = match mode.to_str() {
                Some("bounds") => WindowMode::Bounds,
                Some("composition") => WindowMode::Composition,
                _ => return Err("window mode must be bounds or composition".into()),
            };
            (rest, Some((period, seed, Some((width, mode)))))
        }
        args => (args, None),
    };
    #[cfg(not(feature = "dispatch_samples"))]
    let args = args.as_slice();
    let Replay {
        profile,
        dirs,
        discard_image_facts,
        entries,
        payload: args,
    } = arguments(args)?;
    for dir in dirs {
        if !Path::new(dir).is_dir() {
            return Err("entry fixture directory is unavailable".into());
        }
    }
    #[cfg(feature = "dispatch_samples")]
    if sampling.is_some() && profile.is_some() {
        return Err("dispatch sampling cannot be combined with debug site tracing".into());
    }
    let [path, digest, stored, decoded, name] = args else {
        return Err(USAGE.into());
    };
    if let Some(file) = profile
        && file.try_exists()?
    {
        return Err("profile output already exists".into());
    }
    let payload = Payload {
        digest: blake3::Hash::from_hex(digest.to_str().ok_or(USAGE)?)?,
        stored: stored.to_str().ok_or(USAGE)?.parse()?,
        decoded: decoded.to_str().ok_or(USAGE)?.parse()?,
    };
    let name = name.to_str().ok_or(USAGE)?;
    let begin = Mark::now();
    let file = File::open(path)?;
    let meta = file.metadata()?;
    if !meta.is_file() || meta.len() != u64::from(payload.stored) {
        return Err("expected a regular file of exactly vbc_len bytes".into());
    }
    let payload_image = payload.read(file)?;
    let decoded = Mark::now();
    let (verified, unpacked) = (payload_image.verified, payload_image.unpacked);
    let (image, prepared) = payload_image.prepare(discard_image_facts);
    let entry = entry_point(image.module(), name)?;
    let mut vm = image.instantiate(InterpreterConfig {
        max_instructions: MAX_INSTRUCTIONS,
        timeout_ms: TIMEOUT_MS,
        ..InterpreterConfig::default()
    })?;
    let loaded = Mark::now();
    let profile = profile.map(|file| (file, vm.state.module.clone()));
    vm.run_global_ctors()
        .map_err(|e| format!("global initialization failed: {e}"))?;
    let ctor_steps = vm.state.global_instruction_count;
    let ctor_heap = HeapSnapshot::capture(&vm.state.heap);
    let ctor_tables = verum_vbc::value::ValueTableUsage::current_thread();
    #[cfg(feature = "heap_census")]
    let ctor_census = vm.state.heap.census();
    #[cfg(feature = "heap_census")]
    let ctor_cbgr = vm.state.cbgr_user_census();
    if let Some((file, image)) = profile {
        let summary = profile::record(&mut vm.state, &image, name, &payload, &ctor_heap, file)?;
        eprintln!("{summary}");
        return Ok(());
    }
    #[cfg(feature = "heap_census")]
    let ctor_shapes = vm.state.heap.registered_shapes()?;
    let ready = Mark::now();
    let mut previous_steps = ctor_steps;
    for invocation in 1..=entries {
        let slot = usize::from(invocation - 1);
        if let Some(dir) = dirs.get(slot) {
            std::env::set_current_dir(dir)?;
        }
        vm.state.config.max_instructions = entry_limit(ctor_steps, previous_steps)?;
        let start = if invocation == 1 && dirs.is_empty() {
            ready
        } else {
            Mark::now()
        };
        #[cfg(feature = "dispatch_samples")]
        let (result, samples) = if let Some((period, seed, windows)) = sampling {
            let seed = seed.wrapping_add(u64::from(invocation - 1));
            let run = || vm.execute_function(entry);
            let (result, samples) = match windows {
                Some((width, mode)) => samples::observe_windows(width, period, seed, mode, run),
                None => samples::observe(period, seed, run),
            }?;
            (result, Some(samples))
        } else {
            (vm.execute_function(entry), None)
        };
        #[cfg(not(feature = "dispatch_samples"))]
        let result = vm.execute_function(entry);
        let finished = Mark::now();
        #[cfg(feature = "dispatch_samples")]
        if let Some(samples) = &samples
            && !matches!(&result, Ok(value) if successful(*value))
        {
            eprintln!(
                "{}",
                serde_json::json!({
                    "payload_blake3": payload.digest.to_hex().as_str(),
                    "entry": name, "invocation": invocation, "failed": true,
                    "dispatch_samples": samples,
                })
            );
        }
        let value = result.map_err(|e| format!("entry {name:?} failed: {e}"))?;
        let entry_heap = HeapSnapshot::capture(&vm.state.heap);
        if !successful(value) {
            return Err("application must return unit or integer zero".into());
        }
        let steps = vm
            .state
            .global_instruction_count
            .checked_sub(previous_steps)
            .ok_or("instruction counter reset during execution")?;
        let summary = serde_json::json!({
            "payload_blake3": payload.digest.to_hex().as_str(),
            "retained_image_facts": !discard_image_facts,
            "vbc_len": payload.stored,
            "decoded_len": payload.decoded,
            "entry": name,
            "invocation": invocation,
            "entries": entries,
            "entry_index": entry.0,
            "max_instructions": MAX_INSTRUCTIONS,
            "cumulative_limit": vm.state.config.max_instructions,
            "timeout_ms_per_invocation": TIMEOUT_MS,
            "load_ns": loaded.wall.duration_since(begin.wall).as_nanos(),
            "load_cpu_ns": cpu_ns(begin.cpu, loaded.cpu),
            "load_phases": {
                "read_and_verify": begin.interval(verified),
                "decompress": verified.interval(unpacked),
                "decode_and_validate": unpacked.interval(decoded),
                "prepare_dispatch": decoded.interval(prepared),
                "entry_and_vm": prepared.interval(loaded),
            },
            "ctors_ns": ready.wall.duration_since(loaded.wall).as_nanos(),
            "execution_ns": finished.wall.duration_since(start.wall).as_nanos(),
            "ctors_cpu_ns": cpu_ns(loaded.cpu, ready.cpu),
            "execution_cpu_ns": cpu_ns(start.cpu, finished.cpu),
            "ctor_instructions": ctor_steps,
            "entry_instructions": steps,
            "vm_heap": {
                "after_ctors": ctor_heap.json(),
                "after_entry": entry_heap.json(),
            },
            "thread_value_tables": {
                "after_ctors": ctor_tables,
                "after_entry": verum_vbc::value::ValueTableUsage::current_thread(),
            },
        });
        #[cfg(feature = "heap_census")]
        let summary = {
            let mut summary = summary;
            summary["heap_census"] = serde_json::json!({
                "after_ctors": &ctor_census,
                "after_entry": vm.state.heap.census(),
            });
            summary["cbgr_user_census"] = serde_json::json!({
                "after_ctors": &ctor_cbgr,
                "after_entry": vm.state.cbgr_user_census(),
            });
            summary
        };
        #[cfg(feature = "heap_census")]
        let summary = {
            let mut summary = summary;
            let entry_shapes = vm.state.heap.registered_shapes()?;
            summary["registered_shapes"] = serde_json::json!({
                "header_bytes": verum_common::layout::OBJECT_HEADER_SIZE,
                "after_ctors": ctor_shapes.as_slice(),
                "after_entry": entry_shapes.as_slice(),
            });
            summary
        };
        #[cfg(feature = "dispatch_samples")]
        let summary = if let Some(samples) = samples {
            let mut summary = summary;
            summary["diagnostic"] = serde_json::json!("dispatch_samples");
            summary["dispatch_samples"] = serde_json::to_value(samples)?;
            summary
        } else {
            summary
        };
        if let Some(dir) = dirs.get(slot) {
            let mut summary = summary;
            let first = dirs[..slot]
                .iter()
                .position(|other| other == dir)
                .unwrap_or(slot);
            summary["fixture_slot"] = serde_json::json!(first);
            eprintln!("{summary}");
        } else {
            eprintln!("{summary}");
        }
        previous_steps = vm.state.global_instruction_count;
    }
    Ok(())
}

fn main() -> ExitCode {
    match measure() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("measure_project_image: {error}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
#[path = "../tests/examples/measure_project_image.rs"]
mod tests;
