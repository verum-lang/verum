use super::*;
use verum_vbc::{Instruction, bytecode::encode_instruction, module::FunctionDescriptor};

#[test]
fn heap_snapshots_preserve_live_counts_and_cumulative_validation_errors() {
    use verum_vbc::{TypeId, interpreter::OBJECT_HEADER_SIZE};

    let mut heap = Heap::new();
    let first = heap.alloc(TypeId::UNIT, 8).unwrap();
    let before = HeapSnapshot::capture(&heap);
    let second = heap.alloc(TypeId::UNIT, 16).unwrap();
    let (generation, epoch) = (second.generation(), second.epoch());
    heap.validate_reference(&second, generation, epoch).unwrap();
    assert!(
        heap.validate_reference(&second, generation + 1, epoch)
            .is_err()
    );
    assert!(
        heap.validate_reference(&second, generation, epoch + 1)
            .is_err()
    );
    // SAFETY: first is a unique live allocation of this heap.
    unsafe { heap.free(first) };
    let after = HeapSnapshot::capture(&heap);
    // SAFETY: second is still live and owned exclusively by this heap.
    unsafe { heap.free(second) };

    let initial = before.json();
    assert_eq!(initial["object_count"], 1);
    assert_eq!(initial["allocated"], OBJECT_HEADER_SIZE + 8);
    assert_eq!(initial["total_frees"], 0);
    assert_eq!(initial["cbgr_validations"], 0);
    assert_eq!(
        after.json(),
        serde_json::json!({
            "allocated": OBJECT_HEADER_SIZE + 16,
            "object_count": 1,
            "total_allocs": 2,
            "elided_allocs": 0,
            "elided_bytes": 0,
            "published_allocs": 2,
            "published_bytes": 2 * OBJECT_HEADER_SIZE + 24,
            "total_frees": 1,
            "total_bytes": 2 * OBJECT_HEADER_SIZE + 24,
            "peak_bytes": 2 * OBJECT_HEADER_SIZE + 24,
            "collections": 0,
            "cbgr_validations": 3,
            "cbgr_failures": 2,
            "generation_mismatches": 1,
            "epoch_violations": 1,
        })
    );
}

#[test]
fn cpu_intervals_distinguish_missing_or_reversed_readings_from_idle() {
    let a = Some(Duration::new(1, 999_999_990));
    let b = Some(Duration::new(2, 10));
    assert_eq!(cpu_ns(a, b), Some(20));
    assert_eq!(cpu_ns(a, a), Some(0));
    assert_eq!(cpu_ns(b, a), None);
    assert_eq!(cpu_ns(None, b), None);
    assert_eq!(cpu_ns(a, None), None);
    let start = process_cpu();
    let end = process_cpu();
    if start.is_some() && end.is_some() {
        assert!(cpu_ns(start, end).is_some());
    }
}

#[test]
fn adjacent_load_intervals_partition_both_clocks_without_inventing_cpu_time() {
    let origin = Instant::now();
    let mark = |wall, cpu| Mark {
        wall: origin + Duration::from_nanos(wall),
        cpu: Some(Duration::from_nanos(cpu)),
    };
    let (a, b, c) = (mark(0, 1), mark(18, 5), mark(23, 5));
    for key in ["elapsed_ns", "cpu_ns"] {
        let ticks = |lhs: Mark, rhs| lhs.interval(rhs)[key].as_u64().unwrap();
        assert_eq!(ticks(a, b) + ticks(b, c), ticks(a, c));
    }
    assert_eq!(b.interval(c)["cpu_ns"], 0);
    assert!(a.interval(Mark { cpu: None, ..b })["cpu_ns"].is_null());
    assert!(b.interval(mark(30, 3))["cpu_ns"].is_null());
}

fn payload(bytes: &[u8], decoded: u32) -> Payload {
    Payload {
        digest: blake3::hash(bytes),
        stored: bytes.len() as u32,
        decoded,
    }
}

fn add_entry(image: &mut VbcModule, name: &str) {
    let mut entry = FunctionDescriptor::new(image.intern_string(name));
    entry.id = FunctionId(image.functions.len() as u32);
    entry.bytecode_offset = image.bytecode.len() as u32;
    encode_instruction(&Instruction::RetV, &mut image.bytecode);
    entry.bytecode_length = image.bytecode.len() as u32 - entry.bytecode_offset;
    image.add_function(entry);
    image.header.function_table_count = image.functions.len() as u32;
}

#[test]
fn only_the_unique_qualified_main_may_be_selected() {
    let mut module = VbcModule::new("probe".into());
    add_entry(&mut module, "probe.helper");
    add_entry(&mut module, "probe.main");
    assert_eq!(entry_point(&module, "probe.main").unwrap(), FunctionId(1));
    assert!(entry_point(&module, "@script").is_err());
    for name in ["main", ".main", "probe.helper", "missing.main"] {
        assert!(entry_point(&module, name).is_err(), "{name}");
    }
    add_entry(&mut module, "probe.main");
    assert!(entry_point(&module, "probe.main").is_err());
}

#[test]
fn explicit_script_mode_follows_main_selection_and_refuses_ambiguity() {
    let mut module = VbcModule::new("script".into());
    add_entry(&mut module, "script.helper");
    assert!(entry_point(&module, "@script").is_err());
    add_entry(&mut module, "main");
    assert!(entry_point(&module, "main").is_err());
    assert_eq!(entry_point(&module, "@script").unwrap(), FunctionId(1));
    add_entry(&mut module, "script.__verum_script_main");
    assert_eq!(entry_point(&module, "@script").unwrap(), FunctionId(2));
    add_entry(&mut module, "__verum_script_main");
    assert!(entry_point(&module, "@script").is_err());
}

#[test]
fn size_digest_and_allocation_prefix_fail_closed_before_decompression() {
    // These are invalid compressed bytes. Assert the failing stage so a decoder
    // rejecting them later cannot mask the absence of one of the checks.
    let bytes = [0xff, 0xff, 0xff, 0xff, 1];
    let case = payload(&bytes, 1024);
    let reject = |payload: &Payload, input: &[u8], expected: &str| {
        let error = payload.read(input).err().expect("unexpectedly accepted");
        assert!(error.to_string().contains(expected), "{error}");
    };
    reject(&case, &bytes[..4], "reading image");
    reject(&case, &[0; 6], "longer than");
    reject(&case, &[0; 5], "digest mismatch");
    reject(&case, &bytes, "LZ4 prefix");
    for (stored, decoded) in [(4, 1), (5, 0), (MAX_BYTES + 1, 1), (5, MAX_BYTES + 1)] {
        reject(
            &Payload {
                stored,
                decoded,
                ..case
            },
            &bytes,
            "allowed range",
        );
    }
}

#[test]
fn only_unit_and_an_exact_integer_zero_are_successful() {
    assert!(successful(Value::unit()));
    assert!(successful(Value::from_i64(0)));
    assert!(successful(Value::from_u128(0)));
    assert!(!successful(Value::from_i64(-1)));
    assert!(!successful(Value::from_bool(false)));
    assert!(!successful(Value::from_u128(1 << 64)));
}

#[test]
fn correct_lz4_metadata_cannot_authorize_invalid_bytecode() {
    use verum_vbc::{
        compression::CompressionOptions,
        module::XMOD_CALL_ID_BAND_BASE,
        serialize::{serialize_interpreter_cache, serialize_module},
    };
    let mut image = VbcModule::new("probe".into());
    add_entry(&mut image, "probe.main");
    let general = serialize_module(&image).unwrap();
    let eq = image.intern_string("core.base.primitives.eq");
    image
        .external_function_names
        .push((FunctionId(XMOD_CALL_ID_BAND_BASE), eq));
    let bytes = serialize_interpreter_cache(&mut image).unwrap();
    let load = |data: &[u8]| {
        let options = CompressionOptions {
            min_size: 0,
            ..CompressionOptions::lz4()
        };
        let (packed, _) = compression::compress(data, &options).unwrap().unwrap();
        payload(&packed, data.len() as u32).read(&packed[..])
    };
    for discard in [false, true] {
        let (loaded, _) = load(&bytes).unwrap().prepare(discard);
        assert_eq!(
            loaded.module().resolve_band_id(XMOD_CALL_ID_BAND_BASE),
            Some(FunctionId(1))
        );
        let entry = entry_point(loaded.module(), "probe.main").unwrap();
        let mut vm = loaded.instantiate(InterpreterConfig::default()).unwrap();
        assert!(vm.execute_function(entry).unwrap().is_unit());
    }
    assert!(load(&general).is_err());
    assert!(load(&[0; 1024]).is_err());
}

#[test]
fn repeat_count_is_bounded_and_isolated_from_profiling() {
    let args = |options: &[&str]| -> List<std::ffi::OsString> {
        options
            .iter()
            .copied()
            .chain(["file", "hash", "1", "2", "module.main"])
            .map(Into::into)
            .collect()
    };
    assert_eq!(arguments(&args(&[])).unwrap().entries, 1);
    assert!(!arguments(&args(&[])).unwrap().discard_image_facts);
    let control = args(&["--discard-image-facts"]);
    let replay = arguments(&control).unwrap();
    assert!(replay.discard_image_facts);
    assert_eq!(replay.entries, 1);
    assert!(replay.profile.is_none());
    assert_eq!(replay.payload, args(&[]).as_slice());
    assert!(arguments(&control.as_slice()[..5]).is_err());
    assert!(arguments(&args(&["--discard-image-facts", "--entries", "2"])).is_err());
    assert!(arguments(&args(&["--discard-image-facts", "--profile-sites", "file"])).is_err());
    assert_eq!(
        arguments(&args(&["--entries", "256"])).unwrap().entries,
        256
    );
    for count in ["", "0", "257", "-1", "65537"] {
        assert!(arguments(&args(&["--entries", count])).is_err());
    }
    assert!(arguments(&args(&["--entries", "2", "--profile-sites", "a"])).is_err());
    assert!(arguments(&args(&["--profile-sites", "a", "--entries", "2"])).is_err());
    assert!(arguments(&[]).is_err());
}

#[test]
fn changing_inputs_use_a_bounded_exclusive_directory_schedule() {
    use std::ffi::OsString;
    let dir = std::env::current_dir().unwrap().into_os_string();
    let args = |n| {
        std::iter::once(OsString::from("--entry-dirs"))
            .chain(std::iter::repeat_n(dir.clone(), n))
            .chain(["file", "hash", "1", "2", "@script"].map(OsString::from))
            .collect::<List<_>>()
    };
    for n in [2, 3, 256] {
        let input = args(n);
        let replay = arguments(&input).unwrap();
        assert_eq!(usize::from(replay.entries), n);
        assert_eq!(replay.dirs.len(), n);
        assert_eq!(replay.payload[0], "file");
    }
    for n in [0, 1, 257] {
        assert!(arguments(&args(n)).is_err());
    }
    for bad in ["", "relative", "--entries", "--profile-sites"] {
        let mut input = args(2);
        input[2] = bad.into();
        assert!(arguments(&input).is_err());
    }
}

#[test]
fn new_entries_get_one_budget_without_an_instruction_clock_reset() {
    assert_eq!(entry_limit(12, 12).unwrap(), MAX_INSTRUCTIONS);
    assert_eq!(entry_limit(12, 42).unwrap(), MAX_INSTRUCTIONS + 30);
    assert_eq!(
        entry_limit(MAX_INSTRUCTIONS, MAX_INSTRUCTIONS).unwrap(),
        MAX_INSTRUCTIONS
    );
    assert!(entry_limit(13, 12).is_err());
    assert!(entry_limit(MAX_INSTRUCTIONS + 1, MAX_INSTRUCTIONS + 1).is_err());
    assert!(entry_limit(1, u64::MAX).is_err());
}
