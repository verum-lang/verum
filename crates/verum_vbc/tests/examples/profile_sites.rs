use super::super::arguments;
use super::*;
use std::ffi::OsString;
use verum_vbc::{
    Instruction, TypeId, TypeRef,
    bytecode::encode_instruction,
    interpreter::{InterpreterConfig, InterpreterImage},
    module::FunctionDescriptor,
    serialize::serialize_module,
};

fn image(status: i64) -> VbcModule {
    let mut m = VbcModule::new("sites".into());
    let mut f = FunctionDescriptor::new(m.intern_string("sites.main"));
    f.id = FunctionId(0);
    f.register_count = 1;
    f.return_type = TypeRef::Concrete(TypeId::INT);
    encode_instruction(
        &Instruction::LoadI {
            dst: Reg(0),
            value: status,
        },
        &mut m.bytecode,
    );
    encode_instruction(&Instruction::Ret { value: Reg(0) }, &mut m.bytecode);
    f.bytecode_length = m.bytecode.len() as u32;
    m.add_function(f);
    m.header.function_table_count = 1;
    m
}

fn run(status: i64, output: &Path, limit: u64, wrong_image: bool) -> Result<serde_json::Value> {
    let bytes = serialize_module(&image(status))?;
    let mut vm = InterpreterImage::decode(&bytes)?.instantiate(InterpreterConfig {
        max_instructions: limit,
        ..InterpreterConfig::default()
    })?;
    let state = &mut vm.state;
    let heap = HeapSnapshot::capture(&state.heap);
    let module = if wrong_image {
        Arc::new(image(status))
    } else {
        state.module.clone()
    };
    let payload = Payload {
        digest: blake3::hash(&bytes),
        stored: bytes.len() as u32,
        decoded: bytes.len() as u32,
    };
    record(state, &module, "sites.main", &payload, &heap, output)
}

#[test]
fn profiling_requires_an_explicit_output_and_all_normal_image_arguments() {
    let ordinary = ["cog", "digest", "5", "20", "a.main"].map(OsString::from);
    let mut flagged = List::from_iter(["--profile-sites", "out"].map(OsString::from));
    flagged.extend(ordinary.clone());
    let single = arguments(&ordinary).unwrap();
    assert_eq!(single.profile, None);
    assert_eq!(single.entries, 1);
    assert_eq!(single.payload, ordinary.as_slice());
    let profiled = arguments(&flagged).unwrap();
    assert_eq!(profiled.profile, Some(Path::new("out")));
    assert_eq!(profiled.entries, 1);
    assert_eq!(profiled.payload, ordinary.as_slice());
    assert!(arguments(&flagged.as_slice()[..5]).is_err());
    flagged[1] = OsString::new();
    assert!(arguments(&flagged).is_err());
}

#[test]
fn profile_counts_only_hooked_sites_and_keeps_the_wire_pc() {
    let directory = std::env::temp_dir().join(format!("verum-profile-{}", std::process::id()));
    std::fs::create_dir(&directory).unwrap();
    let path = directory.join("tiny.sites");
    let summary = run(0, &path, 10, false).unwrap();
    assert_eq!(summary["mode"], "profile-sites");
    assert_eq!(summary["entry_instructions"], 2);
    assert_eq!(summary["hooked"], 2);
    assert_eq!(summary["unobserved"], 0);
    assert_eq!(summary["active_functions"], 1);
    assert_eq!(summary["active_sites"], 2);
    assert!(summary.get("execution_ns").is_none() && summary.get("load_ns").is_none());
    let data = std::fs::read(&path).unwrap();
    assert_eq!(
        summary["sites_blake3"],
        blake3::hash(&data).to_hex().as_str()
    );
    let rows: List<serde_json::Value> = std::str::from_utf8(&data)
        .unwrap()
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    assert_eq!(rows.len(), 2);
    for (row, pc, opcode) in [(&rows[0], 0, "LoadI"), (&rows[1], 3, "Ret")] {
        let fields = row.as_array().unwrap();
        assert_eq!(fields.len(), 7);
        assert_eq!(
            serde_json::json!(&fields[..6]),
            serde_json::json!([0, "sites.main", 1, pc, 1, opcode])
        );
        assert!(fields[6].as_str().unwrap().starts_with(opcode));
    }
    // The CLI pre-check does not own the file. The actual write must still
    // refuse an existing destination after a successful entry.
    assert!(run(0, &path, 10, false).is_err());
    assert_eq!(std::fs::read(&path).unwrap(), data);
    std::fs::remove_file(&path).unwrap();
    for (status, limit, changed) in [(1, 10, false), (0, 1, false), (0, 10, true)] {
        assert!(run(status, &path, limit, changed).is_err());
        assert!(!path.exists());
    }
    std::fs::remove_dir(directory).unwrap();
}

#[test]
fn reject_bad_indices_operands_counter_exhaustion_and_inconsistent_totals() {
    let m = image(0);
    let id = FunctionId(0);
    let mut counts = Counts::new(&m).unwrap();
    assert!(counts.hit(&m, FunctionId(1), 0).is_err());
    assert!(counts.hit(&m, id, u32::MAX).is_err());
    counts.hit(&m, id, 1).unwrap();
    assert!(
        counts
            .report(&m, 1)
            .err()
            .unwrap()
            .to_string()
            .contains("inside an instruction")
    );
    let mut counts = Counts::new(&m).unwrap();
    counts.room = 1;
    assert!(counts.hit(&m, id, 0).is_err());
    let mut counts = Counts::new(&m).unwrap();
    counts.hit(&m, id, 0).unwrap();
    assert!(counts.report(&m, 0).is_err());
    assert_eq!(counts.report(&m, 3).unwrap().hooked, 1);
    counts.rows[0][0] = u32::MAX;
    assert!(counts.hit(&m, id, 0).is_err());
}
