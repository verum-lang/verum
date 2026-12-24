//! All inspection modes must decode actual archive members before examining them.
use serde_json::{Value, json};
use std::path::Path;
use std::process::{Command, Output};
use verum_vbc::{
    VbcModule,
    archive::{ArchiveBuilder, write_archive_to_file},
    bytecode::encode_instruction,
    instruction::{Instruction, Reg},
    module::FunctionDescriptor,
};

fn inspect(path: &Path, option: &str, value: &str) -> Output {
    Command::new(env!("CARGO_BIN_EXE_verum"))
        .arg("vbc-version")
        .arg(path)
        .args([option, value])
        .env("NO_COLOR", "1")
        .current_dir(path.parent().unwrap())
        .output()
        .expect("run archive inspection")
}

fn add_function(builder: &mut ArchiveBuilder, owner: &str, name: &str) -> u32 {
    let mut module = VbcModule::new(owner.into());
    let id = module.intern_string(name);
    let mut function = FunctionDescriptor::new(id);
    function.register_count = 1;
    function.has_source_body = true;
    encode_instruction(
        &Instruction::LoadI {
            dst: Reg(0),
            value: 37,
        },
        &mut module.bytecode,
    );
    encode_instruction(&Instruction::Ret { value: Reg(0) }, &mut module.bytecode);
    function.bytecode_length = module.bytecode.len() as u32;
    module.add_function(function);
    builder.add_module(owner, &module, &[]).unwrap();
    id.0
}

#[test]
fn inspection_preserves_bodies_and_module_local_strings_across_compression() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("inspect.vbca");
    for mut builder in [
        ArchiveBuilder::new(),
        ArchiveBuilder::new().with_compression(),
    ] {
        let id = add_function(&mut builder, "one", "one.first");
        assert_eq!(add_function(&mut builder, "two", "two.second"), id);
        write_archive_to_file(&builder.finish(), &path).unwrap();

        let dump = inspect(&path, "--dump-fn", "two.second");
        assert!(dump.status.success(), "{dump:?}");
        let body = std::str::from_utf8(&dump.stdout).unwrap();
        assert!(
            body.contains("two.second") && body.contains("LOAD_I") && body.contains("r0, 37"),
            "{body}"
        );
        assert!(!body.contains("one.first"), "{body}");

        let strings = inspect(&path, "--string", &id.to_string());
        assert!(strings.status.success(), "{strings:?}");
        let names = std::str::from_utf8(&strings.stdout).unwrap();
        assert!(
            names.contains("one.first") && names.contains("two.second"),
            "{names}"
        );
    }
}

#[test]
fn a_bad_member_fails_all_queries_even_after_a_match() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("incomplete.vbca");
    let mut builder = ArchiveBuilder::new().with_compression();
    let id = add_function(&mut builder, "one", "one.first").to_string();
    builder
        .add_module_data("broken", b"truncated".to_vec(), &[])
        .unwrap();
    write_archive_to_file(&builder.finish(), &path).unwrap();
    for (option, value) in [
        ("--dump-fn", "one.first"),
        ("--string", id.as_str()),
        ("--find-strings", "first"),
    ] {
        let output = inspect(&path, option, value);
        assert!(!output.status.success(), "{output:?}");
        let error = std::str::from_utf8(&output.stderr).unwrap();
        assert!(error.contains("cannot decode module broken"), "{error}");
        if option == "--find-strings" {
            assert!(output.stdout.is_empty(), "partial report: {output:?}");
        }
    }
}

#[test]
fn search_includes_unreferenced_diagnostics_and_counts_every_string_in_every_module() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("pools.vbca");
    let marker = "compiled to panic-stub:";
    let diagnostic = format!("[lenient] two.Helper.apply {marker} bad argument\nexpected \"Ω\"");
    for mut builder in [
        ArchiveBuilder::stdlib(),
        ArchiveBuilder::stdlib().with_compression(),
    ] {
        let mut one = VbcModule::new("one".into());
        one.intern_string("ordinary text");
        let mut two = VbcModule::new("two".into());
        let id = two.intern_string(&diagnostic);
        // Force actual compression of the member carrying the diagnostic.
        two.intern_string(&"x".repeat(8192));
        let count = one.strings.len() + two.strings.len();
        builder.add_module("one", &one, &[]).unwrap();
        builder.add_module("two", &two, &[]).unwrap();
        let archive = builder.finish();
        assert_eq!(
            archive.get_module_data(1).unwrap().len() < 8192,
            archive.is_compressed()
        );
        write_archive_to_file(&archive, &path).unwrap();

        let found = inspect(&path, "--find-strings", marker);
        assert!(found.status.success(), "{found:?}");
        let report: Value = serde_json::from_slice(&found.stdout).unwrap();
        assert_eq!(
            report,
            json!({
                "archive_blake3": blake3::hash(&std::fs::read(&path).unwrap()).to_hex().as_str(),
                "is_stdlib": true,
                "module_count": 2,
                "modules_scanned": 2,
                "string_count": count,
                "match_count": 1,
                "matches": [{"module": "two", "id": id.0, "text": diagnostic}],
            })
        );
        let absent = inspect(&path, "--find-strings", "absent");
        assert!(absent.status.success(), "{absent:?}");
        let report: Value = serde_json::from_slice(&absent.stdout).unwrap();
        assert_eq!(report["matches"], json!([]));
        assert_eq!(report["match_count"], 0);
        assert_eq!(report["string_count"], count);
    }
}

#[test]
fn conflicting_queries_fail_before_opening_the_archive() {
    let queries: &[&[&str]] = &[
        &["--raw"],
        &["--dump-fn", "main"],
        &["--string", "0"],
        &["--find-strings", "main"],
    ];
    for (index, query) in queries.iter().enumerate() {
        for other in &queries[index + 1..] {
            let output = Command::new(env!("CARGO_BIN_EXE_verum"))
                .args(["vbc-version", "unused.vbca"])
                .args(*query)
                .args(*other)
                .env("NO_COLOR", "1")
                .output()
                .unwrap();
            assert_eq!(output.status.code(), Some(2), "{output:?}");
            let error = std::str::from_utf8(&output.stderr).unwrap();
            assert!(
                error.contains(query[0]) && error.contains(other[0]),
                "{error}"
            );
        }
    }
}

#[test]
fn disassembly_rejects_only_the_selected_invalid_body_with_its_owner_and_range() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("bad-body.vbca");
    for (length, explanation) in [
        (1, "(body starts at 1): invalid opcode: 0xff"),
        (2, "range 1..3 outside a 2-byte section"),
    ] {
        let mut builder = ArchiveBuilder::new().with_compression();
        add_function(&mut builder, "one", "one.first");
        let mut module = VbcModule::new("two".into());
        let mut function = FunctionDescriptor::new(module.intern_string("two.second"));
        module.bytecode.extend([0, 0xff]);
        function.has_source_body = true;
        function.bytecode_offset = 1;
        function.bytecode_length = length;
        module.add_function(function);
        builder.add_module("two", &module, &[]).unwrap();
        write_archive_to_file(&builder.finish(), &path).unwrap();

        let good = inspect(&path, "--dump-fn", "one.first");
        assert!(good.status.success(), "{good:?}");
        let bad = inspect(&path, "--dump-fn", "two.second");
        assert!(!bad.status.success(), "{bad:?}");
        let error = std::str::from_utf8(&bad.stderr).unwrap();
        assert!(error.contains("module two, function two.second"), "{error}");
        assert!(error.contains(explanation), "{error}");
        for (flag, value) in [("--string", "0"), ("--find-strings", "one.first")] {
            let output = inspect(&path, flag, value);
            assert!(!output.status.success(), "{output:?}");
            let error = std::str::from_utf8(&output.stderr).unwrap();
            assert!(error.contains("cannot decode module two"), "{error}");
        }
    }
}
