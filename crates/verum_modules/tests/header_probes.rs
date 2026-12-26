//! Header diagnostics can depend on paths outside the discovered source list.
use std::{fs, path::Path};
use tempfile::TempDir;
use verum_ast::FileId;
use verum_common::List;
use verum_fast_parser::VerumParser;
use verum_lexer::Lexer;
use verum_modules::loader::{
    HeaderProbe::{self, Exists, IsDir},
    validate_module_headers_against_filesystem, validate_module_headers_observed,
};

fn check(root: &Path, file: &str, source: &str, probes: &[(&str, HeaderProbe)], codes: &[&str]) {
    let file = root.join(file);
    fs::write(&file, source).unwrap();
    let id = FileId::dummy();
    let ast = VerumParser::new()
        .parse_module(Lexer::new(source, id), id)
        .unwrap();
    let mut seen = List::new();
    let warnings = validate_module_headers_observed(&file, &ast, |path, probe| {
        seen.push((path.to_owned(), probe));
    });
    assert_eq!(seen.len(), probes.len(), "{seen:?}");
    for ((path, probe), (expected_path, expected_probe)) in seen.iter().zip(probes) {
        assert_eq!(path, &root.join(expected_path));
        assert_eq!(probe, expected_probe);
    }
    assert_eq!(
        warnings,
        validate_module_headers_against_filesystem(&file, &ast)
    );
    assert!(
        warnings
            .iter()
            .map(|warning| warning.code())
            .eq(codes.iter().copied())
    );
}

#[test]
fn forward_declarations_stop_at_the_first_match() {
    let temp = TempDir::new().unwrap();
    let root = temp.path();
    let source = "module notice; public module sensor;";
    fs::create_dir(root.join("notice")).unwrap();
    fs::write(root.join("notice/sensor.vr"), "").unwrap();
    check(
        root,
        "notice.vr",
        source,
        &[
            ("sensor.vr", Exists(false)),
            ("sensor/mod.vr", Exists(false)),
            ("notice/sensor.vr", Exists(true)),
        ],
        &[],
    );
    fs::write(root.join("sensor.vr"), "").unwrap();
    check(
        root,
        "notice.vr",
        source,
        &[("sensor.vr", Exists(true))],
        &[],
    );
}

#[test]
fn inline_headers_distinguish_absence_files_and_empty_directories() {
    let temp = TempDir::new().unwrap();
    let root = temp.path();
    let source = "public module tools {}";
    check(
        root,
        "notice.vr",
        source,
        &[("tools", Exists(false)), ("notice/tools", Exists(false))],
        &[],
    );
    fs::write(root.join("tools"), "").unwrap();
    fs::create_dir_all(root.join("notice/tools")).unwrap();
    let overlap = ["E_MODULE_INLINE_FILESYSTEM_OVERLAP"];
    check(
        root,
        "notice.vr",
        source,
        &[
            ("tools", Exists(true)),
            ("tools", IsDir(false)),
            ("notice/tools", Exists(true)),
            ("notice/tools", IsDir(true)),
        ],
        &overlap,
    );
    fs::remove_file(root.join("tools")).unwrap();
    fs::create_dir(root.join("tools")).unwrap();
    check(
        root,
        "notice.vr",
        source,
        &[("tools", Exists(true)), ("tools", IsDir(true))],
        &overlap,
    );
}

#[cfg(unix)]
#[test]
fn missing_parent_directory_and_symlink_loop_have_distinct_evidence() {
    let temp = TempDir::new().unwrap();
    let root = temp.path();
    fs::write(root.join("sensor"), "").unwrap();
    std::os::unix::fs::symlink("sensor.vr", root.join("sensor.vr")).unwrap();
    check(
        root,
        "mod.vr",
        "public module sensor;",
        &[
            ("sensor.vr", HeaderProbe::Unknown),
            ("sensor/mod.vr", Exists(false)),
        ],
        &["E_MODULE_HEADER_FORWARD_DECL_NO_SOURCE"],
    );
}
