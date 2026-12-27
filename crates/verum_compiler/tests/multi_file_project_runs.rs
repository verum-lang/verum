//! T0881 — a project's own modules resolve through the RUN path, not
//! only through `check`.
//!
//! A two-file program reported 0 errors under `verum check` and
//! "E402: module `demo.helper` not found" under `verum run`. One source,
//! two commands, two verdicts — and the run path is the one every script
//! and every example in the documentation uses.
//!
//! Three separate causes had to be removed, each hidden by the one in
//! front of it:
//!
//!   1. the module root came from the DIRECTORY NAME rather than the cog
//!      name, so a project in a directory called `projC` registered
//!      `projC.helper` for a file declaring `module demo.helper;` —
//!      invisible for `core/`, where the two coincide;
//!   2. a `src/` directory became a module SEGMENT (`demo.src.helper`),
//!      likewise invisible for `core/`, which has no `src`;
//!   3. the entry-point search accepted a METHOD named `main`
//!      (`EnvTaskId.main` from the standard library), so a program with
//!      exactly one entry point was refused as ambiguous.
//!
//! This test builds real projects in a temp directory and checks the
//! module paths the loader derives, which is the fact all three causes
//! are about. Running them end to end belongs to the CLI suites; what is
//! pinned here is the derivation, because that is what silently produced
//! a name nobody spells.

use std::path::{Path, PathBuf};

fn write(path: &Path, body: &str) {
    if let Some(parent) = path.parent() {
        std::fs::create_dir_all(parent).expect("create project dir");
    }
    std::fs::write(path, body).expect("write project file");
}

/// Build a project whose directory name deliberately DIFFERS from its
/// cog name, and return its root.
fn scaffold(dir_name: &str, cog_name: &str, use_src: bool) -> PathBuf {
    let root = std::env::temp_dir()
        .join("verum-multi-file-project-test")
        .join(dir_name);
    let _ = std::fs::remove_dir_all(&root);

    write(
        &root.join("verum.toml"),
        &format!("[cog]\nname = \"{cog_name}\"\nversion = \"0.1.0\"\nedition = \"2026\"\n"),
    );
    // The loader treats a directory as a project only when a `mod.vr`
    // sits beside the manifest.
    write(&root.join("mod.vr"), "module demo;\n");

    let src = if use_src { root.join("src") } else { root.clone() };
    write(
        &src.join("helper.vr"),
        "module demo.helper;\npublic fn answer() -> Int { 42 }\n",
    );
    write(
        &src.join("main.vr"),
        "module demo.main;\nmount demo.helper.{answer};\nfn main() { print(f\"answer={answer()}\"); }\n",
    );
    root
}

/// The module paths the loader derives for a project, as the pipeline
/// would register them.
fn derived_module_paths(root: &Path, use_src: bool) -> Vec<String> {
    use verum_compiler::{CompilationPipeline, CompilerOptions, Session};

    let entry = if use_src {
        root.join("src").join("main.vr")
    } else {
        root.join("main.vr")
    };
    let options = CompilerOptions {
        input: entry,
        output: std::env::temp_dir().join("verum-multi-file-project-out"),
        ..Default::default()
    };
    let mut session = Session::new(options);
    let mut pipeline = CompilationPipeline::new(&mut session);
    pipeline
        .load_project_modules_for_testing()
        .expect("project load should not error");
    let mut paths = pipeline.loaded_project_module_paths_for_testing();
    paths.sort();
    paths
}

#[test]
fn the_module_root_is_the_cog_name_not_the_directory_name() {
    // Directory `checkout-dir-name` vs cog `demo`: the declarations in
    // the files say `demo.*`, and that is what must be registered.
    let root = scaffold("checkout-dir-name", "demo", false);
    let paths = derived_module_paths(&root, false);
    assert!(
        paths.iter().any(|p| p == "demo.helper"),
        "expected `demo.helper` among the registered paths, got {paths:?}"
    );
    assert!(
        !paths.iter().any(|p| p.starts_with("checkout-dir-name")),
        "the checkout directory name must not appear in a module path: {paths:?}"
    );
}

#[test]
fn a_hyphenated_cog_name_becomes_an_identifier() {
    // Manifests carry hyphens; module paths are dotted identifiers.
    let root = scaffold("hyphen-dir", "verum-registry", false);
    let paths = derived_module_paths(&root, false);
    assert!(
        paths.iter().any(|p| p == "verum_registry.helper"),
        "expected `verum_registry.helper`, got {paths:?}"
    );
}

#[test]
fn src_is_a_source_root_not_a_module_segment() {
    let root = scaffold("src-layout", "demo", true);
    let paths = derived_module_paths(&root, true);
    assert!(
        paths.iter().any(|p| p == "demo.helper"),
        "expected `demo.helper`, got {paths:?}"
    );
    assert!(
        !paths.iter().any(|p| p.contains(".src.")),
        "`src` is the source root and must not become a module segment: {paths:?}"
    );
}

/// `verum check` derives the SAME module paths as the run path.
///
/// It used to derive them from the file path alone — `src/helper.vr`
/// became `helper` — while the run path derived `demo.helper` from the
/// cog name. So a `mount demo.helper.{…}` under `verum check` resolved
/// against a registry that had never heard that name. The two
/// derivations are now one carrier; this pins that they agree.
#[test]
fn the_check_path_derives_the_same_module_paths() {
    use verum_compiler::{CompilationPipeline, CompilerOptions, Session};

    let root = scaffold("check-path-parity", "demo", true);
    let options = CompilerOptions {
        input: root.join("src"),
        output: std::env::temp_dir().join("verum-check-parity-out"),
        ..Default::default()
    };
    let mut session = Session::new(options);
    let mut pipeline = CompilationPipeline::new_check(&mut session);
    pipeline.check_project().expect("check_project should complete");

    let mut paths: Vec<String> = pipeline
        .loaded_modules_for_testing()
        .into_iter()
        .map(|(p, _)| p)
        .filter(|p| !p.starts_with("core"))
        .collect();
    paths.sort();

    assert!(
        paths.iter().any(|p| p == "demo.helper"),
        "the check path must register `demo.helper`, the name the file \
         declares and every mount spells; got {paths:?}"
    );
    assert!(
        !paths.iter().any(|p| p == "helper" || p.contains(".src.")),
        "neither the bare file stem nor a `src` segment may appear: {paths:?}"
    );
}

/// The negative pole. Without it, a derivation that answered
/// `demo.helper` for everything would pass every assertion above.
#[test]
fn a_nested_directory_is_still_a_module_segment() {
    let root = scaffold("nested-layout", "demo", true);
    write(
        &root.join("src").join("protocol").join("authority.vr"),
        "module demo.protocol.authority;\npublic fn who() -> Int { 1 }\n",
    );
    let paths = derived_module_paths(&root, true);
    assert!(
        paths.iter().any(|p| p == "demo.protocol.authority"),
        "a real subdirectory MUST contribute its segment: {paths:?}"
    );
}

#[test]
fn a_root_module_does_not_pull_tests_and_examples_into_src() {
    let root = scaffold("source-tree-boundary", "demo", true);
    write(
        &root.join("tests/negative.vr"),
        "module demo.tests.negative; fn main() { missing(); }",
    );
    write(
        &root.join("examples/other.vr"),
        "module demo.examples.other; fn main() { missing(); }",
    );
    write(
        &root.join("src/nested/helper.vr"),
        "module demo.nested.helper; public fn value() -> Int { 7 }",
    );
    let paths = derived_module_paths(&root, true);
    assert_eq!(paths, ["demo", "demo.helper", "demo.nested.helper"]);
}

#[test]
fn a_nested_source_entry_keeps_the_source_tree_boundary() {
    use verum_compiler::{CompilationPipeline, CompilerOptions, Session};
    let root = scaffold("nested-source-entry", "demo", true);
    std::fs::remove_file(root.join("mod.vr")).unwrap();
    write(
        &root.join("src/bin/main.vr"),
        "module demo.bin.main; mount demo.helper.answer; fn main() { answer(); }",
    );
    write(
        &root.join("tests/negative.vr"),
        "module demo.tests.negative; fn main() { missing(); }",
    );
    let mut session = Session::new(CompilerOptions {
        input: root.join("src/bin/main.vr"),
        ..Default::default()
    });
    let mut pipeline = CompilationPipeline::new(&mut session);
    pipeline.load_project_modules_for_testing().unwrap();
    let mut paths = pipeline.loaded_project_module_paths_for_testing();
    paths.sort();
    assert_eq!(paths, ["demo.helper", "demo.main"]);
}

#[test]
fn flat_packages_keep_test_entries_out_of_the_application() {
    let root = scaffold("separate-test-roots", "demo", false);
    for subdir in ["tests", "core-tests"] {
        write(&root.join(subdir).join("nested/example.vr"), "fn main() { panic(\"test\"); }");
    }
    write(&root.join("util/tests/value.vr"), "module demo.util.tests.value;");
    let paths = derived_module_paths(&root, false);
    assert_eq!(paths, ["demo", "demo.helper", "demo.util.tests.value"]);
    std::fs::remove_file(root.join("mod.vr")).unwrap();
    assert_eq!(derived_module_paths(&root, false), ["demo.helper", "demo.util.tests.value"]);
}

#[test]
fn selecting_a_test_without_a_source_root_does_not_import_its_neighbours() {
    use verum_compiler::{CompilationPipeline, CompilerOptions, Session};
    let root = scaffold("independent-test-entry", "demo", false);
    std::fs::remove_file(root.join("mod.vr")).unwrap();
    for subdir in ["tests", "core-tests"] {
        let input = root.join(subdir).join("one.vr");
        write(&input, "fn main() {}");
        write(&input.with_file_name("two.vr"), "fn main() {}");
        let mut session = Session::new(CompilerOptions { input, ..Default::default() });
        let mut pipeline = CompilationPipeline::new(&mut session);
        pipeline.load_project_modules_for_testing().unwrap();
        assert!(pipeline.loaded_project_module_paths_for_testing().is_empty());
    }
}

fn checked_project(entry: &str, sibling: Option<&str>, flat: bool) -> (tempfile::TempDir, PathBuf) {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    write(
        &root.join("verum.toml"),
        "[cog]\nname = \"sample\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
    );
    let src = if flat { root.to_path_buf() } else { root.join("src") };
    if let Some(source) = sibling {
        write(&src.join("neighbor.vr"), source);
    }
    let input = src.join("main.vr");
    write(&input, entry);
    (dir, input)
}

#[test]
fn sibling_prelude_keeps_body_checks_and_diagnostic_ownership() {
    check_sibling_body("public fn left() -> Int { 19 }", "");
}

#[test]
fn proof_bearing_siblings_still_check_each_ordinary_body() {
    // This exercises project type checking, not theorem discharge.
    check_sibling_body(
        "public const LEFT_VALUE: Int = 19;\n\
         @verify(certified) public theorem left_refl(x: Int): x == x { proof by reflexivity }\n\
         public fn left() -> Int { LEFT_VALUE }",
        "public type Marker is ();\n\
         @verify(certified) public theorem marker_refl(): Marker == Marker { proof by reflexivity }\n",
    );
}

fn check_sibling_body(left: &str, prefix: &str) {
    use verum_compiler::{CompilationPipeline, CompilerOptions, Session};

    let entry = "mount sample.neighbor.left; mount sample.other.right; fn main() { print(left() + right()); }";
    let (_dir, input) = checked_project(entry, Some(left), false);
    let other = input.with_file_name("other.vr");
    write(&other, &format!("{prefix}public fn right() -> Int {{ 23 }}"));
    let run = |input: PathBuf| {
        let mut session = Session::new(CompilerOptions { input, ..Default::default() });
        let run = CompilationPipeline::new_interpreter(&mut session).run_for_test();
        (run, session)
    };
    let result = run(input.clone()).0.unwrap();
    assert!(result.success(), "{}", result.stderr);
    assert_eq!(result.stdout.trim(), "42");

    // A signature-identical edit must fail even when the import prefix hits.
    let invalid = "public fn right() -> Int { missing_sibling_value() }";
    write(&other, &format!("{prefix}{invalid}"));
    let (result, session) = run(input);
    assert!(result.is_err());
    assert!(session.diagnostics().iter().any(|diagnostic| {
        diagnostic.code() == Some("E100")
            && diagnostic.primary_span().is_some_and(|span| {
                span.file.ends_with("other.vr")
                    && span.line as usize == prefix.lines().count() + 1
                    && span.column == 28
            })
    }));
}

#[test]
fn sibling_attribute_targets_are_checked_with_or_without_a_shared_prelude() {
    use verum_compiler::{CompilationPipeline, CompilerOptions, Session};

    let entry = "mount sample.neighbor.left; mount sample.other.right; fn main() { print(left() + right()); }";
    for neighbor in [
        "public fn left() -> Int { 19 }",
        "mount core.prelude.*; public fn left() -> Int { 19 }",
    ] {
        let (_dir, input) = checked_project(entry, Some(neighbor), false);
        let other = input.with_file_name("other.vr");
        for source in [
            "\n@repr(C) public fn right() -> Int { 23 }",
            "public fn right() -> Int { 23 } module nested {\n@repr(C) fn invalid() {} }",
        ] {
            write(&other, source);
            let mut session = Session::new(CompilerOptions {
                input: input.clone(),
                ..Default::default()
            });
            let result = CompilationPipeline::new_interpreter(&mut session).run_for_test();
            assert!(result.is_err(), "accepted {source}");
            assert!(
                session.diagnostics().iter().any(|diagnostic| {
                    diagnostic.message().contains("@repr")
                        && diagnostic.primary_span().is_some_and(|span| {
                            span.file.ends_with("other.vr") && (span.line, span.column) == (2, 1)
                        })
                }),
                "{}",
                session.format_diagnostics()
            );
        }
    }
}

#[test]
fn headerless_entry_keeps_the_checked_owner_in_generic_calls() {
    use verum_compiler::{CompilationPipeline, CompilerOptions, Session};

    let source = r#"
        type Payload is { value: Int };
        type Parcel<T> is { value: T };
        implement<T> Parcel<T> {
            fn new(value: T) -> Parcel<T> { Parcel { value } }
        }
        fn main() {
            let item = Parcel.new(Payload { value: 73 });
            print(item.value.value);
        }
    "#;
    let sibling = "public type Payload is { public other: Bool };";
    let (_dir, input) = checked_project(source, Some(sibling), false);
    let mut session = Session::new(CompilerOptions { input, ..Default::default() });
    let result = CompilationPipeline::new_interpreter(&mut session).run_for_test().unwrap();
    assert!(result.success(), "{}", result.stderr);
    assert_eq!(result.stdout.trim(), "73");
}

#[test]
fn checked_entry_supplies_local_type_arguments_to_archived_constructors() {
    use verum_compiler::{CompilationPipeline, CompilerOptions, Session};

    let source = r#"
        mount core.base.memory.Shared;
        type Payload is { a: Int, b: Int, c: Int, value: Int };
        fn observe(owner: &Shared<Payload>) -> Int { owner.value }
        fn main() {
            let owner = Shared.new(Payload { a: 10, b: 20, c: 30, value: 73 });
            print(observe(&owner));
        }
    "#;
    let (_dir, input) = checked_project(source, None, true);
    let mut session = Session::new(CompilerOptions { input, ..Default::default() });
    let mut pipeline = CompilationPipeline::new_interpreter(&mut session);
    let file = pipeline.phase_load_source().unwrap();
    let parsed = pipeline.phase_parse(file).unwrap();
    let image = pipeline.compile_test_unit_to_vbc(parsed).unwrap();
    for name in ["sample.main.observe", "sample.main.main"] {
        assert!(image.find_function_by_name(name).is_some(), "{name}");
    }
}

#[test]
fn a_sibling_cannot_supply_a_missing_qualified_type_by_leaf_name() {
    use verum_compiler::{CompilationPipeline, CompilerOptions, Session};

    let source = r#"
        fn observe(owner: sample.missing.Payload) -> Int { owner.value }
        fn main() {}
    "#;
    let sibling = "public type Payload is { public value: Int };";
    let (_dir, input) = checked_project(source, Some(sibling), false);
    let mut session = Session::new(CompilerOptions { input, ..Default::default() });
    let mut pipeline = CompilationPipeline::new_interpreter(&mut session);
    let file = pipeline.phase_load_source().unwrap();
    let parsed = pipeline.phase_parse(file).unwrap();
    let Err(error) = pipeline.compile_test_unit_to_vbc(parsed) else {
        panic!("bound sample.missing.Payload to sample.neighbor.Payload");
    };
    let message = format!("{error:#}\n{}", session.format_diagnostics());
    assert!(message.contains("Payload"), "{message}");
}

#[test]
fn native_directory_and_interpreted_file_own_the_same_sources() {
    use verum_compiler::{CompilationPipeline, CompilerOptions, Session};

    let project = tempfile::tempdir().unwrap();
    let root = project.path();
    let manifest = "[cog]\nname = \"demo\"\nversion = \"0.1.0\"\n";
    write(&root.join("verum.toml"), manifest);
    let src = root.join("src");
    write(&src.join("main.vr"), "fn main() {}");
    write(&src.join("helper.vr"), "public fn answer() -> Int { 42 }");
    // A directory named tests under src is an ordinary module namespace.
    write(&src.join("tests/local.vr"), "fn retained() {}");
    write(&root.join("outside.vr"), "fn outside() {}");
    write(&root.join("testproject/verum.toml"), manifest);
    write(&root.join("testproject/src/main.vr"), "fn main() {}");
    write(
        &root.join("testproject/tests/unit_test.vr"),
        "fn unrelated<T>(f: fn() -> T) -> T { f() }",
    );
    for (dir, spelling) in [("child", "verum.toml"), ("other", "Verum.toml")] {
        let nested = src.join(dir);
        write(&nested.join(spelling), manifest);
        write(&nested.join("src/main.vr"), "fn main() {}");
    }

    for input in [src.clone(), src.join("main.vr")] {
        let mut session = Session::new(CompilerOptions {
            input: input.clone(),
            ..Default::default()
        });
        let mut checked = session.discover_project_files().unwrap();
        checked.sort();
        let mut pipeline = CompilationPipeline::new(&mut session);
        pipeline.phase_load_source().unwrap();
        pipeline.load_project_modules_for_testing().unwrap();
        let mut siblings = pipeline.loaded_project_module_paths_for_testing();
        siblings.sort();
        assert_eq!(siblings, ["demo.helper", "demo.tests.local"], "{input:?}");
        assert_eq!(
            checked.as_slice(),
            [src.join("helper.vr"), src.join("main.vr"), src.join("tests/local.vr")],
            "{input:?}",
        );
    }
}
