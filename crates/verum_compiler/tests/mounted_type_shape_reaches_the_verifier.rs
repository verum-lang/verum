//! T0904 — a theorem parameter typed by a MOUNTED type can be stated.
//!
//! A parameter got a declared SORT only when its type's shape was known,
//! and the shapes came from scanning the module under verification. A
//! mounted type is not in that module's items, so its parameters kept
//! the `Int` default while the predicate they were passed to was
//! declared over the type's own sort, and the application was refused:
//!
//!     role_holds (argument 0 is Int, declared "Verum!Role")
//!
//! Not "unproved" — UNSTATEABLE. The claim never reached the solver,
//! which reads from the outside exactly like a claim that failed to
//! prove, and is a different defect.
//!
//! T5973 exercises real projects. Reflection and signed-word checking
//! must see the same record bound by the import, including an alias.
//! A missing judgment or an inconclusive one cannot pass these tests.
//!
//! The local type is the control. It worked before, and a "fix" that
//! gave every unrecognised type name its own sort would satisfy the
//! mounted cases and break `n + 0 == n` for `n: Nat`, which is how an
//! earlier attempt failed.

use std::path::Path;

fn write(path: &Path, body: &str) {
    if let Some(parent) = path.parent() {
        std::fs::create_dir_all(parent).expect("create project dir");
    }
    std::fs::write(path, body).expect("write project file");
}

/// A project whose entry file mounts a record and a variant from a
/// sibling module, and states a theorem over each.
fn scaffold(root: &Path) {
    write(
        &root.join("verum.toml"),
        "[cog]\nname = \"mountedshape\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
    );
    write(
        &root.join("mod.vr"),
        "@no_implicit_prelude module mountedshape;\n",
    );
    write(
        &root.join("src").join("shapes").join("mod.vr"),
        "@no_implicit_prelude module mountedshape.shapes;\n",
    );
    write(
        &root.join("src").join("shapes").join("kinds.vr"),
        "@no_implicit_prelude module mountedshape.shapes.kinds;\n\
         public type Role is Reader | Writer;\n\
         public type Pair is { public a: Int, public b: Int };\n",
    );
    write(
        &root.join("src").join("main.vr"),
        "@no_implicit_prelude module mountedshape.main;\n\
         mount mountedshape.shapes.kinds.{Role, Pair};\n\
         \n\
         public type Local is { n: Int };\n\
         public fn local_holds(l: Local) -> Bool { l.n == l.n }\n\
         @verify(formal)\n\
         public theorem local_is_stateable(l: Local) ensures local_holds(l) proof by auto;\n\
         \n\
         public fn role_holds(r: Role) -> Bool { r == r }\n\
         @verify(formal)\n\
         public theorem mounted_variant_is_stateable(r: Role) ensures role_holds(r) proof by auto;\n\
         \n\
         public fn pair_commutes(p: Pair) -> Bool { p.a + p.b == p.b + p.a }\n\
         @verify(formal)\n\
         public theorem mounted_record_is_stateable(p: Pair) ensures pair_commutes(p) proof by auto;\n\
         \n\
         fn main() {}\n",
    );
}

/// Verify the project's entry file and return the report.
fn verify_entry(root: &Path) -> verum_compiler::verify_cmd::VerificationReport {
    use verum_compiler::{CompilerOptions, Session, verify_cmd::VerifyCommand};

    let options = CompilerOptions {
        input: root.join("src").join("main.vr"),
        output: root.join("out"),
        ..Default::default()
    };
    let mut session = Session::new(options);
    VerifyCommand::new(&mut session)
        .run_to_report(None)
        .expect("verification should complete, whatever its verdict")
}

fn assert_status(
    root: &Path,
    name: &str,
    expected: &str,
) -> verum_compiler::verify_cmd::FunctionResultJson {
    let report = verify_entry(root).to_json();
    let mut verdicts = report
        .results
        .iter()
        .filter(|item| item.function == format!("theorem {name}"));
    let verdict = verdicts
        .next()
        .unwrap_or_else(|| panic!("missing {name}: {:?}", report.results));
    assert!(verdicts.next().is_none(), "duplicate theorem {name}");
    assert_eq!(verdict.status, expected, "{name}: {verdict:?}");
    verdict.clone()
}

fn check_entry(root: &Path, valid: bool) {
    use verum_compiler::{CompilationPipeline, CompilerOptions, Session, VerifyMode};
    let mut session = Session::new(CompilerOptions {
        input: root.join("src/main.vr"),
        output: root.join("checked"),
        verify_mode: VerifyMode::Proof,
        ..Default::default()
    });
    let result = CompilationPipeline::new(&mut session).run_check_only();
    let diagnostics = session.diagnostics();
    if valid {
        assert!(result.is_ok() && !session.has_errors(), "{diagnostics:?}");
    } else {
        assert!(
            result.is_err() || session.has_errors(),
            "accepted a false theorem"
        );
        assert!(
            diagnostics.iter().any(|d| d.code() == Some("E0319")),
            "{diagnostics:?}"
        );
    }
}

fn check_law(name: &str, original: &str, mutation: &str) {
    let root = tempfile::tempdir().unwrap();
    scaffold(root.path());
    assert_status(root.path(), name, "tactic_checked");
    let entry = root.path().join("src/main.vr");
    let source = std::fs::read_to_string(&entry).unwrap();
    assert_eq!(source.matches(original).count(), 1);
    write(&entry, &source.replace(original, mutation));
    assert_status(root.path(), name, "failed");
}

#[test]
fn a_theorem_over_a_mounted_variant_is_stateable() {
    check_law("mounted_variant_is_stateable", "r == r", "r != r");
}

#[test]
fn a_theorem_over_a_mounted_record_is_stateable() {
    check_law(
        "mounted_record_is_stateable",
        "p.a + p.b == p.b + p.a",
        "p.a + p.b != p.b + p.a",
    );
}

#[test]
fn a_theorem_over_a_local_type_still_works() {
    check_law("local_is_stateable", "l.n == l.n", "l.n != l.n");
}

#[test]
fn aliased_mounted_field_has_a_signed_word_counterexample() {
    let root = tempfile::tempdir().unwrap();
    scaffold(root.path());
    let other = root.path().join("src/shapes/kinds.vr");
    let declarations = std::fs::read_to_string(&other).unwrap();
    write(
        &other,
        &(declarations + "public type Coordinates is North | South;\n"),
    );
    let entry = root.path().join("src/main.vr");
    let source = std::fs::read_to_string(&entry)
        .unwrap()
        .replace("{Role, Pair}", "{Role, Pair as Coordinates}")
        .replace("p: Pair", "p: Coordinates");
    write(&entry, &source);
    let name = "mounted_record_is_stateable";
    assert_status(root.path(), name, "tactic_checked");
    check_entry(root.path(), true);
    // A proof over mathematical integers would accept this mutation.
    write(
        &entry,
        &source.replace("p.a + p.b == p.b + p.a", "p.a + 1 > p.a"),
    );
    let verdict = assert_status(root.path(), name, "failed");
    check_entry(root.path(), false);
    assert!(
        verdict
            .counterexample
            .as_ref()
            .is_some_and(|msg| { msg.contains("p.a = 9223372036854775807") }),
        "{verdict:?}"
    );
}

#[test]
fn nested_local_field_uses_the_import_even_without_a_direct_theorem_parameter() {
    let root = tempfile::tempdir().unwrap();
    scaffold(root.path());
    let entry = root.path().join("src/main.vr");
    let source = "@no_implicit_prelude module mountedshape.main;
        mount mountedshape.shapes.kinds.Pair;
        public type Holder is { public point: Pair };
        @verify(formal)
        public theorem increment(h: Holder) ensures h.point.a + 1 > h.point.a proof by auto;
        fn main() {}";
    write(&entry, source);
    let verdict = assert_status(root.path(), "increment", "failed");
    assert!(
        verdict
            .counterexample
            .as_deref()
            .is_some_and(|witness| witness.contains("h.point.a = 9223372036854775807")),
        "{verdict:?}"
    );
}

fn check_mounted_coverage(local: &str, selection: &str) {
    let root = tempfile::tempdir().unwrap();
    let root = root.path();
    scaffold(root);
    // This sibling is loaded to provide Marker. Its sum is not in scope.
    // With a rename it has exactly the alias's spelling, without a rename
    // it collides with the declaration's original name.
    write(
        &root.join("src/shapes/other.vr"),
        &format!(
            "@no_implicit_prelude module mountedshape.shapes.other;
             public type Marker is {{ public n: Int }};
             public type {local} is Reader | Writer;"
        ),
    );
    write(
        &root.join("src/main.vr"),
        &format!(
            "@no_implicit_prelude module mountedshape.main;
             mount mountedshape.shapes.other.Marker;
             mount mountedshape.shapes.kinds.{{{selection}}};
             public fn recognized(r: {local}) -> Bool {{
                 r == {local}.Reader || r == {local}.Writer
             }}
             @verify(formal)
             public theorem coverage(r: {local}) ensures recognized(r) proof by auto;
             fn main() {{}}"
        ),
    );
    assert_status(root, "coverage", "tactic_checked");
    check_entry(root, true);

    // The helper, theorem, and same-spelled sibling are unchanged. A verifier
    // taking its exhaustive cases from the sibling would still accept this.
    let source = root.join("src/shapes/kinds.vr");
    let old = std::fs::read_to_string(&source).unwrap();
    assert_eq!(old.matches("Reader | Writer;").count(), 1);
    write(&source, &old.replace("Reader | Writer;", "Reader | Writer | Auditor;"));
    assert_status(root, "coverage", "failed");
    check_entry(root, false);
}

#[test]
fn imported_sum_uses_only_the_mounted_declaration_for_coverage() {
    check_mounted_coverage("Role", "Role");
}

#[test]
fn renamed_sum_cannot_borrow_the_alias_namesakes_coverage() {
    check_mounted_coverage("Access", "Role as Access");
}
