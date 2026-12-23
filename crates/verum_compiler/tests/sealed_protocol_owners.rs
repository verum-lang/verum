//! A public sealed protocol can be used outside its declaring module.
//! Only the declaring module may supply implementations.
use std::fs;

use verum_compiler::{
    CompilationPipeline, CompilerOptions, CoreConfig, Session, VerifyMode,
    archive_metadata::archive_to_core_metadata,
};
use verum_types::core_metadata::{CoreMetadata, decode_metadata, encode_metadata};
use verum_vbc::archive::read_archive_from_file;

const LIBRARY: &str = r#"
@sealed public type Permit is protocol {};
@sealed public type Indexed<T> is protocol {};
public type Native is ();
implement Permit for Native {}
public fn accept<T: Permit>(n: T) -> Int { 7 }
"#;
const OTHER: &str = "public type Permit is protocol {};";

fn project(imports: &str, body: &str) -> Session {
    // These three modules use only language primitives. They must exercise
    // project resolution even in the source-only compiler bootstrap.
    let root = tempfile::tempdir().unwrap();
    let src = root.path().join("src");
    fs::create_dir(&src).unwrap();
    fs::write(
        root.path().join("verum.toml"),
        "[cog]\nname = \"probes\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        src.join("library.vr"),
        format!("@no_implicit_prelude module probes.library;{LIBRARY}"),
    )
    .unwrap();
    fs::write(
        src.join("other.vr"),
        format!("@no_implicit_prelude module probes.other;\n{OTHER}"),
    )
    .unwrap();
    let client = format!(
        "@no_implicit_prelude module probes.main;\n{imports}\ntype Local is ();\n\
         type Parcel<T> is {{ data: T }};\n{body}\nfn main() {{}}\n"
    );
    fs::write(src.join("main.vr"), client).unwrap();

    let mut session = Session::new(CompilerOptions {
        input: src,
        output: root.path().join("out"),
        check_only: true,
        verify_mode: VerifyMode::Runtime,
        ..Default::default()
    });
    let result = CompilationPipeline::new_check(&mut session)
        .check_project()
        .expect("check all three modules");
    assert_eq!(result.files_checked, 3, "{}", session.format_diagnostics());
    assert_eq!(
        result.user_errors,
        session.error_count(),
        "{imports} {body}"
    );
    session
}

fn assert_sealed(session: &Session, name: &str, file: &str, line: usize) {
    assert!(
        session.diagnostics().iter().any(|error| {
            error.is_error()
                && error.code() == Some("E405")
                && error.message().contains("sealed")
                && error.message().contains(name)
                && error
                    .primary_span()
                    .is_some_and(|site| site.file.ends_with(file) && site.line == line)
        }),
        "missing sealed {name} diagnostic at {file}:{line}: {}",
        session.format_diagnostics()
    );
}

#[test]
fn imported_qualified_renamed_and_generic_implementations_obey_the_declaration() {
    for (imports, implementation, protocol) in [
        (
            "mount probes.library.Permit;",
            "implement Permit for Local {}",
            "Permit",
        ),
        ("", "implement probes.library.Permit for Local {}", "Permit"),
        (
            "mount probes.library as api;",
            "implement api.Permit for Local {}",
            "Permit",
        ),
        (
            "mount probes.library.Permit as Ticket;",
            "implement Ticket for Local {}",
            "Permit",
        ),
        (
            "mount probes.library.Indexed;",
            "implement<T> Indexed<T> for Parcel<T> {}",
            "Indexed",
        ),
    ] {
        let session = project(imports, implementation);
        assert_sealed(&session, protocol, "main.vr", 5);
    }
}

#[test]
fn namesakes_keep_independent_implementation_rules() {
    let imports = "mount probes.library.Permit as Gate;\nmount probes.other.Permit as Open;";
    let valid = project(imports, "implement Open for Local {}");
    assert!(!valid.has_errors(), "{}", valid.format_diagnostics());
    let invalid = project(
        imports,
        "implement Open for Local {}\nimplement Gate for Parcel<Int> {}",
    );
    assert_sealed(&invalid, "Permit", "main.vr", 7);
    assert_eq!(invalid.error_count(), 1, "{}", invalid.format_diagnostics());
    let distinct = project(
        imports,
        "implement Gate for Local {}\nimplement Gate for Parcel<Int> {}",
    );
    assert_sealed(&distinct, "Permit", "main.vr", 6);
    assert_sealed(&distinct, "Permit", "main.vr", 7);
    assert_eq!(distinct.error_count(), 2, "{}", distinct.format_diagnostics());
}

#[test]
fn the_defining_module_can_supply_a_witness_but_a_client_cannot() {
    let valid = project(
        "mount probes.library.{Permit, Native, accept};",
        "fn probe(n: Native) -> Int { accept(n) }",
    );
    assert!(!valid.has_errors(), "{}", valid.format_diagnostics());

    let imports = "mount probes.library.{Permit, accept};";
    let call = "fn probe(n: Local) -> Int { accept(n) }";
    let missing = project(imports, call);
    assert!(
        missing.diagnostics().iter().any(|error| {
            error.is_error()
                && error.code() == Some("E405")
                && error.message().contains("Permit")
                && error.message().contains("Local")
                && !error.message().contains("sealed")
        }),
        "{}",
        missing.format_diagnostics()
    );

    let forged = project(imports, &format!("implement Permit for Local {{}}\n{call}"));
    assert_sealed(&forged, "Permit", "main.vr", 5);
}

// Drop the producer directory before parsing clients. Both the archive
// and its metadata must carry the original declaration through serialization.
fn published_library() -> CoreMetadata {
    let root = tempfile::tempdir().unwrap();
    let core = root.path().join("core");
    fs::create_dir(&core).unwrap();
    fs::write(
        core.join("mod.vr"),
        "module core; public module prelude; public module library; public module other;",
    )
    .unwrap();
    fs::write(
        core.join("prelude.vr"),
        "module core.prelude; public type Ambient is ();",
    )
    .unwrap();
    fs::write(
        core.join("library.vr"),
        format!("module core.library;{LIBRARY}"),
    )
    .unwrap();
    fs::write(
        core.join("other.vr"),
        format!("module core.other;\n{OTHER}"),
    )
    .unwrap();
    let output = root.path().join("sealed.vbca");
    let mut session = Session::new(CompilerOptions {
        input: core.join("mod.vr"),
        ..Default::default()
    });
    let result =
        CompilationPipeline::new_core(&mut session, CoreConfig::new(&core).with_output(&output))
            .compile_core()
            .expect("publish the defining module");
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    let archive = read_archive_from_file(&output).unwrap();
    let metadata = archive_to_core_metadata(&archive).unwrap();
    decode_metadata(&encode_metadata(&metadata).unwrap()).unwrap()
}

#[test]
fn a_serialized_protocol_keeps_its_owner_and_seal() {
    let metadata = verum_common::Shared::new(published_library()).into_arc();
    for (owner, forbidden) in [("other", false), ("library", true)] {
        let root = tempfile::tempdir().unwrap();
        let input = root.path().join("client.vr");
        let client = format!(
            "module client;\nmount core.{owner}.Permit as Selected;\n\
             type Local is ();\nimplement Selected for Local {{}}\nfn main() {{}}\n"
        );
        fs::write(&input, client).unwrap();
        let mut session = Session::new(CompilerOptions {
            input,
            ..Default::default()
        });
        let mut pipeline = CompilationPipeline::new(&mut session);
        pipeline.set_stdlib_metadata(metadata.clone());
        let outcome = pipeline.run_check_only();
        let module = session
            .module_registry()
            .read()
            .get_by_path(&format!("core.{owner}"))
            .expect("projected protocol owner");
        assert!(module.file_id.is_dummy(), "unexpected source for {owner}");
        if forbidden {
            assert!(outcome.is_err(), "accepted archived sealed protocol");
            assert_sealed(&session, "Permit", "client.vr", 4);
        } else {
            outcome.expect("implement unsealed namesake");
            assert!(!session.has_errors(), "{}", session.format_diagnostics());
        }
    }
}
